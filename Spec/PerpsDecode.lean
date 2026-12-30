import Spec.Decode
import Spec.Perps
import Spec.SettleClose
import Spec.Small
import Spec.Deposit
import Spec.AddLiquidity
import Spec.RemoveLiquidity
import Spec.NewMarket
import Spec.Liquidate
import Spec.Open

/-!
# Decoding `perps::market` bytecode into `Spec.Ins`

`resolveMarketProgram` reads a compiled `perps::market` module with leansui's decoder
(`Move.Format.deserialize`, through `Spec.decodeBytes`) and lowers the body of one function to the
`Spec.Ins` subset of `Spec.MoveVM`:

* locals, references, arithmetic, casts, comparisons, jumps and `Ret` map one to one;
* `LdConst` (u64 / u128) and `LdU128` become `ldU64` / `ldConst128` / `ldU128`; an `Abort` takes its
  code from the preceding u64 `LdConst`, as the Move v7 bytecode leaves `Abort` without an immediate;
* `ImmBorrowField` / `MutBorrowField` resolve their module field handle to the struct field name and
  then to the kit's `MarketState` / `AccountState` / `PriceFeed` / `LpShare` index
  (`Market`: long_size 0, short_size 1, funding_bps 2, last_funding_ms 3, funding_long 4,
  funding_short 5, accounts 6, vault 7, liquidity 8, open_fee_bps 9, insurance 10, max_leverage 11,
  lp_supply 12, mmr_bps 13, max_size 14, paused 15, admin 16; `Account`: size 0, is_long 1,
  entry_price 2, funding_entry 3, collateral 4; `PriceFeed`: price 0, ts_ms 1, max_age_ms 2,
  admin 3; `LpShare`: shares 0);
* `Pack` / `Unpack` map by struct name to the kit's `pack*` / `unpackLpShare` arms;
* local calls map to `callPnl`, `callEquity`, `callNotional`, `callFundingRate`,
  `callFundingDelta`, `callFundingOwed`, `callPriceChecked`, `callAccrue`, `callSettleClose`, and
  framework calls to their `Spec.Ins` arms, with the `balance::split` / `balance::join` /
  `balance::value` / `coin::take` arms chosen by the Balance reference on the operand stack (fields
  `vault` 7, `liquidity` 8, `insurance` 10, or a local `Balance` reference).

`checkMarketPrograms` compares the decoded body of every `perps::market` function against the kit's
`Spec` literals, and compares the `withdraw` slices against its per-tramo literals (the kit has no
single `withdrawProgram` literal). `checkMarketFile` runs the same check on a `.mv` path.
-/

namespace Spec

open Move.Format

/-! ## Field handles -/

/-- Struct name and field name of a module field handle. -/
def marketFieldName (m : CompiledModule) (fh : FieldHandle) : Except String (String × String) := do
  let sd ← match m.structDefs.find? (·.structHandle == fh.owner) with
    | some sd => pure sd
    | none => throw "field handle: no struct definition"
  let dh ← match m.datatypeHandles[sd.structHandle]? with
    | some dh => pure dh
    | none => throw "field handle: bad datatype handle"
  let fd ← match sd.fields[fh.field]? with
    | some fd => pure fd
    | none => throw "field handle: field ordinal out of range"
  pure (m.identifierStr dh.name, m.identifierStr fd.name)

/-- The kit's `Spec` index for a struct field name. -/
def marketFieldIndexByName (sn fn : String) : Except String Nat :=
  match sn, fn with
  | "Market", "long_size" => pure 0
  | "Market", "short_size" => pure 1
  | "Market", "funding_bps" => pure 2
  | "Market", "last_funding_ms" => pure 3
  | "Market", "funding_long" => pure 4
  | "Market", "funding_short" => pure 5
  | "Market", "accounts" => pure 6
  | "Market", "vault" => pure 7
  | "Market", "liquidity" => pure 8
  | "Market", "open_fee_bps" => pure 9
  | "Market", "insurance" => pure 10
  | "Market", "max_leverage" => pure 11
  | "Market", "lp_supply" => pure 12
  | "Market", "mmr_bps" => pure 13
  | "Market", "max_size" => pure 14
  | "Market", "paused" => pure 15
  | "Market", "admin" => pure 16
  | "Account", "size" => pure 0
  | "Account", "is_long" => pure 1
  | "Account", "entry_price" => pure 2
  | "Account", "funding_entry" => pure 3
  | "Account", "collateral" => pure 4
  | "PriceFeed", "price" => pure 0
  | "PriceFeed", "ts_ms" => pure 1
  | "PriceFeed", "max_age_ms" => pure 2
  | "PriceFeed", "admin" => pure 3
  | "LpShare", "shares" => pure 0
  | _, _ => throw s!"no Spec field index for {sn}.{fn}"

/-- Struct name and kit field index of a module field-handle index. -/
def marketFieldOf (m : CompiledModule) (idx : Nat) : Except String (String × Nat) := do
  let fh ← match m.fieldHandles[idx]? with
    | some fh => pure fh
    | none => throw "bad field handle index"
  let (sn, fn) ← marketFieldName m fh
  let k ← marketFieldIndexByName sn fn
  pure (sn, k)

/-- Whether a struct field is one of the `Market`'s three `Balance<SUI>` fields. -/
def isMarketBalanceField (sn : String) (k : Nat) : Bool :=
  sn == "Market" && (k == 7 || k == 8 || k == 10)

/-- The name of the struct definition a `Pack` / `Unpack` instruction names. -/
def marketStructName (m : CompiledModule) (idx : Nat) : Except String String := do
  let sd ← match m.structDefs[idx]? with
    | some sd => pure sd
    | none => throw s!"bad struct definition index {idx}"
  let dh ← match m.datatypeHandles[sd.structHandle]? with
    | some dh => pure dh
    | none => throw "struct definition: bad datatype handle"
  pure (m.identifierStr dh.name)

/-! ## Constants -/

/-- Little-endian `u64` from at most 8 bytes. -/
def marketU64LE (b : ByteArray) : UInt64 := Id.run do
  let mut v : Nat := 0
  for i in [0:8] do
    if i < b.size then v := v + b[i]!.toNat * (2 ^ (8 * i))
  return UInt64.ofNat v

/-- Little-endian `u128` from at most 16 bytes. -/
def marketU128LE (b : ByteArray) : U128 := Id.run do
  let mut v : Nat := 0
  for i in [0:16] do
    if i < b.size then v := v + b[i]!.toNat * (2 ^ (8 * i))
  return U128.ofNat v

def marketConstTag (c : Constant) : Nat :=
  match c.type_.toList with
  | t :: _ => t.tag
  | [] => 0

/-! ## Calls and packs -/

/-- Module name, function name and (for a generic call) the first type argument's datatype name. -/
def marketCallTarget (m : CompiledModule) (b : Bytecode) : Except String (String × String × Option String) := do
  let fhIdx ←
    if b.op == Opcode.call then pure b.idx
    else
      match m.functionInstantiations[b.idx]? with
      | some fi => pure fi.handle
      | none => throw s!"bad function instantiation index {b.idx}"
  let fh ← match m.functionHandles[fhIdx]? with
    | some fh => pure fh
    | none => throw s!"bad function handle index {fhIdx}"
  let modName ← match m.moduleHandles[fh.module]? with
    | some mh => pure (m.identifierStr mh.name)
    | none => throw "bad module handle index"
  let targ :=
    if b.op == Opcode.call then none
    else
      match m.functionInstantiations[b.idx]? with
      | none => none
      | some fi =>
        match m.signatures[fi.typeParameters]? with
        | none => none
        | some sigs =>
          match sigs[0]? with
          | none => none
          | some sig =>
            match sig[0]? with
            | none => none
            | some tok =>
              if tok.tag == TokenTag.datatype then
                match m.datatypeHandles[tok.idx]? with
                | some dh => some (m.identifierStr dh.name)
                | none => none
              else none
  pure (modName, m.identifierStr fh.name, targ)

/-- The `Spec.Ins` arm for a call into `perps::market` itself. -/
def marketLocalCallIns (name : String) : Except String Ins :=
  match name with
  | "notional_of" => pure .callNotional
  | "pnl_of" => pure .callPnl
  | "funding_owed_of" => pure .callFundingOwed
  | "funding_rate_bps" => pure .callFundingRate
  | "funding_delta" => pure .callFundingDelta
  | "equity_of" => pure .callEquity
  | "price_checked" => pure .callPriceChecked
  | "accrue" => pure .callAccrue
  | "settle_close" => pure .callSettleClose
  | _ => throw s!"perps::market::{name}: no Spec.Ins arm for this local call"

/-- The `Spec.Ins` arm for a `Pack[N](Struct)` instruction. -/
def marketPackIns (sn : String) : Except String Ins :=
  match sn with
  | "PriceFeed" => pure .packFeed
  | "Account" => pure .packAccount
  | "LpShare" => pure .packLpShare
  | "Market" => pure .packMarket
  | "PriceSet" => pure .packPriceSet
  | "MarketCreated" => pure .packMarketCreated
  | "LiquidityAdded" => pure .packLiquidityAdded
  | "LiquidityRemoved" => pure .packLiquidityAdded
  | "Deposited" => pure .packWithdrawn
  | "Withdrawn" => pure .packWithdrawn
  | "Opened" => pure .packOpened
  | "Closed" => pure .packClosed
  | "Liquidated" => pure .packClosed
  | _ => throw s!"Pack({sn}): no Spec.Ins arm for this struct"

/-- The `Spec.Ins` arm for an `Unpack[N](Struct)` instruction. -/
def marketUnpackIns (sn : String) : Except String Ins :=
  match sn with
  | "LpShare" => pure .unpackLpShare
  | _ => throw s!"Unpack({sn}): no Spec.Ins arm for this struct"

/-! ## Reference context for `balance` / `coin` calls -/

/-- A `Balance<SUI>` reference tracked in program order: a field of `Market` or a local. -/
inductive MarketRef where
  | field (k : Nat)
  | local
  deriving DecidableEq, Inhabited

/-- Decoder state: the last u64 constant (for `Abort`), the pending `Balance` references (LIFO) and the
immediately preceding immutable borrow (for `balance::value`). -/
structure MarketDecState where
  lastU64 : UInt64 := 0
  refs : List MarketRef := []
  lastImmBal : Option MarketRef := none

/-- Pop the pending `Balance` reference a `balance::split` / `balance::join` / `coin::take` consumes. -/
def marketPopRef (st : MarketDecState) (what : String) : Except String (MarketRef × MarketDecState) :=
  match st.refs with
  | r :: rest => pure (r, { st with refs := rest, lastImmBal := none })
  | [] => throw s!"{what}: no pending Balance reference on the operand stack"

/-- The `Spec.Ins` arm and updated state for a framework call. -/
def marketFrameworkIns (st : MarketDecState) (modName fn : String) (targ : Option String) :
    Except String (Ins × MarketDecState) := do
  if modName == "balance" then
    if fn == "join" then do
      let (r, st') ← marketPopRef st "balance::join"
      match r with
      | .field k => pure (.balJoinField k, st')
      | .local => pure (.balJoin, st')
    else if fn == "split" then do
      let (r, st') ← marketPopRef st "balance::split"
      match r with
      | .field k => pure (.balSplitField k, st')
      | .local => pure (.balSplit, st')
    else if fn == "value" then
      match st.lastImmBal with
      | some (.field k) => pure (.balValueField k, { st with lastImmBal := none })
      | some .local => pure (.balValue, { st with lastImmBal := none })
      | none => throw "balance::value: no immediately preceding Balance borrow"
    else if fn == "zero" then pure (.balZero, { st with lastImmBal := none })
    else throw s!"balance::{fn}: no Spec.Ins arm"
  else if modName == "coin" then
    if fn == "value" then pure (.coinValue, { st with lastImmBal := none })
    else if fn == "into_balance" then pure (.coinIntoBalance, { st with lastImmBal := none })
    else if fn == "from_balance" then pure (.coinFromBalance, { st with lastImmBal := none })
    else if fn == "take" then do
      let (r, st') ← marketPopRef st "coin::take"
      match r with
      | .field 7 => pure (.coinTake, st')
      | .field 8 => pure (.coinTakeLiq, st')
      | _ => throw "coin::take: Balance reference is not Market.vault or Market.liquidity"
    else throw s!"coin::{fn}: no Spec.Ins arm"
  else if modName == "table" then
    if fn == "contains" then pure (.tableContains, { st with lastImmBal := none })
    else if fn == "borrow" || fn == "borrow_mut" then pure (.tableBorrow, { st with lastImmBal := none })
    else if fn == "add" then pure (.tableAdd, { st with lastImmBal := none })
    else if fn == "new" then pure (.tableNew, { st with lastImmBal := none })
    else throw s!"table::{fn}: no Spec.Ins arm"
  else if modName == "clock" && fn == "timestamp_ms" then
    pure (.callTsMs, { st with lastImmBal := none })
  else if modName == "tx_context" && fn == "sender" then
    pure (.callSender, { st with lastImmBal := none })
  else if modName == "event" && fn == "emit" then
    pure (.emitClosed, { st with lastImmBal := none })
  else if modName == "object" then
    if fn == "new" then pure (.callObjectNew, { st with lastImmBal := none })
    else if fn == "delete" then pure (.objectDelete, { st with lastImmBal := none })
    else if fn == "id" then
      match targ with
      | some "Market" => pure (.objectIdMarket, { st with lastImmBal := none })
      | some "PriceFeed" => pure (.objectIdFeed, { st with lastImmBal := none })
      | _ => throw "object::id: unsupported type argument"
    else throw s!"object::{fn}: no Spec.Ins arm"
  else if modName == "transfer" && fn == "share_object" then
    match targ with
    | some "Market" => pure (.shareMarket, { st with lastImmBal := none })
    | some "PriceFeed" => pure (.shareFeed, { st with lastImmBal := none })
    | _ => throw "transfer::share_object: unsupported type argument"
  else throw s!"{modName}::{fn}: no Spec.Ins arm for this framework call"

/-! ## One instruction -/

/-- Lower one `Bytecode` to a `Spec.Ins`, updating the decoder state. -/
def marketOneIns (m : CompiledModule) (st : MarketDecState) (b : Bytecode) :
    Except String (Ins × MarketDecState) := do
  let op := b.op
  let stClear : MarketDecState := { st with lastImmBal := none }
  if op == Opcode.pop then pure (.pop, stClear)
  else if op == Opcode.ret then pure (.ret, stClear)
  else if op == Opcode.copyLoc then pure (.copyLoc b.idx, stClear)
  else if op == Opcode.moveLoc then pure (.moveLoc b.idx, stClear)
  else if op == Opcode.stLoc then pure (.stLoc b.idx, stClear)
  else if op == Opcode.readRef then pure (.readRef, stClear)
  else if op == Opcode.writeRef then pure (.writeRef, stClear)
  else if op == Opcode.freezeRef then pure (.freezeRef, stClear)
  else if op == Opcode.add then pure (.add, stClear)
  else if op == Opcode.sub then pure (.sub, stClear)
  else if op == Opcode.mul then pure (.mul, stClear)
  else if op == Opcode.div then pure (.div, stClear)
  else if op == Opcode.lt then pure (.lt, stClear)
  else if op == Opcode.le then pure (.le, stClear)
  else if op == Opcode.gt then pure (.gt, stClear)
  else if op == Opcode.ge then pure (.ge, stClear)
  else if op == Opcode.eq then pure (.eq, stClear)
  else if op == Opcode.not then pure (.not, stClear)
  else if op == Opcode.ldTrue then pure (.ldTrue, stClear)
  else if op == Opcode.ldFalse then pure (.ldFalse, stClear)
  else if op == Opcode.brTrue then pure (.brTrue b.idx, stClear)
  else if op == Opcode.brFalse then pure (.brFalse b.idx, stClear)
  else if op == Opcode.branch then pure (.branch b.idx, stClear)
  else if op == Opcode.castU128 then pure (.castU128, stClear)
  else if op == Opcode.castU64 then pure (.castU64, stClear)
  else if op == Opcode.ldU64 then pure (.ldU64 b.imm, stClear)
  else if op == Opcode.immBorrowLoc then pure (.immBorrowLoc b.idx, { st with lastImmBal := some .local })
  else if op == Opcode.mutBorrowLoc then
    pure (.mutBorrowLoc b.idx, { st with refs := .local :: st.refs, lastImmBal := none })
  else if op == Opcode.ldConst then do
    let c ← match m.constantPool[b.idx]? with
      | some c => pure c
      | none => throw s!"ldConst: bad constant index {b.idx}"
    if marketConstTag c == TokenTag.u64 then
      let v := marketU64LE c.data
      pure (.ldU64 v, { st with lastU64 := v, lastImmBal := none })
    else if marketConstTag c == TokenTag.u128 then
      pure (.ldConst128 (marketU128LE c.data), stClear)
    else throw s!"ldConst: unsupported constant type tag {marketConstTag c}"
  else if op == Opcode.ldU128 then do
    let w ← match m.wide[b.imm.toNat]? with
      | some w => pure w
      | none => throw s!"ldU128: bad wide index {b.imm}"
    pure (.ldU128 (marketU128LE w), stClear)
  else if op == Opcode.abort then pure (.abort st.lastU64, stClear)
  else if op == Opcode.immBorrowField || op == Opcode.mutBorrowField then do
    let (sn, k) ← marketFieldOf m b.idx
    let isBal := isMarketBalanceField sn k
    if op == Opcode.immBorrowField then
      let imm := if isBal then some (.field k) else none
      pure (.immBorrowField k, { st with lastImmBal := imm })
    else
      let refs := if isBal then MarketRef.field k :: st.refs else st.refs
      pure (.mutBorrowField k, { st with refs := refs, lastImmBal := none })
  else if op == Opcode.pack then do
    let sn ← marketStructName m b.idx
    let ins ← marketPackIns sn
    pure (ins, stClear)
  else if op == Opcode.unpack then do
    let sn ← marketStructName m b.idx
    let ins ← marketUnpackIns sn
    pure (ins, stClear)
  else if op == Opcode.call || op == Opcode.callGeneric then do
    let (modName, fn, targ) ← marketCallTarget m b
    if modName == m.selfName then
      let ins ← marketLocalCallIns fn
      pure (ins, stClear)
    else
      marketFrameworkIns st modName fn targ
  else throw s!"opcode {op} is outside the perps::market decoder"

/-! ## Function bodies -/

/-- The body of `fn` in the module `m`, as `Spec` instructions. -/
def resolveMarketProgram (m : CompiledModule) (fn : String) : Except String (List Ins) := do
  let fd ← match m.functionDefs.toList.find? (fun fd =>
      match m.functionHandles[fd.function]? with
      | some fh => m.identifierStr fh.name == fn
      | none => false) with
    | some fd => pure fd
    | none => throw s!"perps::market: no function `{fn}`"
  let cu ← match fd.code with
    | some cu => pure cu
    | none => throw s!"perps::market::{fn}: native function (no bytecode)"
  let mut prog : List Ins := []
  let mut st : MarketDecState := {}
  for b in cu.code.toList do
    let (ins, st') ← marketOneIns m st b
    prog := prog ++ [ins]
    st := st'
  if st.refs.isEmpty then pure prog
  else throw s!"perps::market::{fn}: decoder left {st.refs.length} pending Balance reference(s)"

/-! ## Comparison with the kit literals -/

/-- Functions with a single full-body `Spec` literal (name in the module, literal). -/
def marketProgramPairs : List (String × (List Ins)) :=
  [("notional_of", notionalProgram),
   ("pnl_of", pnlProgram),
   ("funding_owed_of", fundingOwedProgram),
   ("funding_rate_bps", fundingRateProgram),
   ("funding_delta", fundingDeltaProgram),
   ("equity_of", equityProgram),
   ("new_feed", newFeedProgram),
   ("set_price", setPriceProgram),
   ("feed_price", feedReadProgram 0),
   ("feed_ts", feedReadProgram 1),
   ("price_checked", priceCheckedProgram),
   ("new_market", newMarketProgram),
   ("set_paused", setPausedProgram),
   ("poke", pokeProgram),
   ("accrue", accrueProgram),
   ("add_liquidity", addLiquidityProgram),
   ("remove_liquidity", removeLiquidityProgram),
   ("deposit", depositProgram),
   ("open", openProgram),
   ("close", closeProgram),
   ("settle_close", settleCloseProgram),
   ("liquidate", liquidateProgram),
   ("long_size", marketReadProgram 0),
   ("short_size", marketReadProgram 1),
   ("vault_value", balViewProgram 7),
   ("liquidity_value", balViewProgram 8),
   ("insurance_value", balViewProgram 10),
   ("lp_supply", marketReadProgram 12),
   ("funding_long", marketReadProgram 4),
   ("funding_short", marketReadProgram 5),
   ("last_funding_ms", marketReadProgram 3),
   ("account_of", accountOfProgram),
   ("has_account", hasAccountProgram),
   ("size_of", acctReadProgram 0),
   ("is_long_of", acctReadProgram 1),
   ("entry_price_of", acctReadProgram 2),
   ("collateral_of", acctReadProgram 4),
   ("shares_of", shareReadProgram 0)]

/-- The names of the functions compared against a full-body literal. -/
def marketProgramNames : List String := marketProgramPairs.map (·.1)

/-- `withdraw` has no single full-body literal in `Spec/Perps.lean`; it is covered by padded tramos
(guard 0–15, gate 15–40, ledger 40–98, abort6 98–104, kept 104–135, pay 135–172). -/
def resolveWithdrawTramos (prog : List Ins) : Except String Unit := do
  if prog.length != 172 then throw s!"withdraw: decoded {prog.length} instructions, expected 172"
  if prog.take 15 != withdrawGuardProgram.take 15 then throw "withdraw 0–14 differs from withdrawGuardProgram"
  if (prog.drop 15).take 25 != (withdrawGateProgram.drop 15).take 25 then
    throw "withdraw 15–39 differs from withdrawGateProgram"
  if (prog.drop 40).take 58 != (withdrawLedgerProgram.drop 40).take 58 then
    throw "withdraw 40–97 differs from withdrawLedgerProgram"
  if (prog.drop 98).take 6 != (withdrawAbort6Program.drop 98).take 6 then
    throw "withdraw 98–103 differs from withdrawAbort6Program"
  if (prog.drop 104).take 31 != (withdrawKeptProgram.drop 104).take 31 then
    throw "withdraw 104–134 differs from withdrawKeptProgram"
  if (prog.drop 135).take 37 != (withdrawPayProgram.drop 135).take 37 then
    throw "withdraw 135–171 differs from withdrawPayProgram"
  pure ()

/-- Check that `perps::market`'s decoded bodies equal the kit's `Spec` literals. Every function with a
full-body literal is compared; `withdraw` is checked slice by slice against its tramo literals. -/
def checkMarketPrograms (m : CompiledModule) : Except String Unit := do
  if m.selfName != "market" then throw s!"module is `{m.selfName}`, not `market`"
  for (fn, lit) in marketProgramPairs do
    let prog ← resolveMarketProgram m fn
    if prog.length != lit.length then
      throw s!"perps::market::{fn}: decoded {prog.length} instructions, literal has {lit.length}"
    if prog != lit then
      throw s!"perps::market::{fn}: decoded body differs from its Spec literal"
  let wprog ← resolveMarketProgram m "withdraw"
  resolveWithdrawTramos wprog
  pure ()

/-- Read a compiled `perps::market` module and run `checkMarketPrograms` on it. -/
def checkMarketFile (path : String) : IO Unit := do
  let bs ← IO.FS.readBinFile path
  match decodeBytes bs with
  | .error e => IO.println s!"FAIL decode {path}: {e}"
  | .ok m =>
    match checkMarketPrograms m with
    | .ok () =>
      IO.println s!"OK perps::market ({m.functionDefs.size} functions): {marketProgramNames.length} bodies equal their Spec literals; withdraw equals its 6 tramo slices"
    | .error e => IO.println s!"FAIL {path}: {e}"

end Spec
