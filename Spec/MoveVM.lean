import Kit
import Lean
import Spec.PerpsDefs

/-!
# A Move bytecode subset and its refinement

The instructions Sui emits for the functions a `Kit` block calls on a struct of `u64` fields, executed by a small
machine with the exact semantics of each instruction:

* `copyLoc i` / `moveLoc i` push the local's value, the second emptying the local; a reference can be copied by both;
* `immBorrowField k` / `mutBorrowField k` turn the reference to the object on the stack into a reference to its
  `k`-th `u64` field (the `UID` and any other non-`u64` field are not values this machine carries);
* `readRef` / `writeRef` read and write through that reference;
* `add` is `u64` addition, which aborts on overflow;
* `stLoc i`, `ldU64 v`, `pop`, `ret`.

`exec` is total: it takes a fuel. `counter::add` is proved for every state and every argument
(`add_exec`), so the fuel bound is never the reason it stops.
-/

namespace Spec
open Kit

inductive Ins where
  | copyLoc (i : Nat)
  | moveLoc (i : Nat)
  | stLoc (i : Nat)
  | immBorrowField (k : Nat)
  | mutBorrowField (k : Nat)
  | readRef
  | writeRef
  | add
  | sub
  | mul
  | lt
  | le
  | gt
  | ge
  | eq
  | not
  | ldU64 (v : UInt64)
  | ldConst128 (v : U128)
  | ldU128 (v : U128)
  | callPnl
  | callEquity
  | freezeRef
  | callTsMs
  | callPriceChecked
  | callAccrue
  | callSender
  | callFundingRate
  | callFundingDelta
  | tableContains
  | tableBorrow
  | immBorrowLoc (i : Nat)
  | mutBorrowLoc (i : Nat)
  | callFundingOwed
  | balSplitField (k : Nat)
  | balValueField (k : Nat)
  | balJoinField (k : Nat)
  | balValue
  | balSplit
  | balJoin
  | coinFromBalance
  | objectIdMarket
  | objectIdFeed
  | packFeed
  | packPriceSet
  | shareFeed
  | callObjectNew
  | emitClosed
  | packClosed
  | packOpened
  | packWithdrawn
  | packAccount
  | tableAdd
  | packLiquidityAdded
  | packLpShare
  | unpackLpShare
  | objectDelete
  | coinTakeLiq
  | balZero
  | tableNew
  | packMarket
  | packMarketCreated
  | shareMarket
  | coinValue
  | coinIntoBalance
  | coinTake
  | callSettleClose
  | callNotional
  | castU128
  | castU64
  | div
  | ldTrue
  | ldFalse
  | pop
  | brTrue (target : Nat)
  | brFalse (target : Nat)
  | branch (target : Nat)
  | abort (code : UInt64)
  | ret
  deriving Repr, DecidableEq, Inhabited

/-- What a local or the operand stack holds. `obj` is the reference to the object the call mutates, as it arrives in
the first parameter of `&mut T`. -/
inductive Operand where
  | u64 (x : UInt64)
  | u128 (x : U128)
  | bool (b : Bool)
  | obj
  | field (k : Nat)
  | feedRef
  | feedField (k : Nat)
  | clockRef
  | marketRef
  | marketField (k : Nat)
  | addr
  | ctxRef
  | acctRef
  | acctVal
  | acctField (k : Nat)
  | bal (amt : UInt64)
  | balLocRef (i : Nat)
  | coin (amt : UInt64)
  | coinRef (amt : UInt64)
  | acctNew (a : AccountState)
  | lpVal (shares : UInt64)
  | marketVal (s : MarketState)
  | table
  | shareRef
  | shareField (k : Nat)
  | uid
  | feedVal (p ts ma : UInt64)
  | event
  | uninit
  deriving Repr, DecidableEq, Inhabited

/-- Read a `Market` field through a reference (`readRef`). -/
def MarketState.read (s : MarketState) : Nat → Option Operand
  | 0 => some (.u64 s.longSize)
  | 1 => some (.u64 s.shortSize)
  | 2 => some (.u64 s.fundingBps)
  | 3 => some (.u64 s.lastFundingMs)
  | 4 => some (.u128 s.fundingLong)
  | 5 => some (.u128 s.fundingShort)
  | 7 => some (.bal s.vault)
  | 8 => some (.bal s.liquidity)
  | 9 => some (.u64 s.openFeeBps)
  | 10 => some (.bal s.insurance)
  | 11 => some (.u64 s.maxLeverage)
  | 12 => some (.u64 s.lpSupply)
  | 13 => some (.u64 s.mmrBps)
  | 14 => some (.u64 s.maxSize)
  | 15 => some (.bool s.paused)
  | 16 => some .addr
  | _ => none

/-- Write a `Market` field through a mutable reference (`writeRef`); the value must have the field's type. -/
def MarketState.write (s : MarketState) : Nat → Operand → Option MarketState
  | 0, .u64 x => some { s with longSize := x }
  | 1, .u64 x => some { s with shortSize := x }
  | 2, .u64 x => some { s with fundingBps := x }
  | 3, .u64 x => some { s with lastFundingMs := x }
  | 4, .u128 x => some { s with fundingLong := x }
  | 5, .u128 x => some { s with fundingShort := x }
  | 7, .bal x => some { s with vault := x }
  | 8, .bal x => some { s with liquidity := x }
  | 9, .u64 x => some { s with openFeeBps := x }
  | 10, .bal x => some { s with insurance := x }
  | 11, .u64 x => some { s with maxLeverage := x }
  | 12, .u64 x => some { s with lpSupply := x }
  | 13, .u64 x => some { s with mmrBps := x }
  | 14, .u64 x => some { s with maxSize := x }
  | 15, .bool x => some { s with paused := x }
  | _, _ => none

/-- Read an `Account` field through a reference (`readRef`). -/
def AccountState.read (a : AccountState) : Nat → Option Operand
  | 0 => some (.u64 a.size)
  | 1 => some (.bool a.isLong)
  | 2 => some (.u64 a.entryPrice)
  | 3 => some (.u128 a.fundingEntry)
  | 4 => some (.u64 a.collateral)
  | _ => none

/-- Write one of the `Account` fields (0 size, 1 is_long, 2 entry_price, 3 funding_entry, 4 collateral). -/
def AccountState.write (a : AccountState) : Nat → Operand → Option AccountState
  | 0, .u64 v => some { a with size := v }
  | 1, .bool v => some { a with isLong := v }
  | 2, .u64 v => some { a with entryPrice := v }
  | 3, .u128 v => some { a with fundingEntry := v }
  | 4, .u64 v => some { a with collateral := v }
  | _, _ => none

/-- The fields of the object the call mutates: its `u64` fields, in declaration order. -/
structure M where
  pc : Nat
  locals : List Operand
  stack : List Operand
  obj : List UInt64
  /-- The `u64` fields of the `PriceFeed` reference the call reads (price, ts_ms, max_age_ms). -/
  feed : List UInt64 := []
  /-- The `Clock` the call reads (`clock::timestamp_ms`). -/
  now : UInt64 := 0
  /-- The `Market` behind the `&mut Market` reference. -/
  mkt : MarketState := {}
  /-- Whether the `Market`'s `accounts` table contains the caller's `who` address. -/
  acctPresent : Bool := true
  /-- The `Account` stored at `who` in the `Market`'s `accounts` table. -/
  acct : AccountState := {}
  /-- Whether the caller's `sender` address equals the admin address read in this call. -/
  senderIsAdmin : Bool := true
  /-- The `LpShare.shares` amount behind the `&LpShare` reference. -/
  share : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

inductive Step where
  | yield (m : M)
  | done (m : M)
  | err (e : Err)

inductive Out where
  | ok (m : M)
  | err (e : Err)
  deriving Repr, DecidableEq, Inhabited

/-- An abort, with the bytecode `abort` code Move uses: 0x20002 for a stack underflow, 0x20003 for an empty local,
0x20005 for a field reference out of range. -/
def abortCode (e : Err) : Option UInt64 :=
  match e with | .moveAbort c => some c | .arithmeticOverflow => none | _ => none

def step (code : List Ins) (m : M) : Step :=
  match code[m.pc]? with
  | none => .err (.moveAbort 0xff)
  | some ins =>
    match ins with
    | .ret => .done m
    | .copyLoc i =>
      match m.locals[i]? with
      | none | some .uninit => .err (.moveAbort 0x20003)
      | some v => .yield { m with stack := v :: m.stack, pc := m.pc + 1 }
    | .moveLoc i =>
      match m.locals[i]? with
      | none | some .uninit => .err (.moveAbort 0x20003)
      | some v => .yield { m with stack := v :: m.stack, locals := m.locals.set i .uninit, pc := m.pc + 1 }
    | .stLoc i =>
      match m.stack with
      | [] => .err (.moveAbort 0x20002)
      | v :: t => .yield { m with stack := t, locals := m.locals.set i v, pc := m.pc + 1 }
    | .ldU64 v => .yield { m with stack := .u64 v :: m.stack, pc := m.pc + 1 }
    | .ldConst128 v => .yield { m with stack := .u128 v :: m.stack, pc := m.pc + 1 }
    | .ldU128 v => .yield { m with stack := .u128 v :: m.stack, pc := m.pc + 1 }
    | .callPnl =>
      -- `Call pnl_of(size, entry_price, price, is_long)`: the frame of the callee is its `pnlProgram` run, and
      -- `pnl_exec` proved that it returns `pnlResult` on every argument.
      match m.stack with
      | .bool isLong :: .u64 price :: .u64 entry :: .u64 size :: t =>
        .yield { m with stack := .u64 (pnlResult size entry price isLong) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .callEquity =>
      -- `Call equity_of(collateral, size, entry_price, is_long, price, owed)`: the model proved by `equity_exec`.
      match m.stack with
      | .u64 owed :: .u64 price :: .bool isLong :: .u64 entry :: .u64 size :: .u64 coll :: t =>
        .yield { m with stack := .u64 (equityModel coll size entry price owed isLong) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .castU128 =>
      match m.stack with
      | .u64 a :: t => .yield { m with stack := .u128 (U128.ofU64 a) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .castU64 =>
      match m.stack with
      | .u128 a :: t => .yield { m with stack := .u64 (U128.toU64 a) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .div =>
      match m.stack with
      | .u128 b :: .u128 a :: t =>
        if b = 0 then .err .arithmeticOverflow
        else .yield { m with stack := .u128 (U128.div a b) :: t, pc := m.pc + 1 }
      | .u64 b :: .u64 a :: t =>
        if b = 0 then .err .arithmeticOverflow
        else .yield { m with stack := .u64 (a / b) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .pop =>
      match m.stack with
      | [] => .err (.moveAbort 0x20002)
      | _ :: t => .yield { m with stack := t, pc := m.pc + 1 }
    | .immBorrowField k =>
      match m.stack with
      | .obj :: t => .yield { m with stack := .field k :: t, pc := m.pc + 1 }
      | .feedRef :: t => .yield { m with stack := .feedField k :: t, pc := m.pc + 1 }
      | .marketRef :: t => .yield { m with stack := .marketField k :: t, pc := m.pc + 1 }
      | .acctRef :: t => .yield { m with stack := .acctField k :: t, pc := m.pc + 1 }
      | .shareRef :: t => .yield { m with stack := .shareField k :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20003)
    | .mutBorrowField k =>
      match m.stack with
      | .obj :: t => .yield { m with stack := .field k :: t, pc := m.pc + 1 }
      | .marketRef :: t => .yield { m with stack := .marketField k :: t, pc := m.pc + 1 }
      | .acctRef :: t => .yield { m with stack := .acctField k :: t, pc := m.pc + 1 }
      | .feedRef :: t => .yield { m with stack := .feedField k :: t, pc := m.pc + 1 }
      | .shareRef :: t => .yield { m with stack := .shareField k :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20003)
    | .readRef =>
      match m.stack with
      | .field k :: t =>
        match m.obj[k]? with
        | some v => .yield { m with stack := .u64 v :: t, pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | .feedField 3 :: t => .yield { m with stack := .addr :: t, pc := m.pc + 1 }
      | .feedField k :: t =>
        match m.feed[k]? with
        | some v => .yield { m with stack := .u64 v :: t, pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | .shareField k :: t =>
        if k = 0 then .yield { m with stack := .u64 m.share :: t, pc := m.pc + 1 }
        else .err (.moveAbort 0x20005)
      | .marketField k :: t =>
        match m.mkt.read k with
        | some v => .yield { m with stack := v :: t, pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | .acctRef :: t => .yield { m with stack := .acctVal :: t, pc := m.pc + 1 }
      | .acctField k :: t =>
        match m.acct.read k with
        | some v => .yield { m with stack := v :: t, pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | _ => .err (.moveAbort 0x20002)
    | .tableContains =>
      -- `Call table::contains<address, Account>(&Table<address, Account>, address): bool`: the table's
      -- `accounts` field (field 6 of `Market`) is present as a `marketField 6` reference.
      match m.stack with
      | .addr :: .marketField 6 :: t =>
        .yield { m with stack := .bool m.acctPresent :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .tableBorrow =>
      -- `Call table::borrow<address, Account>(&Table<address, Account>, address): &Account`.
      match m.stack with
      | .addr :: .marketField 6 :: t =>
        if m.acctPresent then .yield { m with stack := .acctRef :: t, pc := m.pc + 1 }
        else .err (.moveAbort 0x20005)
      | _ => .err (.moveAbort 0x20002)
    | .immBorrowLoc i =>
      -- `ImmBorrowLoc i` on a local holding an `Account` value (the `rec` of `settle_close`).
      match m.locals[i]? with
      | some .acctVal => .yield { m with stack := .acctRef :: m.stack, pc := m.pc + 1 }
      | some (.bal _) => .yield { m with stack := .balLocRef i :: m.stack, pc := m.pc + 1 }
      | some (.feedVal _ _ _) => .yield { m with stack := .feedRef :: m.stack, pc := m.pc + 1 }
      | some (.coin amt) => .yield { m with stack := .coinRef amt :: m.stack, pc := m.pc + 1 }
      | some (.marketVal _) => .yield { m with stack := .marketRef :: m.stack, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20003)
    | .balSplitField k =>
      match m.stack with
      | .u64 amt :: .marketField j :: t =>
        if j = k then
          match m.mkt.balOf k with
          | some v =>
            if amt ≤ v then
              match m.mkt.setBal k (v - amt) with
              | some s' => .yield { m with stack := .bal amt :: t, mkt := s', pc := m.pc + 1 }
              | none => .err (.moveAbort 0x2000b)
            else .err (.moveAbort 0x2000b)
          | none => .err (.moveAbort 0x2000b)
        else .err (.moveAbort 0x20005)
      | _ => .err (.moveAbort 0x20002)
    | .balValueField k =>
      match m.stack with
      | .marketField j :: t =>
        if j = k then
          match m.mkt.balOf k with
          | some v => .yield { m with stack := .u64 v :: t, pc := m.pc + 1 }
          | none => .err (.moveAbort 0x2000b)
        else .err (.moveAbort 0x20005)
      | _ => .err (.moveAbort 0x20002)
    | .balJoinField k =>
      match m.stack with
      | .bal amt :: .marketField j :: t =>
        if j = k then
          match m.mkt.balOf k with
          | some v =>
            if v + amt < v then .err .arithmeticOverflow
            else
              match m.mkt.setBal k (v + amt) with
              | some s' => .yield { m with stack := .u64 (v + amt) :: t, mkt := s', pc := m.pc + 1 }
              | none => .err (.moveAbort 0x2000b)
          | none => .err (.moveAbort 0x2000b)
        else .err (.moveAbort 0x20005)
      | _ => .err (.moveAbort 0x20002)
    | .balValue =>
      match m.stack with
      | .balLocRef i :: t =>
        match m.locals[i]? with
        | some (.bal a) => .yield { m with stack := .u64 a :: t, pc := m.pc + 1 }
        | _ => .err (.moveAbort 0x2000b)
      | _ => .err (.moveAbort 0x20002)
    | .mutBorrowLoc i =>
      match m.locals[i]? with
      | some (.bal _) => .yield { m with stack := .balLocRef i :: m.stack, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20003)
    | .balSplit =>
      match m.stack with
      | .u64 amt :: .balLocRef i :: t =>
        match m.locals[i]? with
        | some (.bal a) =>
          if amt ≤ a then
            .yield { m with stack := .bal amt :: t, locals := m.locals.set i (.bal (a - amt)), pc := m.pc + 1 }
          else .err (.moveAbort 0x2000b)
        | _ => .err (.moveAbort 0x2000b)
      | _ => .err (.moveAbort 0x20002)
    | .balJoin =>
      match m.stack with
      | .bal amt :: .balLocRef i :: t =>
        match m.locals[i]? with
        | some (.bal a) =>
          if a + amt < a then .err .arithmeticOverflow
          else .yield { m with stack := .u64 (a + amt) :: t, locals := m.locals.set i (.bal (a + amt)), pc := m.pc + 1 }
        | _ => .err (.moveAbort 0x2000b)
      | _ => .err (.moveAbort 0x20002)
    | .coinFromBalance =>
      match m.stack with
      | .ctxRef :: .bal amt :: t => .yield { m with stack := .coin amt :: t, pc := m.pc + 1 }
      | .bal amt :: t => .yield { m with stack := .coin amt :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packWithdrawn =>
      -- `Pack[9](Withdrawn)`: the event value from `id, who, amount` as an opaque token.
      match m.stack with
      | .u64 _ :: .addr :: .addr :: t => .yield { m with stack := .event :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .coinValue =>
      -- `Call coin::value<SUI>(&Coin<SUI>): u64` on a coin reference.
      match m.stack with
      | .coinRef amt :: t => .yield { m with stack := .u64 amt :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .coinIntoBalance =>
      -- `Call coin::into_balance<SUI>(Coin<SUI>): Balance<SUI>`: the coin becomes a balance of the same amount.
      match m.stack with
      | .coin amt :: t => .yield { m with stack := .bal amt :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packAccount =>
      -- `Pack[1](Account)` from `size, is_long, entry_price, collateral, funding_entry` (top = funding_entry).
      match m.stack with
      | .u128 fe :: .u64 coll :: .u64 entry :: .bool isLong :: .u64 size :: t =>
        .yield { m with stack := .acctNew { size := size, isLong := isLong, entryPrice := entry, collateral := coll, fundingEntry := fe } :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .tableAdd =>
      -- `Call table::add<address, Account>(&mut Table, address, Account)`: installs the account.
      match m.stack with
      | .acctNew a :: .addr :: .marketField 6 :: t =>
        .yield { m with stack := t, acct := a, acctPresent := true, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packLiquidityAdded =>
      -- `Pack[6](LiquidityAdded)` from `market, who, amount, shares` (top = shares).
      match m.stack with
      | .u64 _ :: .u64 _ :: .addr :: .addr :: t =>
        .yield { m with stack := .event :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packLpShare =>
      -- `Pack[2](LpShare)` from `id: UID, market: ID, shares: u64` (top = shares).
      match m.stack with
      | .u64 sh :: .addr :: .uid :: t =>
        .yield { m with stack := .lpVal sh :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .unpackLpShare =>
      -- `Unpack[2](LpShare)` into `shares` (top), `market` (address) and `id` (UID).
      match m.stack with
      | .lpVal sh :: t =>
        .yield { m with stack := .u64 sh :: .addr :: .uid :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .objectDelete =>
      -- `Call object::delete(UID)`: drops the UID value.
      match m.stack with
      | .uid :: t => .yield { m with stack := t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .coinTakeLiq =>
      -- `Call coin::take<SUI>(&mut Balance<SUI>, u64, &mut TxContext): Coin<SUI>` on `Market.liquidity` (field 8).
      match m.stack with
      | .ctxRef :: .u64 amt :: .marketField 8 :: t =>
        match m.mkt.balOf 8 with
        | some v =>
          if decide (amt ≤ v) then
            match m.mkt.setBal 8 (v - amt) with
            | some s' => .yield { m with stack := .coin amt :: t, mkt := s', pc := m.pc + 1 }
            | none => .err (.moveAbort 0x2000b)
          else .err (.moveAbort 0x2000b)
        | none => .err (.moveAbort 0x2000b)
      | _ => .err (.moveAbort 0x20002)
    | .balZero =>
      .yield { m with stack := .bal 0 :: m.stack, pc := m.pc + 1 }
    | .tableNew =>
      match m.stack with
      | .ctxRef :: t => .yield { m with stack := .table :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packMarket =>
      -- `Pack[3](Market)` with the 18 fields in declaration order (top = accounts).
      match m.stack with
      | .table :: .bool paused :: .u64 maxSize :: .u64 maxLev :: .u64 openFee :: .u64 mmr ::
          .u64 funding :: .u64 lastFunding :: .u128 fs :: .u128 fl :: .u64 shortSize :: .u64 longSize ::
          .u64 lpSupply :: .bal ins :: .bal liq :: .bal vault :: .addr :: .uid :: t =>
        .yield { m with stack := .marketVal { longSize := longSize, shortSize := shortSize, fundingBps := funding, lastFundingMs := lastFunding, fundingLong := fl, fundingShort := fs, vault := vault, liquidity := liq, openFeeBps := openFee, insurance := ins, maxLeverage := maxLev, lpSupply := lpSupply, mmrBps := mmr, maxSize := maxSize, paused := paused } :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packMarketCreated =>
      -- `Pack[5](MarketCreated)` from `market, mmr, open_fee, max_leverage, max_size, funding_bps`.
      match m.stack with
      | .u64 _ :: .u64 _ :: .u64 _ :: .u64 _ :: .u64 _ :: .addr :: t =>
        .yield { m with stack := .event :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .shareMarket =>
      -- `Call transfer::share_object<Market>(Market)`: the constructed market becomes the current state.
      match m.stack with
      | .marketVal s :: t => .yield { m with stack := t, mkt := s, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .coinTake =>
      -- `Call coin::take<SUI>(&mut Balance<SUI>, u64, &mut TxContext): Coin<SUI>` on `Market.vault` (field 7).
      match m.stack with
      | .ctxRef :: .u64 amt :: .marketField 7 :: t =>
        match m.mkt.balOf 7 with
        | some v =>
          if decide (amt ≤ v) then
            match m.mkt.setBal 7 (v - amt) with
            | some s' => .yield { m with stack := .coin amt :: t, mkt := s', pc := m.pc + 1 }
            | none => .err (.moveAbort 0x2000b)
          else .err (.moveAbort 0x2000b)
        | none => .err (.moveAbort 0x2000b)
      | _ => .err (.moveAbort 0x20002)
    | .packClosed =>
      -- `Pack[11](Closed)`: builds the event value from `id, who, size, gain, payout` as an opaque token.
      match m.stack with
      | .u64 _ :: .u64 _ :: .u64 _ :: .addr :: .addr :: t =>
        .yield { m with stack := .event :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packOpened =>
      -- `Pack[10](Opened)` from `market (ID), who, size, is_long, entry_price, collateral` (top = collateral).
      match m.stack with
      | .u64 _ :: .u64 _ :: .bool _ :: .u64 _ :: .addr :: .addr :: t =>
        .yield { m with stack := .event :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .objectIdMarket =>
      match m.stack with
      | .marketRef :: t => .yield { m with stack := .addr :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .objectIdFeed =>
      match m.stack with
      | .feedRef :: t => .yield { m with stack := .addr :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .callObjectNew =>
      match m.stack with
      | .ctxRef :: t => .yield { m with stack := .uid :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packFeed =>
      match m.stack with
      | .u64 ma :: .u64 ts :: .u64 price :: .addr :: .uid :: t =>
        .yield { m with stack := .feedVal price ts ma :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .packPriceSet =>
      match m.stack with
      | .u64 _ :: .u64 _ :: .addr :: t => .yield { m with stack := .event :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .shareFeed =>
      match m.stack with
      | .feedVal p ts ma :: t => .yield { m with stack := t, feed := [p, ts, ma], pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .callNotional =>
      match m.stack with
      | .u64 price :: .u64 size :: t =>
        .yield { m with stack := .u128 (notionalResult size price) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .emitClosed =>
      -- `event::emit<Closed>(&Closed)`: the event value is dropped from the stack (emission is an effect).
      match m.stack with
      | _ :: t => .yield { m with stack := t, pc := m.pc + 1 }
      | [] => .err (.moveAbort 0x20002)
    | .freezeRef =>
      -- `FreezeRef` only changes the static type of a reference: `&mut T` → `&T`, same value on the stack.
      match m.stack with
      | .obj :: _ => .yield { m with pc := m.pc + 1 }
      | .feedRef :: _ => .yield { m with pc := m.pc + 1 }
      | .clockRef :: _ => .yield { m with pc := m.pc + 1 }
      | .marketRef :: _ => .yield { m with pc := m.pc + 1 }
      | .acctRef :: _ => .yield { m with pc := m.pc + 1 }
      | .ctxRef :: _ => .yield { m with pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .callFundingRate =>
      match m.stack with
      | .u64 fb :: .u64 short :: .u64 long :: t =>
        .yield { m with stack := .u64 (fundingRateResult long short fb) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .callFundingOwed =>
      match m.stack with
      | .u128 fe :: .u128 acc :: .u64 size :: t =>
        match fundingOwedStep size acc fe with
        | .ok v => .yield { m with stack := .u64 v :: t, pc := m.pc + 1 }
        | .error e => .err e
      | _ => .err (.moveAbort 0x20002)
    | .callFundingDelta =>
      match m.stack with
      | .u64 elapsed :: .u64 rate :: .u64 price :: t =>
        match fundingDeltaStep price rate elapsed with
        | .ok v => .yield { m with stack := .u128 v :: t, pc := m.pc + 1 }
        | .error e => .err e
      | _ => .err (.moveAbort 0x20002)
    | .callTsMs =>
      -- `Call clock::timestamp_ms(&Clock)`: pops the clock reference, pushes the timestamp it holds.
      match m.stack with
      | .clockRef :: t => .yield { m with stack := .u64 m.now :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .callPriceChecked =>
      -- `Call price_checked(&PriceFeed, &Clock): u64`: the feed's `price` (field 0), refused when zero
      -- (abort 3) or stale against `m.now` and `max_age_ms` (field 2, abort 2).
      match m.stack with
      | .clockRef :: .feedRef :: t =>
        if decide (m.feed.getD 0 0 = 0) then .err (.moveAbort 3)
        else
          if decide (m.feed.getD 1 0 ≤ m.now ∧ m.now - m.feed.getD 1 0 ≤ m.feed.getD 2 0) then
            .yield { m with stack := .u64 (m.feed.getD 0 0) :: t, pc := m.pc + 1 }
          else .err (.moveAbort 2)
      | _ => .err (.moveAbort 0x20002)
    | .callAccrue =>
      -- `Call accrue(&mut Market, u64, u64)`: the effect of the callee as `accrue_exec` proves it
      -- (`accrueModel` is what the 90 instructions of `accrue` compute, including their aborts).
      match m.stack with
      | .u64 now :: .u64 price :: .marketRef :: t =>
        match accrueModel m.mkt price now with
        | .ok s' => .yield { m with stack := t, mkt := s', pc := m.pc + 1 }
        | .error e => .err e
      | _ => .err (.moveAbort 0x20002)
    | .callSettleClose =>
      -- `Call settle_close(&mut Market, address, u64, &mut TxContext): Coin<SUI>`: pops the four arguments and
      -- applies `settleCloseModel` (composed from the nine tramos: `Spec.settleClose_exec` proves the 246
      -- instructions of `settle_close` compute exactly this model). The caller's `Account` is reset to zero; its
      -- `is_long` flag is kept (the model's `settleCloseAcct`).
      match m.stack with
      | .ctxRef :: .u64 price :: .addr :: .marketRef :: t =>
        match settleCloseModel m.mkt m.acct price with
        | .ok (mkt', pay) =>
          .yield { m with stack := .coin pay :: t, mkt := mkt', acct := settleCloseAcct m.acct, pc := m.pc + 1 }
        | .error e => .err e
      | _ => .err (.moveAbort 0x20002)
    | .callSender =>
      -- `Call tx_context::sender(&TxContext): address`: the caller's address, an abstract `.addr`.
      match m.stack with
      | .ctxRef :: t => .yield { m with stack := .addr :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .writeRef =>
      match m.stack with
      | .field k :: .u64 v :: t =>
        match m.obj[k]? with
        | some _ => .yield { m with stack := t, obj := m.obj.set k v, pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | .marketField k :: v :: t =>
        match m.mkt.write k v with
        | some s' => .yield { m with stack := t, mkt := s', pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | .acctField k :: v :: t =>
        match m.acct.write k v with
        | some a' => .yield { m with stack := t, acct := a', pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | .feedField k :: .u64 v :: t =>
        match m.feed[k]? with
        | some _ => .yield { m with stack := t, feed := m.feed.set k v, pc := m.pc + 1 }
        | none => .err (.moveAbort 0x20005)
      | _ => .err (.moveAbort 0x20002)
    | .add =>
      match m.stack with
      | .u64 b :: .u64 a :: t =>
        if a + b < a then .err .arithmeticOverflow
        else .yield { m with stack := .u64 (a + b) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t =>
        if U128.addOverflow a b then .err .arithmeticOverflow
        else .yield { m with stack := .u128 (U128.add a b) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .sub =>
      match m.stack with
      | .u64 b :: .u64 a :: t =>
        if a < b then .err .arithmeticOverflow
        else .yield { m with stack := .u64 (a - b) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t =>
        if U128.subOverflow a b then .err .arithmeticOverflow
        else .yield { m with stack := .u128 (U128.sub a b) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .mul =>
      match m.stack with
      | .u64 b :: .u64 a :: t =>
        if a == 0 then .yield { m with stack := .u64 0 :: t, pc := m.pc + 1 }
        else if (a * b) / a == b then .yield { m with stack := .u64 (a * b) :: t, pc := m.pc + 1 }
        else .err .arithmeticOverflow
      | .u128 b :: .u128 a :: t =>
        if a = 0 then .yield { m with stack := .u128 0 :: t, pc := m.pc + 1 }
        else if U128.div (U128.mul a b) a = b then
          .yield { m with stack := .u128 (U128.mul a b) :: t, pc := m.pc + 1 }
        else .err .arithmeticOverflow
      | _ => .err (.moveAbort 0x20002)
    | .lt =>
      match m.stack with
      | .u64 b :: .u64 a :: t => .yield { m with stack := .bool (a < b) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t => .yield { m with stack := .bool (a < b) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .le =>
      match m.stack with
      | .u64 b :: .u64 a :: t => .yield { m with stack := .bool (a ≤ b) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t => .yield { m with stack := .bool (a ≤ b) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .gt =>
      match m.stack with
      | .u64 b :: .u64 a :: t => .yield { m with stack := .bool (b < a) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t => .yield { m with stack := .bool (b < a) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .ge =>
      match m.stack with
      | .u64 b :: .u64 a :: t => .yield { m with stack := .bool (b ≤ a) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t => .yield { m with stack := .bool (b ≤ a) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .eq =>
      match m.stack with
      | .u64 b :: .u64 a :: t => .yield { m with stack := .bool (a == b) :: t, pc := m.pc + 1 }
      | .bool y :: .bool x :: t => .yield { m with stack := .bool (x == y) :: t, pc := m.pc + 1 }
      | .u128 b :: .u128 a :: t => .yield { m with stack := .bool (decide (a = b)) :: t, pc := m.pc + 1 }
      | .addr :: .addr :: t => .yield { m with stack := .bool m.senderIsAdmin :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .not =>
      match m.stack with
      | .bool x :: t => .yield { m with stack := .bool (!x) :: t, pc := m.pc + 1 }
      | _ => .err (.moveAbort 0x20002)
    | .ldTrue => .yield { m with stack := .bool true :: m.stack, pc := m.pc + 1 }
    | .ldFalse => .yield { m with stack := .bool false :: m.stack, pc := m.pc + 1 }
    | .brTrue target =>
      match m.stack with
      | .bool x :: t => .yield { m with stack := t, pc := (if x then target else m.pc + 1) }
      | _ => .err (.moveAbort 0x20002)
    | .brFalse target =>
      match m.stack with
      | .bool x :: t => .yield { m with stack := t, pc := (if !x then target else m.pc + 1) }
      | _ => .err (.moveAbort 0x20002)
    | .branch target => .yield { m with pc := target }
    | .abort code => .err (.moveAbort code)

def exec (code : List Ins) : Nat → M → Out
  | 0, _ => .err (.moveAbort 0xf0001)
  | fuel + 1, m =>
    match step code m with
    | .yield m' => exec code fuel m'
    | .done m' => .ok m'
    | .err e => .err e

/-- A free function of `u64` parameters: the arguments are the locals, in order. -/
def callArgs (args : List UInt64) : M :=
  { pc := 0, locals := args.map Operand.u64, stack := [], obj := [] }

/-- A free function: the arguments are the locals, in order (any mix of operand kinds). -/
def callFn (args : List Operand) : M :=
  { pc := 0, locals := args, stack := [], obj := [] }

/-- A free function with `n` locals: the arguments, then `.uninit` up to `n`. -/
def callFnN (n : Nat) (args : List Operand) : M :=
  { pc := 0, locals := args ++ List.replicate (n - args.length) .uninit, stack := [], obj := [] }

/-- Enter a one-object function `(obj : &mut T, amt : u64)`. -/
def callMachine (fs : List UInt64) (amt : UInt64) : M :=
  { pc := 0, locals := [.obj, .u64 amt], stack := [], obj := fs }

/-! ## `counter::add`

`hello::counter::Counter` is `{ id : UID, value : u64 }`; `value` is its only `u64` field, index 0 here. The
disassembly of `counter::add` is

```
0 CopyLoc[0]  1 ImmBorrowField[0](Counter.value)  2 ReadRef  3 MoveLoc[1]  4 Add
5 MoveLoc[0]  6 MutBorrowField[0](Counter.value)  7 WriteRef  8 Ret
```
-/

def addProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 0, .readRef, .moveLoc 1, .add, .moveLoc 0, .mutBorrowField 0, .writeRef, .ret]

theorem getD_cons_zero' {α : Type} (a : α) (l : List α) (d : α) : (a :: l).getD 0 d = a := rfl

@[simp] theorem not_lt_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : ¬ (a + b < a) := by
  intro hlt
  rw [UInt64.lt_iff_toNat_lt, Kit.add_toNat h] at hlt
  omega

theorem lt_add_of_overflow {a b : UInt64} (h : ¬ a.toNat + b.toNat < 2 ^ 64) : a + b < a := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  by_cases ha0 : a.toNat = 0
  · -- a = 0: the sum wraps to b, and 0 + b < b fails; cannot overflow with a = 0
    omega
  · omega

/-- `counter::add` on an object with `u64` fields `a :: tl` and argument `amt`: it returns with the first field
replaced by the sum, or aborts on overflow. -/
theorem add_exec (a : UInt64) (tl : List UInt64) (amt : UInt64) :
    exec addProgram 9 (callMachine (a :: tl) amt) =
      if a.toNat + amt.toNat < 2 ^ 64 then
        .ok { pc := 8, locals := [.uninit, .uninit], stack := [], obj := (a + amt) :: tl }
      else .err .arithmeticOverflow := by
  split
  · rename_i h
    simp only [exec, addProgram, callMachine, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      not_lt_add h, List.set_cons_zero, List.set_cons_succ, ite_false, Nat.reduceAdd]
  · rename_i h
    simp only [exec, addProgram, callMachine, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      lt_add_of_overflow h, List.set_cons_zero, List.set_cons_succ, ite_true]

/-! ## `counter::sub` and a guard with a branch

`sub` compiles to the same shape as `add` with `Sub` in place of `Add`; `guardProgram` is the shape of an
`assert!`: read the field, compare with the argument with `Lt`, `BrFalse` past an `Abort` with the code. -/

def subProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 0, .readRef, .moveLoc 1, .sub, .moveLoc 0, .mutBorrowField 0, .writeRef, .ret]

theorem sub_exec (a : UInt64) (tl : List UInt64) (amt : UInt64) :
    exec subProgram 9 (callMachine (a :: tl) amt) =
      if amt ≤ a then
        .ok { pc := 8, locals := [.uninit, .uninit], stack := [], obj := (a - amt) :: tl }
      else .err .arithmeticOverflow := by
  split
  · rename_i h
    have hlt : ¬ (a < amt) := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
    simp only [exec, subProgram, callMachine, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hlt, List.set_cons_zero, List.set_cons_succ, ite_false, Nat.reduceAdd]
  · rename_i h
    have hlt : a < amt := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
    simp only [exec, subProgram, callMachine, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hlt, List.set_cons_zero, List.set_cons_succ, ite_true]

def guardProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 0, .readRef, .moveLoc 1, .lt, .brFalse 7, .abort 9, .ret]

/-- `assert!(value >= amt)` on field 0: returns when the field is at least `amt`, aborts with 9 otherwise. -/
theorem guard_exec (a : UInt64) (tl : List UInt64) (amt : UInt64) :
    exec guardProgram 8 (callMachine (a :: tl) amt) =
      if amt ≤ a then
        .ok { pc := 7, locals := [.obj, .uninit], stack := [], obj := a :: tl }
      else .err (.moveAbort 9) := by
  split
  · rename_i h
    have hlt : ¬ (a < amt) := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
    simp only [exec, guardProgram, callMachine, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hlt, decide_false, Bool.not_false, List.set_cons_zero, List.set_cons_succ, ite_true, Nat.reduceAdd]
  · rename_i h
    have hlt : a < amt := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
    simp only [exec, guardProgram, callMachine, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hlt, decide_true, Bool.not_true, ite_false, Bool.false_eq_true, List.set_cons_zero, List.set_cons_succ, Nat.reduceAdd]

/-! ## Layer 1: the pure `u128` functions of `perps::market`

The compiled bodies (sui 1.86.1): `notional_of(size, price) = ((size as u128) * (price as u128)) / 1000000`
(8 instructions: `MoveLoc CastU128 MoveLoc CastU128 Mul LdConst(u128) Div Ret`) and
`funding_delta(price, rate_bps, elapsed) = (price * rate_bps * elapsed) / (10000 * 3600000)` (13 instructions).
These are the two functions of the module whose bytecode needs no frames, no object and no framework call. -/

def notionalProgram : List Ins :=
  [.moveLoc 0, .castU128, .moveLoc 1, .castU128, .mul, .ldConst128 (U128.ofNat 1000000), .div, .ret]

def fundingDeltaProgram : List Ins :=
  [.moveLoc 0, .castU128, .moveLoc 1, .castU128, .mul, .moveLoc 2, .castU128, .mul,
   .ldConst128 (U128.ofNat 10000), .ldConst128 (U128.ofNat 3600000), .mul, .div, .ret]

/-! ## Refinement of a `MoveCall` on an object

A `MoveCall` of one object `&mut T` and one `u64`: what the block does (`Kit.moveCallFieldAdd`) against what the
bytecode does (`exec`), on the same object. -/

/-- A Move function on a struct of `u64` fields, called on one object with one `u64` argument, and the state
property before and after the call. -/
structure ModuleSpec where
  ty : String
  func : String
  obj : ObjectId
  arg : UInt64
  pre : PTBState → Prop
  post : PTBState → PTBState → Prop

/-- `prog` (field `field` of the object's `u64` fields) refines `spec`: on a well-formed block, for every object of
type `spec.ty` the block may mutate and every state meeting `spec.pre`, the bytecode returns normally exactly when
the block's call succeeds, and then `spec.post` holds of the block's before and after states. -/
def RefinesModule (prog : List Ins) (fuel field : Nat) (spec : ModuleSpec) : Prop :=
  ∀ (s : PTBState) (o : Obj) (fs : List UInt64),
    s.WF → s.lookup spec.obj = some o → o.data = .struct spec.ty fs → o.mutable = true → spec.pre s →
      ((∃ m', exec prog fuel (callMachine fs spec.arg) = .ok m') ↔
        ∃ s', moveCallFieldAdd spec.func spec.ty field spec.obj spec.arg s = .ok () s' ∧ spec.post s s')

/-- The block's side of a one-field `add`: the whole effect, with the overflow check. -/
theorem moveCallFieldAdd_cons {func ty : String} {id : ObjectId} {o : Obj} {a : UInt64} {tl : List UInt64}
    {s : PTBState} (ho : s.lookup id = some o) (hmut : o.mutable = true)
    (hdata : o.data = .struct ty (a :: tl)) (amt : UInt64) :
    moveCallFieldAdd func ty 0 id amt s =
      if a.toNat + amt.toNat < 2 ^ 64 then
        .ok () { s with objs := put id { o with data := .struct ty ((a + amt) :: tl) } s.objs,
                        cmds := s.cmds ++ [.moveCall ty func o.arg [amt]] }
      else .err .arithmeticOverflow := by
  have hlen : (0 < tl.length + 1) = True := by simp
  unfold moveCallFieldAdd
  simp only [PTBM.bind_apply, PTBM.getObj, ho, hdata, PTBM.require_apply, List.length_cons,
    beq_self_eq_true, hlen, PTBM.get_apply, PTBM.set_apply, checkedAdd64_eq, ↓reduceIte,
    getD_cons_zero', decide_true]
  by_cases h : a.toNat + amt.toNat < 2 ^ 64 <;> simp [h, hmut]

/-- The block's side of a call on a struct with no `u64` field: there is no field to add to, so it fails. -/
theorem moveCallFieldAdd_nil {func ty : String} {id : ObjectId} {o : Obj} {s : PTBState}
    (ho : s.lookup id = some o) (hmut : o.mutable = true) (hdata : o.data = .struct ty []) (amt : UInt64) :
    moveCallFieldAdd func ty 0 id amt s = .err .typeMismatch := by
  unfold moveCallFieldAdd
  simp [PTBM.bind_apply, PTBM.getObj, ho, hdata, PTBM.require_apply, hmut]

/-- The bytecode of `add` on a struct with no `u64` field: `readRef` finds no field 0. -/
theorem add_exec_nil (amt : UInt64) :
    exec addProgram 9 (callMachine [] amt) = .err (.moveAbort 0x20005) := by
  simp [exec, addProgram, callMachine, step]

def counterTy : String := "hello::counter::Counter"

/-- What `counter::add(c : &mut Counter, amt : u64)` promises: `value` grows by `amt` (an abort on overflow, which
is no state at all), and nothing else in the block changes. -/
def counterSpec (id : ObjectId) (amt : UInt64) : ModuleSpec where
  ty := counterTy
  func := "add"
  obj := id
  arg := amt
  pre := fun _ => True
  post := fun s s' =>
    ∀ (o : Obj) (fs : List UInt64),
      s.lookup id = some o → o.data = .struct counterTy fs → o.mutable = true →
      ∃ m, s'.lookup id = some { o with data := .struct counterTy (fs.set 0 m) } ∧
        m.toNat = (fs.getD 0 0).toNat + amt.toNat ∧
        (∀ j, j ≠ id → s'.lookup j = s.lookup j) ∧ s'.nextId = s.nextId ∧ s'.WF ∧
        ∀ t, supply t s' = supply t s

/-- The refinement of `counter::add`, against the block's `MoveCall` and its postcondition: the compiled bytecode
(`addProgram`, proved equal to what the Sui compiler emits by `lsk test`) returns normally exactly when the call
succeeds, including when the addition overflows. -/
theorem add_refines_iff (id : ObjectId) (amt : UInt64) (s : PTBState) (o : Obj) (fs : List UInt64)
    (hwf : s.WF) (hlook : s.lookup id = some o) (hdata : o.data = .struct counterTy fs) (hmut : o.mutable = true) :
    (∃ m', exec addProgram 9 (callMachine fs amt) = .ok m') ↔
      ∃ s', moveCallFieldAdd "add" counterTy 0 id amt s = .ok () s' ∧ (counterSpec id amt).post s s' := by
  cases fs with
  | nil =>
    constructor
    · rintro ⟨m', hm'⟩; rw [add_exec_nil] at hm'; cases hm'
    · rintro ⟨s', hs', _⟩; rw [moveCallFieldAdd_nil hlook hmut hdata amt] at hs'; cases hs'
  | cons a tl =>
    have hcall := moveCallFieldAdd_cons (func := "add") (ty := counterTy) (id := id) (a := a) (tl := tl)
      (o := o) hlook hmut hdata amt
    rw [hcall]
    constructor
    · rintro ⟨m', hm'⟩
      rw [add_exec] at hm'
      by_cases h : a.toNat + amt.toNat < 2 ^ 64
      · rw [ite_eq_left h] at hm'
        let s1 : PTBState :=
          { s with objs := put id { o with data := .struct counterTy ((a + amt) :: tl) } s.objs,
                   cmds := s.cmds ++ [.moveCall counterTy "add" o.arg [amt]] }
        have hok : (if a.toNat + amt.toNat < 2 ^ 64 then Res.ok () s1 else Res.err .arithmeticOverflow) = .ok () s1 := by
          simp [h]
        refine ⟨s1, hok, ?_⟩
        show (counterSpec id amt).post s s1
        simp only [counterSpec]
        intro o' fs' h1 h2 h3
        rw [hlook] at h1; injection h1 with h1; subst h1
        rw [hdata] at h2; injection h2 with _ h2; subst h2
        refine ⟨a + amt, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s1, PTBState.lookup]
          exact (find_put_same hlook).trans (by simp)
        · rw [getD_cons_zero', Kit.add_toNat h]
        · intro j hj; exact (find_put_other hj : find j (put id _ s.objs) = find j s.objs)
        · rfl
        · refine ⟨?_, ?_⟩
          · intro p hp
            have : p.1 ∈ (put id _ s.objs).map (·.1) := List.mem_map_of_mem hp
            rw [map_fst_put] at this
            obtain ⟨q, hq, he⟩ := List.mem_map.mp this
            have h1 := hwf.fresh q hq
            rw [he] at h1
            exact h1
          · rw [map_fst_put]; exact hwf.nodup
        · intro t
          have hp := worths_put (ty := t) (o := { o with data := .struct counterTy ((a + amt) :: tl) }) (x := o) hlook
          have h1 : worth t o.data = 0 := by rw [hdata]; rfl
          have h2 : worth t { o with data := .struct counterTy ((a + amt) :: tl) }.data = 0 := rfl
          simp only [s1, supply]
          omega
      · rw [ite_eq_right h] at hm'; cases hm'
    · rintro ⟨s', hs', hpost⟩
      by_cases h : a.toNat + amt.toNat < 2 ^ 64
      · rw [ite_eq_left h] at hs'
        cases hs'
        exact ⟨{ pc := 8, locals := [.uninit, .uninit], stack := [], obj := (a + amt) :: tl },
          by rw [add_exec]; simp [h]⟩
      · rw [ite_eq_right h] at hs'; cases hs'

/-- `RefinesModule` for `counter::add`. -/
theorem add_refines (id : ObjectId) (amt : UInt64) :
    RefinesModule addProgram 9 0 (counterSpec id amt) := by
  intro s o fs hwf hlook hdata hmut hpre
  exact add_refines_iff id amt s o fs hwf hlook hdata hmut

end Spec
