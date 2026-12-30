import Kit
import Spec
import Spec.PerpsDecode

/-!
# `lsk-tool`: the parts of `lsk` that need the library

* `check <file.mv>`: decodes the module the Sui compiler built (with leansui's decoder) and checks that `counter::add`
  is exactly `Spec.addProgram`, the program `Spec.add_refines` is proved about;
* `decode <file.mv>`: prints every function of the module as `Spec` instructions;
* `test`: runs the model on scenarios and checks what the theorems say (conservation, overflow, failed blocks),
  plus a best-effort `perps::market` bytecode check (`LSK_PERPS_MV` or the default `market.mv` path; skipped if absent);
* `ptb <file.mv>`: prints a `sui client ptb` script for a demo block.
-/

open Kit Spec

abbrev CM := Move.Format.CompiledModule

def die (msg : String) : IO α := throw (IO.userError msg)

def readFile (path : String) : IO ByteArray := IO.FS.readBinFile path

def decodeFile (path : String) : IO CM := do
  let bytes ← readFile path
  match Spec.decodeBytes bytes with
  | .ok m => pure m
  | .error e => die s!"lsk: {path}: {e}"

def cmdCheck (path : String) : IO UInt32 := do
  let m ← decodeFile path
  match Spec.checkCounter m with
  | .ok () =>
    IO.println s!"OK  {path}: module `{Spec.moduleName m}`, functions `add` (and `sub`, when present) are the Spec programs"
    IO.println s!"    add: {repr Spec.addProgram}"
    pure 0
  | .error e =>
    IO.println s!"FAIL {path}: {e}"
    pure 1

/-- The model's verdict for `counter::add` or `counter::sub` on a counter whose field is `init`: `ok` or
`err:<err>`. -/
def cmdVerdict (prog initStr amtStr : String) : IO UInt32 := do
  let some init := initStr.toNat? | die s!"not a number: {initStr}"
  let some amt := amtStr.toNat? | die s!"not a number: {amtStr}"
  let initU : UInt64 := UInt64.ofNat init
  let amtU : UInt64 := UInt64.ofNat amt
  let out := if prog == "sub" then Spec.exec Spec.subProgram 9 (Spec.callMachine [initU] amtU)
    else Spec.exec Spec.addProgram 9 (Spec.callMachine [initU] amtU)
  match out with
  | .ok _ => IO.println "ok"
  | .err e => IO.println s!"err:{repr e}"
  pure 0

def cmdDecode (path : String) : IO UInt32 := do
  let m ← decodeFile path
  IO.println s!"module {Spec.moduleName m} ({m.functionDefs.size} functions)"
  for (name, code) in Spec.functionsOf m do
    match code with
    | none => IO.println s!"  {name}: (native or no body)"
    | some _ =>
      match Spec.resolveProgram m name with
      | .ok p => IO.println s!"  {name}: {repr p}"
      | .error e => IO.println s!"  {name}: {e}"
  pure 0

/-! ## The model on concrete blocks -/

def suiTy : String := "0x2::sui::SUI"

def coinObj (id owner : Nat) (bal : UInt64) (arg : Arg) : ObjectId × Obj :=
  (id, { version := 1, digest := 100 + id, owner := .address owner, mutable := true, hasStore := true,
         data := .coin suiTy bal, arg := arg })

def counterObj (id : ObjectId) (fs : List UInt64) (arg : Arg) : ObjectId × Obj :=
  (id, { version := 3, digest := 77, owner := .shared 3, mutable := true, hasStore := true,
         data := .struct Spec.counterTy fs, arg := arg })

def demo : PTBState :=
  { sender := 0xA, objs := [coinObj 0 0xA 1000 (.input 0), counterObj 1 [5] (.input 1)], nextId := 2 }

def demoBlock : PTBM Unit := do
  let outs ← splitCoin 0 [100, 200]
  match outs with
  | [a, b] =>
    transferObject a 0xB
    transferObject b 0xB
  | _ => PTBM.fail .unexpectedSplitResult

def check (name : String) (b : Bool) : IO (Nat × Nat) := do
  IO.println s!"{(if b then "PASS" else "FAIL")}  {name}"
  pure (1, if b then 1 else 0)

def cmdTest : IO UInt32 := do
  let mut total := 0
  let mut ok := 0
  -- 1. a block that splits a coin and sends both parts: the money is conserved and the block ends
  match PTBM.run demoBlock demo with
  | .ok () s =>
    let (t, o) ← check "splitCoins+transferObjects: block ends cleanly" True
    total := total + t; ok := ok + o
    let (t, o) ← check "supply of SUI unchanged" (supply suiTy s = supply suiTy demo)
    total := total + t; ok := ok + o
    let (t, o) ← check "coin 0 holds 700 left" (balanceOf 0 s = some 700)
    total := total + t; ok := ok + o
    let (t, o) ← check "the two new coins hold 100 and 200"
      (balanceOf 2 s = some 100 ∧ balanceOf 3 s = some 200)
    total := total + t; ok := ok + o
    let (t, o) ← check "both new coins went to 0xB" ((s.lookup 2).map (·.owner) == some (Owner.address 0xB))
    total := total + t; ok := ok + o
    IO.println s!"    cmds: {cmdsJson s.cmds}"
  | .err e =>
    let (t, o) ← check s!"splitCoins+transferObjects: expected success, got {repr e}" False
    total := total + t; ok := ok + o
  -- 2. splitting more than the balance fails, and a failed block changes nothing (run gives no state)
  let bad : PTBM Unit := do let _ ← splitCoin 0 [1001]; pure ()
  let (t, o) ← check "splitCoin 1001 of a 1000 balance fails with insufficientCoinBalance"
    (match PTBM.run bad demo with | .err .insufficientCoinBalance => true | _ => false)
  total := total + t; ok := ok + o
  -- 3. an unused new coin: the block fails at the end
  let leaky : PTBM Unit := do let _ ← splitCoin 0 [100]; pure ()
  let (t, o) ← check "a block that leaves a new coin in flight ends with unusedValueWithoutDrop"
    (match PTBM.run leaky demo with | .err .unusedValueWithoutDrop => true | _ => false)
  total := total + t; ok := ok + o
  -- 4. counter::add from the model: value 5 + 7 = 12, and overflow is refused
  let (t, o) ← check "counter::add: 5 + 7 = 12"
    (match PTBM.run (moveCallFieldAdd "add" Spec.counterTy 0 1 7) demo with
     | .ok () s => match s.lookup 1 with | some o => o.data == .struct Spec.counterTy [12] | none => false
     | .err _ => false)
  total := total + t; ok := ok + o
  let (t, o) ← check "counter::add: 5 + 2^64-1 is arithmeticOverflow"
    (match PTBM.run (moveCallFieldAdd "add" Spec.counterTy 0 1 18446744073709551615) demo with
     | .err .arithmeticOverflow => true | _ => false)
  total := total + t; ok := ok + o
  -- 5. the bytecode program agrees: overflow gives the same error in the machine
  let (t, o) ← check "counter::add bytecode: 5 + 7 returns, sum in field 0"
    (match exec Spec.addProgram 9 (callMachine [5] 7) with
     | .ok m => m.obj == [12] | .err _ => false)
  total := total + t; ok := ok + o
  let (t, o) ← check "counter::add bytecode: overflow aborts with the same arithmetic error"
    (match exec Spec.addProgram 9 (callMachine [5] 18446744073709551615) with
     | .err .arithmeticOverflow => true | _ => false)
  total := total + t; ok := ok + o
  -- 6. counter::sub: 7 - 2 = 5; 2 - 7 is arithmeticOverflow; the guard branches on Lt and aborts 9
  let (t, o) ← check "counter::sub: 7 - 2 = 5"
    (match exec Spec.subProgram 9 (callMachine [7] 2) with | .ok m => m.obj == [5] | _ => false)
  total := total + t; ok := ok + o
  let (t, o) ← check "counter::sub: 2 - 7 is arithmeticOverflow"
    (match exec Spec.subProgram 9 (callMachine [2] 7) with | .err .arithmeticOverflow => true | _ => false)
  total := total + t; ok := ok + o
  let (t, o) ← check "guard: 7 >= 5 returns"
    (match exec Spec.guardProgram 8 (callMachine [7] 5) with | .ok _ => true | _ => false)
  total := total + t; ok := ok + o
  let (t, o) ← check "guard: 3 >= 5 aborts with 9"
    (match exec Spec.guardProgram 8 (callMachine [3] 5) with | .err (.moveAbort 9) => true | _ => false)
  total := total + t; ok := ok + o
  -- 7. settle_close machine arms: balance join returns the new amount, freezeRef on a market ref,
  -- packClosed/emitClosed, coin::from_balance with the context, table::borrow_mut + acct writes
  let (t, o) <- check "balJoinField: 5 into 10 gives 15 and pushes the new amount"
    (match exec [Spec.Ins.balJoinField 8, .ret] 3
        { pc := 0, locals := [], stack := [.bal 5, .marketField 8], obj := [], mkt := { liquidity := 10 } } with
     | .ok m => m.stack == [.u64 15] && m.mkt.liquidity == 15 | _ => false)
  total := total + t; ok := ok + o
  let (t, o) <- check "freezeRef + object::id<Market> yields an address"
    (match exec [.freezeRef, .objectIdMarket, .ret] 4
        { pc := 0, locals := [], stack := [.marketRef], obj := [] } with
     | .ok m => m.stack == [.addr] | _ => false)
  total := total + t; ok := ok + o
  let (t, o) <- check "packClosed builds an event and emitClosed drops it"
    (match exec [.packClosed, .emitClosed, .ret] 4
        { pc := 0, locals := [], stack := [.u64 3, .u64 2, .u64 1, .addr, .addr], obj := [] } with
     | .ok m => m.stack == [] | _ => false)
  total := total + t; ok := ok + o
  let (t, o) <- check "coin::from_balance with the ctx above the balance yields Coin<SUI>"
    (match exec [.coinFromBalance, .ret] 3
        { pc := 0, locals := [], stack := [.ctxRef, .bal 7], obj := [] } with
     | .ok m => m.stack == [.coin 7] | _ => false)
  total := total + t; ok := ok + o
  let (t, o) <- check "table::borrow_mut + zeroing of Account.size"
    (match exec [.tableBorrow, .stLoc 7, .ldU64 0, .copyLoc 7, .mutBorrowField 0, .writeRef, .ret] 12
        { pc := 0, locals := List.replicate 8 .uninit,
          stack := [.addr, .marketField 6], obj := [], acct := { size := 9 } } with
     | .ok m => m.acct.size == 0 && m.locals[7]? == some .acctRef | _ => false)
  total := total + t; ok := ok + o
  -- 8. best-effort: check the compiled perps::market bytecode against the Spec literals when present.
  --    A missing file is skipped (the model checks above are the only hard requirement); a present
  --    file is reported here and makes the command exit non-zero if the decoded bodies differ.
  let mvPath ← match ← IO.getEnv "LSK_PERPS_MV" with
    | some p => pure p
    | none => pure "/home/aethel117/lean-sui-perps/Move/build/perps/bytecode_modules/market.mv"
  let mut mvOk := true
  if ← System.FilePath.pathExists mvPath then
    match ← Spec.checkMarketProgramsFile mvPath with
    | .ok msg =>
      IO.println s!"PASS  perps::market market.mv: {msg}"
    | .error e =>
      IO.println s!"FAIL  perps::market market.mv: {e}"
      mvOk := false
  else
    IO.println s!"SKIP  perps::market market.mv: {mvPath} not found (set LSK_PERPS_MV to check one)"
  IO.println s!"{ok}/{total} checks passed"
  pure (if ok == total ∧ mvOk then 0 else 1)

def cmdPtb : IO UInt32 := do
  match PTBM.run demoBlock demo with
  | .ok () s => IO.println (ptbScript s)
  | .err e => IO.println s!"demo block failed: {repr e}"
  pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", path] => cmdCheck path
  | ["decode", path] => cmdDecode path
  | ["verdict", prog, init, amt] => cmdVerdict prog init amt
  | ["test"] => cmdTest
  | ["ptb"] => cmdPtb
  | _ =>
    IO.println "usage: lsk-tool {check <file.mv> | decode <file.mv> | test | ptb}"
    pure 2
