import Spec.Decode

/-!
# Emitting Sui Move `.mv` modules from `Spec.Ins`

This is the serialization side of the Lean-to-Move-bytecode path. `emitModule` / `emitBytes` build a minimal,
format-valid Sui Move v7 module (one `State` struct of `u64` fields, one public function `main`, a `u64`/`&mut State`
pointer parameter and as many `u64` locals as the body needs) and serialize it with
`Move.Format.serialize` from `lean-sui-client`'s `Move/Format.lean`.

The emitted body is a real bytecode body: `Spec.Ins` maps to the exact Move opcode (`.abort c` becomes
`LdU64 c; Abort`, `.ldConst128 v` becomes a `u128` constant-pool entry plus `LdConst`, `.ldU128 v` becomes a
`LdU128` immediate, branch targets are remapped from `Ins` indices to bytecode offsets). `moveEmitResolveProgram`
decodes bytes back through `Spec.decodeBytes` (i.e. `Move.Format.deserialize` + bounds checking) and mirrors
`Spec.Decode`'s mapping, adding the abort/constant-pool cases used by real v7 bytecode (`Abort` is a zero-operand
opcode, so its code comes from the immediately preceding `LdU64`, as in `Spec.PerpsDecode`).

`Spec.Decode.resolveProgram` remains the decoder for programs in its exact subset (no abort, no widened constants,
no `le/gt/ge/div/cast`); `moveEmitSpecRoundtrip` checks those with it unchanged. `moveEmitRoundtrip` checks the
general supported subset with `moveEmitResolveProgram`. The executable self-test at the bottom runs both over
concrete bodies (`Spec.addProgram`, `Spec.subProgram`, `Spec.guardProgram`, `Spec.notionalProgram`, ...).

Trust boundary: the byte layout is produced and parsed by `Move.Format.serialize` / `Move.Format.deserialize`
(itself a port of Mysten's `move-binary-format`); the round-trip checks are executable (`#eval`), not a theorem
over `ByteArray` — the only trusted serializer steps are `Move.Format.serialize` and `Spec.decodeBytes`. No `sorry`,
`native_decide`, or new axioms are used here.
-/

namespace Spec

open Move.Format

/-! ## Small byte helpers -/

private def u128ToLE (v : U128) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 16
  let mut n : Nat := v.val
  for _ in [0:16] do
    out := out.push (n % 256).toUInt8
    n := n / 256
  return out

private def u128FromLE (b : ByteArray) : U128 := Id.run do
  let mut n : Nat := 0
  let mut pow : Nat := 1
  for i in [0:16] do
    if i < b.size then
      n := n + b[i]!.toNat * pow
      pow := pow * 256
  return U128.ofNat n

private def u64FromLE (b : ByteArray) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    if i < b.size then
      v := v ||| (b[i]!.toUInt64 <<< (8 * i).toUInt64)
  return v

private def pad32 (b : ByteArray) : ByteArray := Id.run do
  let mut out := b
  for _ in [0:16] do
    out := out.push 0
  return out

private def zeroAddress32 : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    out := out.push 0
  return out

/-! ## Encoding a body -/

/-- Bytecode length of one `Spec.Ins`: `Abort` expands to `LdU64 code; Abort`, everything else is one opcode. -/
private def insEncodedLen (ins : Ins) : Except String Nat :=
  match ins with
  | .copyLoc _ | .moveLoc _ | .stLoc _ | .immBorrowLoc _ | .mutBorrowLoc _
  | .immBorrowField _ | .mutBorrowField _ | .readRef | .writeRef
  | .add | .sub | .mul | .div | .lt | .le | .gt | .ge | .eq | .not
  | .ldU64 _ | .ldConst128 _ | .ldU128 _ | .castU128 | .castU64
  | .ldTrue | .ldFalse | .pop | .freezeRef
  | .brTrue _ | .brFalse _ | .branch _ | .ret => .ok 1
  | .abort _ => .ok 2
  | ins => .error s!"MoveEmit: instruction {repr ins} is not serializable to the minimal module"

private def maxFieldOf (prog : List Ins) : Nat :=
  prog.foldl (fun acc ins =>
    match ins with
    | .immBorrowField k | .mutBorrowField k => Nat.max acc k
    | _ => acc) 0

private def maxLocalOf (prog : List Ins) : Nat :=
  prog.foldl (fun acc ins =>
    match ins with
    | .copyLoc i | .moveLoc i | .stLoc i | .immBorrowLoc i | .mutBorrowLoc i => Nat.max acc i
    | _ => acc) 0

private def usesFieldBorrow (prog : List Ins) : Bool :=
  prog.any fun ins =>
    match ins with
    | .immBorrowField _ | .mutBorrowField _ => true
    | _ => false

/-- Offset of each original `Ins` in the expanded bytecode array, plus the expanded length. -/
private def computeOffsets (prog : List Ins) : Except String (Array Nat × Nat) := do
  let mut offsets : Array Nat := #[]
  let mut pos := 0
  for ins in prog do
    offsets := offsets.push pos
    let n ← insEncodedLen ins
    pos := pos + n
  pure (offsets, pos)

private def branchTargetOf (offsets : Array Nat) (n t : Nat) : Except String Nat :=
  if t < n then
    match offsets[t]? with
    | some k => .ok k
    | none => .error s!"MoveEmit: branch target {t} has no offset"
  else .error s!"MoveEmit: branch target {t} out of range for a body of {n} instructions"

/-- Expand `prog` to bytecode, interning `u128` constants and wide (`LdU128`) immediates. -/
private def buildBody (prog : List Ins) (offsets : Array Nat) (codeLen : Nat) :
    Except String (Array Bytecode × Array Constant × Array ByteArray) := do
  let n := prog.length
  let mut code : Array Bytecode := Array.emptyWithCapacity codeLen
  let mut consts : Array Constant := #[]
  let mut wide : Array ByteArray := #[]
  for ins in prog do
    match ins with
    | .copyLoc k => code := code.push { op := Opcode.copyLoc, idx := k, imm := 0 }
    | .moveLoc k => code := code.push { op := Opcode.moveLoc, idx := k, imm := 0 }
    | .stLoc k => code := code.push { op := Opcode.stLoc, idx := k, imm := 0 }
    | .immBorrowLoc k => code := code.push { op := Opcode.immBorrowLoc, idx := k, imm := 0 }
    | .mutBorrowLoc k => code := code.push { op := Opcode.mutBorrowLoc, idx := k, imm := 0 }
    | .immBorrowField k => code := code.push { op := Opcode.immBorrowField, idx := k, imm := 0 }
    | .mutBorrowField k => code := code.push { op := Opcode.mutBorrowField, idx := k, imm := 0 }
    | .readRef => code := code.push { op := Opcode.readRef, idx := 0, imm := 0 }
    | .writeRef => code := code.push { op := Opcode.writeRef, idx := 0, imm := 0 }
    | .freezeRef => code := code.push { op := Opcode.freezeRef, idx := 0, imm := 0 }
    | .add => code := code.push { op := Opcode.add, idx := 0, imm := 0 }
    | .sub => code := code.push { op := Opcode.sub, idx := 0, imm := 0 }
    | .mul => code := code.push { op := Opcode.mul, idx := 0, imm := 0 }
    | .div => code := code.push { op := Opcode.div, idx := 0, imm := 0 }
    | .lt => code := code.push { op := Opcode.lt, idx := 0, imm := 0 }
    | .le => code := code.push { op := Opcode.le, idx := 0, imm := 0 }
    | .gt => code := code.push { op := Opcode.gt, idx := 0, imm := 0 }
    | .ge => code := code.push { op := Opcode.ge, idx := 0, imm := 0 }
    | .eq => code := code.push { op := Opcode.eq, idx := 0, imm := 0 }
    | .not => code := code.push { op := Opcode.not, idx := 0, imm := 0 }
    | .ldTrue => code := code.push { op := Opcode.ldTrue, idx := 0, imm := 0 }
    | .ldFalse => code := code.push { op := Opcode.ldFalse, idx := 0, imm := 0 }
    | .castU128 => code := code.push { op := Opcode.castU128, idx := 0, imm := 0 }
    | .castU64 => code := code.push { op := Opcode.castU64, idx := 0, imm := 0 }
    | .pop => code := code.push { op := Opcode.pop, idx := 0, imm := 0 }
    | .ret => code := code.push { op := Opcode.ret, idx := 0, imm := 0 }
    | .ldU64 v => code := code.push { op := Opcode.ldU64, idx := 0, imm := v }
    | .ldConst128 v =>
      let ci := consts.size
      consts := consts.push { type_ := #[⟨TokenTag.u128, 0, 0⟩], data := u128ToLE v }
      code := code.push { op := Opcode.ldConst, idx := ci, imm := 0 }
    | .ldU128 v =>
      let wi := wide.size
      wide := wide.push (pad32 (u128ToLE v))
      code := code.push { op := Opcode.ldU128, idx := 0, imm := wi.toUInt64 }
    | .brTrue t =>
      let target ← branchTargetOf offsets n t
      code := code.push { op := Opcode.brTrue, idx := target, imm := 0 }
    | .brFalse t =>
      let target ← branchTargetOf offsets n t
      code := code.push { op := Opcode.brFalse, idx := target, imm := 0 }
    | .branch t =>
      let target ← branchTargetOf offsets n t
      code := code.push { op := Opcode.branch, idx := target, imm := 0 }
    | .abort c =>
      code := code.push { op := Opcode.ldU64, idx := 0, imm := c }
      code := code.push { op := Opcode.abort, idx := 0, imm := 0 }
    | ins => throw s!"MoveEmit: instruction {repr ins} is not serializable to the minimal module"
  pure (code, consts, wide)

/-! ## The module -/

private def validMoveIdentifier (s : String) : Bool :=
  let b := s.toUTF8
  isValidIdentifier b 0 b.size

/-- Emit a minimal Sui Move v7 `CompiledModule` with module name `modName`, one public function `fnName`, a
struct `State` of `u64` fields (as many as required by the body's field handles), and `prog` as its body. -/
def emitModuleNamed (modName fnName : String) (prog : List Ins) : Except String CompiledModule := do
  if !validMoveIdentifier modName then throw s!"MoveEmit: invalid module name `{modName}`"
  if !validMoveIdentifier fnName then throw s!"MoveEmit: invalid function name `{fnName}`"
  let maxField := maxFieldOf prog
  let fieldCount := maxField + 1
  if fieldCount > 255 then throw "MoveEmit: too many struct fields"
  let maxLocal := maxLocalOf prog
  if maxLocal >= 255 then throw "MoveEmit: too many locals"
  let (offsets, codeLen) ← computeOffsets prog
  let (code, consts, wide) ← buildBody prog offsets codeLen
  let u64Tok : SignatureToken := #[⟨TokenTag.u64, 0, 0⟩]
  let stateRefTok : SignatureToken := #[⟨TokenTag.mutableReference, 0, 0⟩, ⟨TokenTag.datatype, 0, 0⟩]
  let paramSig : Array SignatureToken :=
    if usesFieldBorrow prog then #[stateRefTok, u64Tok] else #[u64Tok, u64Tok]
  let retSig : Array SignatureToken := #[]
  let neededLocals := if maxLocal + 1 > 2 then maxLocal + 1 - 2 else 0
  let localTypes : Array SignatureToken := (List.replicate neededLocals u64Tok).toArray
  let signatures : Array (Array SignatureToken) := #[paramSig, retSig, localTypes]
  let idStrs : List String :=
    [modName, fnName, "State"] ++ ((List.range fieldCount).map fun i => s!"f{i}")
  let identifiers : Array ByteArray := (idStrs.map String.toUTF8).toArray
  let fields : Array FieldDefinition :=
    ((List.range fieldCount).map fun i => ({ name := 3 + i, signature := u64Tok } : FieldDefinition)).toArray
  let fieldHandles : Array FieldHandle :=
    ((List.range fieldCount).map fun i => ({ owner := 0, field := i } : FieldHandle)).toArray
  let addressIdentifiers : Array ByteArray := #[zeroAddress32]
  let moduleHandles : Array ModuleHandle := #[{ address := 0, name := 0 }]
  let datatypeHandles : Array DatatypeHandle :=
    #[{ module := 0, name := 2, abilities := 0x7, typeParameters := #[] }]
  let structDefs : Array StructDefinition :=
    #[{ structHandle := 0, native := false, fields := fields }]
  let functionHandles : Array FunctionHandle :=
    #[{ module := 0, name := 1, parameters := 0, return_ := 1, typeParameters := #[] }]
  let codeUnit : CodeUnit := { locals := 2, code := code, jumpTables := #[] }
  let functionDefs : Array FunctionDefinition :=
    #[{ function := 0, visibility := Visibility.publicVis, isEntry := false,
        acquires := #[], code := some codeUnit }]
  let m : CompiledModule :=
    { (CompiledModule.empty VERSION_7 true 0) with
        moduleHandles := moduleHandles
        datatypeHandles := datatypeHandles
        functionHandles := functionHandles
        fieldHandles := fieldHandles
        signatures := signatures
        identifiers := identifiers
        addressIdentifiers := addressIdentifiers
        constantPool := consts
        structDefs := structDefs
        functionDefs := functionDefs
        wide := wide }
  pure m

/-- Emit the minimal module under the default names `emitted::main`. -/
def emitModule (prog : List Ins) : Except String CompiledModule :=
  emitModuleNamed "emitted" "main" prog

/-- Serialize `prog` to Sui Move v7 bytecode using `Move.Format.serialize`. -/
def emitBytesNamed (modName fnName : String) (prog : List Ins) : Except String ByteArray := do
  let m ← emitModuleNamed modName fnName prog
  match serialize m VERSION_7 with
  | .ok bs => pure bs
  | .err => throw "MoveEmit: Move.Format.serialize rejected the module"

/-- Serialize `prog` to Sui Move v7 bytecode under the default names `emitted::main`. -/
def emitBytes (prog : List Ins) : Except String ByteArray :=
  emitBytesNamed "emitted" "main" prog

/-! ## Decoding back (same mapping as `Spec.Decode`, plus the v7 abort/constant/wide cases) -/

/-- Decode one raw bytecode instruction. `lastU64` is the value of the immediately preceding `LdU64`/u64 `LdConst`,
the abort code of a v7 `Abort` (zero-operand opcode). Returns the instruction and the new `lastU64`. -/
private def toInsRaw (m : CompiledModule) (b : Bytecode) (lastU64 : UInt64) :
    Except String (Ins × UInt64) :=
  if b.op == Opcode.copyLoc then .ok (.copyLoc b.idx, 0)
  else if b.op == Opcode.moveLoc then .ok (.moveLoc b.idx, 0)
  else if b.op == Opcode.stLoc then .ok (.stLoc b.idx, 0)
  else if b.op == Opcode.immBorrowLoc then .ok (.immBorrowLoc b.idx, 0)
  else if b.op == Opcode.mutBorrowLoc then .ok (.mutBorrowLoc b.idx, 0)
  else if b.op == Opcode.ldU64 then .ok (.ldU64 b.imm, b.imm)
  else if b.op == Opcode.pop then .ok (.pop, 0)
  else if b.op == Opcode.ret then .ok (.ret, 0)
  else if b.op == Opcode.add then .ok (.add, 0)
  else if b.op == Opcode.sub then .ok (.sub, 0)
  else if b.op == Opcode.mul then .ok (.mul, 0)
  else if b.op == Opcode.div then .ok (.div, 0)
  else if b.op == Opcode.lt then .ok (.lt, 0)
  else if b.op == Opcode.le then .ok (.le, 0)
  else if b.op == Opcode.gt then .ok (.gt, 0)
  else if b.op == Opcode.ge then .ok (.ge, 0)
  else if b.op == Opcode.eq then .ok (.eq, 0)
  else if b.op == Opcode.not then .ok (.not, 0)
  else if b.op == Opcode.ldTrue then .ok (.ldTrue, 0)
  else if b.op == Opcode.ldFalse then .ok (.ldFalse, 0)
  else if b.op == Opcode.castU128 then .ok (.castU128, 0)
  else if b.op == Opcode.castU64 then .ok (.castU64, 0)
  else if b.op == Opcode.freezeRef then .ok (.freezeRef, 0)
  else if b.op == Opcode.brTrue then .ok (.brTrue b.idx, 0)
  else if b.op == Opcode.brFalse then .ok (.brFalse b.idx, 0)
  else if b.op == Opcode.branch then .ok (.branch b.idx, 0)
  else if b.op == Opcode.abort then .ok (.abort lastU64, 0)
  else if b.op == Opcode.readRef then .ok (.readRef, 0)
  else if b.op == Opcode.writeRef then .ok (.writeRef, 0)
  else if b.op == Opcode.immBorrowField || b.op == Opcode.mutBorrowField then do
    let fh ← match m.fieldHandles[b.idx]? with
      | some fh => pure fh
      | none => throw s!"MoveEmit: bad field handle index {b.idx}"
    let k ← u64FieldIndex m fh
    pure (if b.op == Opcode.immBorrowField then .immBorrowField k else .mutBorrowField k, 0)
  else if b.op == Opcode.ldConst then do
    let c ← match m.constantPool[b.idx]? with
      | some c => pure c
      | none => throw s!"MoveEmit: bad constant index {b.idx}"
    if c.type_.size > 0 && c.type_[0]!.tag == TokenTag.u128 then
      pure (.ldConst128 (u128FromLE c.data), 0)
    else if c.type_.size > 0 && c.type_[0]!.tag == TokenTag.u64 then
      let v := u64FromLE c.data
      pure (.ldU64 v, v)
    else throw "MoveEmit: unsupported constant type"
  else if b.op == Opcode.ldU128 then do
    let w ← match m.wide[b.imm.toNat]? with
      | some w => pure w
      | none => throw s!"MoveEmit: bad wide index {b.imm}"
    pure (.ldU128 (u128FromLE w), 0)
  else
    throw s!"MoveEmit: instruction {b.op} is outside the supported subset"

/-- Decode the body of `fn` in `m` to `Spec.Ins`, mirroring `Spec.Decode` and additionally collapsing the
`LdU64 code; Abort` pair back to `.abort code` and mapping branch targets back to `Ins` indices. -/
def moveEmitResolveProgram (m : CompiledModule) (fn : String) : Except String (List Ins) := do
  let some (_, some code) := (functionsOf m).find? (·.1 == fn)
    | throw s!"MoveEmit: no function `{fn}` with a body in the module"
  let mut raw : Array Ins := #[]
  let mut lastU64 : UInt64 := 0
  for b in code do
    let (ins, next) ← toInsRaw m b lastU64
    raw := raw.push ins
    lastU64 := next
  let mut out : Array Ins := #[]
  let mut pcMap : Array Nat := #[]
  for r in [0:raw.size] do
    let ins := raw[r]!
    match ins with
    | .abort c =>
      let merged := out.size > 0 &&
        (match out[out.size - 1]! with
         | .ldU64 v => v == c
         | _ => false)
      if merged then
        out := out.set! (out.size - 1) (.abort c)
        pcMap := pcMap.push (out.size - 1)
      else
        pcMap := pcMap.push out.size
        out := out.push ins
    | _ =>
      pcMap := pcMap.push out.size
      out := out.push ins
  let targetOf (t : Nat) : Except String Nat :=
    match pcMap[t]? with
    | some k => .ok k
    | none => .error s!"MoveEmit: decoded branch target {t} out of range"
  let mut final : Array Ins := #[]
  for ins in out do
    match ins with
    | .brTrue t => final := final.push (.brTrue (← targetOf t))
    | .brFalse t => final := final.push (.brFalse (← targetOf t))
    | .branch t => final := final.push (.branch (← targetOf t))
    | _ => final := final.push ins
  pure final.toList

/-! ## Executable round-trip checks -/

/-- Emit `prog`, deserialize with `Spec.decodeBytes`, decode with `moveEmitResolveProgram`, compare to `prog`. -/
def moveEmitRoundtrip (prog : List Ins) : Except String Unit := do
  let bs ← emitBytes prog
  let m ← decodeBytes bs
  let prog' ← moveEmitResolveProgram m "main"
  if prog' == prog then pure ()
  else throw s!"MoveEmit: roundtrip mismatch: decoded {repr prog'}, expected {repr prog}"

/-- Emit `prog`, deserialize with `Spec.decodeBytes`, decode with the existing `Spec.resolveProgram` (exact
`Spec.Decode` subset), compare to `prog`. -/
def moveEmitSpecRoundtrip (prog : List Ins) : Except String Unit := do
  let bs ← emitBytes prog
  let m ← decodeBytes bs
  let prog' ← resolveProgram m "main"
  if prog' == prog then pure ()
  else throw s!"MoveEmit: Spec.Decode roundtrip mismatch: decoded {repr prog'}, expected {repr prog}"

private def emitBranchExample : List Ins :=
  [.copyLoc 0, .immBorrowField 0, .readRef, .moveLoc 1, .lt, .brFalse 8,
   .ldU64 1, .ret, .ldU64 2, .ret]

private def emitLocalsExample : List Ins :=
  [.ldU64 7, .stLoc 5, .moveLoc 5, .ret]

private def emitAbortSeqExample : List Ins :=
  [.ldU64 9, .abort 9, .ret]

/-- Executable checks: `addProgram`, `subProgram`, `guardProgram`, `notionalProgram`, `fundingDeltaProgram`
and branch/local/abort probes through `emitBytes` → `Spec.decodeBytes` → decode; the `Spec.Decode` subset is
also checked with the existing `Spec.resolveProgram`. -/
def moveEmitSelfTest : Except String Unit := do
  moveEmitRoundtrip addProgram
  moveEmitRoundtrip subProgram
  moveEmitRoundtrip guardProgram
  moveEmitRoundtrip notionalProgram
  moveEmitRoundtrip fundingDeltaProgram
  moveEmitRoundtrip emitBranchExample
  moveEmitRoundtrip emitLocalsExample
  moveEmitRoundtrip emitAbortSeqExample
  moveEmitSpecRoundtrip addProgram
  moveEmitSpecRoundtrip subProgram
  moveEmitSpecRoundtrip emitBranchExample
  moveEmitSpecRoundtrip emitLocalsExample
  pure ()

#eval show IO Unit from do
  match moveEmitSelfTest with
  | .ok _ => IO.println "MoveEmit self-test: OK (12 roundtrip checks)"
  | .error e => IO.println s!"MoveEmit self-test: FAILED: {e}"

end Spec
