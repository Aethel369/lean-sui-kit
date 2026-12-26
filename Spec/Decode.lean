import Spec.MoveVM
import Move.Format

/-!
# From a compiled `.mv` to the program a proof is about

`resolveProgram` reads a compiled module with leansui's own decoder (`Move.Format.deserialize`) and gives the body of
a function as `Spec.Ins`, resolving each `ImmBorrowField`/`MutBorrowField` field handle to its index among the struct's
`u64` fields — the index `Spec.exec` uses. `lsk test` runs `checkAdd` on the module the Sui compiler just built, so
the literal in `Spec.addProgram` is the bytecode that gets published, not a hand transcription of it.
-/

namespace Spec

open Move.Format

def isU64Sig (s : SignatureToken) : Bool :=
  s.size == 1 && s[0]!.tag == TokenTag.u64 && s[0]!.arity == 0

/-- The index of the field that field handle `fh` names among the `u64` fields of its struct: `fh.field` is the
field's ordinal in the struct declaration, and the count of `u64` fields before it is the index `Spec.exec` uses. -/
def u64FieldIndex (m : CompiledModule) (fh : FieldHandle) : Except String Nat := do
  let sdef := m.structDefs.find? (·.structHandle == fh.owner)
  let sdef ← match sdef with | some s => pure s | none => throw "field handle: no struct definition"
  if fh.field >= sdef.fields.size then throw "field handle: field ordinal out of range"
  if !(isU64Sig sdef.fields[fh.field]!.signature) then throw "the field is not a u64"
  if fh.field >= m.identifiers.size then throw "field handle: bad name index"
  pure (sdef.fields.toList.take fh.field |>.countP (fun f => isU64Sig f.signature))

def toIns (m : CompiledModule) (ins : Bytecode) : Except String Ins :=
  if ins.op == Opcode.copyLoc then .ok (.copyLoc ins.idx)
  else if ins.op == Opcode.moveLoc then .ok (.moveLoc ins.idx)
  else if ins.op == Opcode.stLoc then .ok (.stLoc ins.idx)
  else if ins.op == Opcode.ldU64 then .ok (.ldU64 ins.imm)
  else if ins.op == Opcode.pop then .ok .pop
  else if ins.op == Opcode.ret then .ok .ret
  else if ins.op == Opcode.add then .ok .add
  else if ins.op == Opcode.readRef then .ok .readRef
  else if ins.op == Opcode.writeRef then .ok .writeRef
  else if ins.op == Opcode.immBorrowField || ins.op == Opcode.mutBorrowField then do
    let fh ← match m.fieldHandles[ins.idx]? with
      | some fh => pure fh
      | none => throw "bad field handle index"
    let k ← u64FieldIndex m fh
    pure (if ins.op == Opcode.immBorrowField then .immBorrowField k else .mutBorrowField k)
  else
    throw s!"instruction {ins.op} is outside the subset this kit models"

def functionsOf (m : CompiledModule) : List (String × Option (List Bytecode)) :=
  m.functionDefs.toList.map fun fd =>
    let name := match m.functionHandles[fd.function]? with
      | some fh => (if fh.name < m.identifiers.size then m.identifierStr fh.name else "?")
      | none => "?"
    (name, fd.code.map (fun cu => cu.code.toList))

/-- The body of `fn` in the module `m`, as `Spec` instructions. -/
def resolveProgram (m : CompiledModule) (fn : String) : Except String (List Ins) := do
  let some (_, some code) := functionsOf m |>.find? (·.1 == fn)
    | throw s!"no function `{fn}` with a body in the module"
  let mut prog : List Ins := []
  for i in code do
    prog := prog ++ [← toIns m i]
  pure prog

def moduleName (m : CompiledModule) : String := m.selfName

/-- The module the Sui compiler built from `Move/sources/counter.move` is `hello::counter::Counter` and its `add`
function is `Spec.addProgram`. -/
def checkAdd (m : CompiledModule) : Except String Unit := do
  if moduleName m != "counter" then throw s!"module is `{moduleName m}`, not `counter`"
  let prog ← resolveProgram m "add"
  if prog == addProgram then pure ()
  else throw s!"counter::add is not addProgram: {repr prog}"

def decodeBytes (bs : ByteArray) : Except String CompiledModule :=
  match deserialize bs BinaryConfig.default with
  | .ok m => .ok m
  | .err e => .error s!"leansui decoder: status {e.major}"

end Spec
