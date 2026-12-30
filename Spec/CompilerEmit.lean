import Spec.Compiler
import Spec.MoveEmit

/-!
# End-to-end check: Lean expression -> `Spec.Ins` -> serialized Move `.mv`

`Spec.Compiler.compile` turns the small Lean expression language into `Spec.Ins`;
`Spec.MoveEmit.emitBytes` serializes such a body into real Sui Move v7 bytes and
`moveEmitSpecRoundtrip` decodes it back through `Spec.Decode` (`resolveProgram`).
This file runs that whole pipeline on compiled expressions as an executable check.

The formal soundness theorem is `Spec.compile_sound` (against `Spec.exec`); the
serialization layer is checked here for roundtrip fidelity and relies on
`Move.Format.serialize`/`deserialize` (trusted leansui codec) plus the Sui
disassembler acceptance exercised by `Spec.MoveEmit`.
-/

namespace Spec
open Kit

/-- Expressions used to exercise the Lean -> Ins -> `.mv` -> decoder pipeline. -/
def compilerEmitExamples : List Expr :=
  [ Expr.const 0,
    Expr.add (Expr.const 2) (Expr.const 3),
    Expr.sub (Expr.add (Expr.const 5) (Expr.const 3)) (Expr.const 2),
    Expr.mul (Expr.const 4) (Expr.const 7),
    Expr.mul (Expr.const 4294967296) (Expr.const 4294967296) ]

/-- Round-trip every compiled expression through `emitBytes` -> `Spec.decodeBytes` ->
`Spec.resolveProgram`; also check the compiled `add` literal. -/
def compilerEmitSelfTest : Except String Unit := do
  if compile (Expr.add (Expr.const 2) (Expr.const 3)) != [.ldU64 2, .ldU64 3, .add] then
    throw "CompilerEmit: compiled add literal mismatch"
  for e in compilerEmitExamples do
    moveEmitSpecRoundtrip (compile e)
  pure ()

#eval show IO Unit from do
  match compilerEmitSelfTest with
  | .ok _ => IO.println s!"CompilerEmit self-test: OK ({compilerEmitExamples.length + 1} checks)"
  | .error e => IO.println s!"CompilerEmit self-test: FAILED: {e}"

end Spec
