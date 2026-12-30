import Spec.Compiler
import Spec.MoveEmit
import Spec.MoveCodec
import Spec.MoveTypeCheck

/-!
# End-to-end check: Lean expression -> `Spec.Ins` -> serialized Move `.mv`

`Spec.Compiler` compiles `Expr` (including `div`), `BExpr` (comparisons/booleans) and `CExpr`
(conditionals with absolute branch targets) to `Spec.Ins`; `Spec.MoveEmit` serializes such bodies
to real Sui Move v7 bytes and decodes them back; `Spec.MoveCodec` provides the verified byte-level
body codec; `Spec.MoveTypeCheck` provides the verified stack/type checker for the branch-free
fragment. This file runs all of those on compiled examples.

The formal soundness theorem is `Spec.compile_sound` (and `compileB_sound`, `compileC_sound`)
against `Spec.exec`; serialization uses trusted `Move.Format.serialize`/`deserialize` plus the
verified `MoveCodec` body roundtrip and executable `.mv` checks.
-/

namespace Spec
open Kit

/-- Expressions used to exercise the Lean -> Ins -> `.mv` -> decoder pipeline. -/
def compilerEmitExamples : List Expr :=
  [ Expr.const 0,
    Expr.add (Expr.const 2) (Expr.const 3),
    Expr.sub (Expr.add (Expr.const 5) (Expr.const 3)) (Expr.const 2),
    Expr.mul (Expr.const 4) (Expr.const 7),
    Expr.div (Expr.const 7) (Expr.const 2),
    Expr.mul (Expr.const 4294967296) (Expr.const 4294967296) ]

/-- Boolean expressions for the checker/roundtrip pipeline. -/
def compilerEmitBoolExamples : List BExpr :=
  [ BExpr.tt,
    BExpr.ff,
    BExpr.lt (Expr.const 1) (Expr.const 2),
    BExpr.eq (Expr.add (Expr.const 1) (Expr.const 1)) (Expr.const 2),
    BExpr.not (BExpr.lt (Expr.const 3) (Expr.const 2)) ]

/-- Conditional expressions for branch emission and `.mv` roundtrip. -/
def compilerEmitCondExamples : List CExpr :=
  [ CExpr.expr (Expr.const 7),
    CExpr.ite (BExpr.lt (Expr.const 1) (Expr.const 2))
      (CExpr.expr (Expr.const 7)) (CExpr.expr (Expr.const 9)),
    CExpr.ite (BExpr.not (BExpr.eq (Expr.const 1) (Expr.const 2)))
      (CExpr.ite (BExpr.tt) (CExpr.expr (Expr.const 5)) (CExpr.expr (Expr.const 6)))
      (CExpr.expr (Expr.const 9)) ]

/-- Round-trip every compiled expression through `emitBytes` -> `Spec.decodeBytes` ->
`moveEmitResolveProgram`; also check the compiled literal, verified MoveCodec roundtrips and typechecks. -/
def compilerEmitSelfTest : Except String Unit := do
  if compile (Expr.add (Expr.const 2) (Expr.const 3)) != [.ldU64 2, .ldU64 3, .add] then
    throw "CompilerEmit: compiled add literal mismatch"
  for e in compilerEmitExamples do
    let p := compile e
    moveEmitRoundtrip p
    if MoveCodec.decodeBody (MoveCodec.encodeBody p) != some p then
      throw "CompilerEmit: MoveCodec body roundtrip mismatch"
    if typeCheck (p ++ [.ret]) != some [.u64] then
      throw "CompilerEmit: MoveTypeCheck u64 mismatch"
  for b in compilerEmitBoolExamples do
    let p := compileB b
    moveEmitRoundtrip p
    if MoveCodec.decodeBody (MoveCodec.encodeBody p) != some p then
      throw "CompilerEmit: MoveCodec bool body roundtrip mismatch"
    if typeCheck (p ++ [.ret]) != some [.bool] then
      throw "CompilerEmit: MoveTypeCheck bool mismatch"
  for c in compilerEmitCondExamples do
    let p := compileC 0 c ++ [.ret]
    moveEmitRoundtrip p
    if MoveCodec.decodeBody (MoveCodec.encodeBody p) != some p then
      throw "CompilerEmit: MoveCodec conditional body roundtrip mismatch"
  pure ()

#eval show IO Unit from do
  match compilerEmitSelfTest with
  | .ok _ =>
      IO.println s!"CompilerEmit self-test: OK ({compilerEmitExamples.length + compilerEmitBoolExamples.length + compilerEmitCondExamples.length + 1} checks)"
  | .error e => IO.println s!"CompilerEmit self-test: FAILED: {e}"

end Spec
