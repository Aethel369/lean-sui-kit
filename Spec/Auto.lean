import Lean
import Spec.MoveVM
import Kit.Checks
import Kit.Math
import Kit.Coins

/-!
# `refine_auto`

`refine_auto` closes a goal by applying a theorem that says what one step of a block, or one bytecode program,
means: the theorems of `Kit` about a single check, coin command or arithmetic operation, and the refinement
theorems of `Spec`. Extra theorems may be named: `refine_auto my_refines`.
-/

namespace Spec

open Lean Meta Elab Tactic

/-- Theorems `refine_auto` tries when none are named: the refinements proved here, then `Kit`'s step theorems. -/
def refineAutoTheorems : List Name :=
  [``Spec.add_refines,
   ``Kit.requireObjectVersion_ok, ``Kit.requireMutable_ok, ``Kit.requireOwner_ok, ``Kit.requireReceiving_ok,
   ``Kit.checkedAdd64_ok, ``Kit.checkedSub64_ok, ``Kit.checkedMul64_ok, ``Kit.mulDiv64_ok,
   ``Kit.splitCoin_balance_conserved]

/-- Apply the first of `names` that closes the goal or leaves goals a caller can finish. -/
def refineAutoTry (names : List Name) : TacticM Bool := do
  for n in names do
    let saved ← saveState
    try
      let goal ← getMainGoal
      let gs ← goal.apply (← mkConstWithFreshMVarLevels n)
      replaceMainGoal gs
      return true
    catch _ => restoreState saved
  return false

syntax (name := refineAuto) "refine_auto" (ppSpace ident)* : tactic

@[tactic refineAuto] def elabRefineAuto : Tactic := fun stx => withMainContext do
  let extra ← match stx with
    | `(tactic| refine_auto $ns:ident*) => ns.toList.mapM (fun i => realizeGlobalConstNoOverload i.raw)
    | _ => pure []
  let ok ← refineAutoTry (extra ++ refineAutoTheorems)
  unless ok do
    throwError "refine_auto: no theorem applies. Name one to try: `refine_auto my_refinement`."

end Spec
