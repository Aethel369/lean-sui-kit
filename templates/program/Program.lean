import Kit
import Spec

/-!
# A counter, proven

`Move/sources/counter.move` is the Move package; this file is the block that calls it and the proof about the call.

* `addPTB` is the block: `counter::add(&mut counter, amt)`, as the PTB does it, on typed objects.
* `add_refines` is the refinement: the compiled `counter::add` — which `lsk test` checks, with leansui's decoder,
  to be the literal `Spec.addProgram` — returns normally on an object, an argument and a block exactly when the
  block's call succeeds, and then `Spec.counterSpec`'s postcondition holds: `value` grew by `amt` with no wrap
  around, and nothing else changed.
* `add_ok` is that postcondition unpacked for the block's own bookkeeping.
-/

namespace Program

open Kit Spec

/-- The block: `counter::add(&mut counter, amt)`. -/
def addPTB (counter : ObjectId) (amt : UInt64) : PTBM Unit :=
  Kit.moveCallFieldAdd "add" Spec.counterTy 0 counter amt

/-- The specification of `counter::add` on object `counter` with argument `amt`. -/
def addSpec (counter : ObjectId) (amt : UInt64) : Spec.ModuleSpec :=
  Spec.counterSpec counter amt

theorem add_refines (counter : ObjectId) (amt : UInt64) :
    Spec.RefinesModule Spec.addProgram 9 0 (addSpec counter amt) := by
  refine_auto

/-- A successful block: the counter's `value` is the old value plus `amt`, the block changed nothing else, and
the block's supply of every coin is untouched. -/
theorem add_ok {counter : ObjectId} {amt : UInt64} {s s' : PTBState} {u : Unit}
    (hwf : s.WF) (h : addPTB counter amt s = .ok u s') :
    ∃ (o o' : Obj) (fs : List UInt64) (m : UInt64),
      s.lookup counter = some o ∧ o.mutable = true ∧ o.data = .struct Spec.counterTy fs ∧
      s'.lookup counter = some o' ∧ o'.data = .struct Spec.counterTy (fs.set 0 m) ∧
      0 < fs.length ∧ m.toNat = (fs.getD 0 0).toNat + amt.toNat ∧
      (∀ j, j ≠ counter → s'.lookup j = s.lookup j) ∧ s'.WF ∧
      (∀ t, supply t s' = supply t s) ∧
      s'.cmds = s.cmds ++ [.moveCall Spec.counterTy "add" o.arg [amt]] := by
  obtain ⟨o, o', fs, m, h1, h2, h3, _, h4, h5, h6, h7, h8, _, hwf', h9, h10⟩ :=
    Kit.moveCallFieldAdd_ok hwf h
  exact ⟨o, o', fs, m, h1, h2, h3, h4, h5, h6, h7, h8, hwf', h9, h10⟩

end Program
