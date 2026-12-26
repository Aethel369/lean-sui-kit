import Kit.Coins

/-!
# Calling a Move function on a struct

The block's part of a `MoveCall` on an object that is a struct of `u64` fields: what the call does to the object
table. `Spec/MoveVM` proves that the compiled bytecode of a function has that effect.
-/

namespace Kit

/-- Update in place a field of a struct of `u64` fields, refusing overflow like Move's `+` on `u64`. -/
def moveCallFieldAdd (func ty : String) (field : Nat) (obj : ObjectId) (amt : UInt64) : PTBM Unit := do
  let o ← PTBM.getObj obj
  PTBM.require o.mutable .objectNotMutable
  match o.data with
  | .coin .. => PTBM.fail .typeMismatch
  | .struct ty' fs =>
    PTBM.require (ty' == ty) .typeMismatch
    PTBM.require (decide (field < fs.length)) .typeMismatch
    let m ← checkedAdd64 (fs.getD field 0) amt
    let s ← PTBM.get
    PTBM.set { s with
      objs := put obj { o with data := .struct ty (fs.set field m) } s.objs
      cmds := s.cmds ++ [.moveCall ty func o.arg [amt]] }

theorem moveCallFieldAdd_ok {func : String} {ty : String} {field : Nat} {obj : ObjectId} {amt : UInt64}
    {s s' : PTBState} {u : Unit} (wf : s.WF)
    (h : moveCallFieldAdd func ty field obj amt s = .ok u s') :
    ∃ (o o' : Obj) (fs : List UInt64) (m : UInt64),
      s.lookup obj = some o ∧ o.mutable = true ∧ o.data = .struct ty fs ∧ o'.arg = o.arg ∧
      s'.lookup obj = some o' ∧ o'.data = .struct ty (fs.set field m) ∧
      field < fs.length ∧ m.toNat = (fs.getD field 0).toNat + amt.toNat ∧
      (∀ j, j ≠ obj → s'.lookup j = s.lookup j) ∧ s'.nextId = s.nextId ∧ s'.WF ∧
      (∀ t, supply t s' = supply t s) ∧
      s'.cmds = s.cmds ++ [.moveCall ty func o.arg [amt]] := by
  obtain ⟨o, s, h1, h2⟩ := PTBM.bind_ok h
  obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨_, s, h3, h4⟩ := PTBM.bind_ok h2
  obtain ⟨hmut, rfl⟩ := PTBM.require_ok h3
  cases hd : o.data with
  | coin ty0 b => rw [hd] at h4; cases h4
  | struct ty' fs =>
    rw [hd] at h4
    obtain ⟨_, s, h5, h6⟩ := PTBM.bind_ok h4; obtain ⟨hty, rfl⟩ := PTBM.require_ok h5
    obtain ⟨_, s, h7, h8⟩ := PTBM.bind_ok h6; obtain ⟨hfield, rfl⟩ := PTBM.require_ok h7
    replace hty := of_decide_eq_true hty
    replace hfield := of_decide_eq_true hfield
    rw [hty] at hd
    obtain ⟨m, s, h9, h10⟩ := PTBM.bind_ok h8
    obtain ⟨hmul, rfl⟩ := checkedAdd64_ok h9
    obtain ⟨_, s, h11, h12⟩ := PTBM.bind_ok h10
    cases h11
    cases h12
    have ho' : find obj (put obj { o with data := .struct ty (fs.set field m) } s.objs) = some { o with data := .struct ty (fs.set field m) } :=
      find_put_same ho
    have hneq : ∀ j, j ≠ obj → find j (put obj { o with data := .struct ty (fs.set field m) } s.objs) = find j s.objs :=
      fun j hj => find_put_other hj
    refine ⟨o, { o with data := .struct ty (fs.set field m) }, fs, m, ho, hmut, hd, rfl,
      ho', by simp, hfield, ?_, fun j hj => hneq j hj, rfl, ⟨?_, ?_⟩, fun t => ?_, rfl⟩
    · exact hmul
    · intro p hp
      have : p.1 ∈ (put obj _ s.objs).map (·.1) := List.mem_map_of_mem hp
      rw [map_fst_put] at this
      obtain ⟨q, hq, he⟩ := List.mem_map.mp this
      have := wf.fresh q hq
      simp only at he ⊢; omega
    · rw [map_fst_put]; exact wf.nodup
    · have := worths_put (ty := t) (o := { o with data := .struct ty (fs.set field m) }) (x := o) ho
      have h1 : worth t o.data = 0 := by rw [hd]; rfl
      have h2 : worth t { o with data := .struct ty (fs.set field m) }.data = 0 := rfl
      simp only [supply]
      omega

end Kit
