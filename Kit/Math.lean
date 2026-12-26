import Kit.Step

/-!
# Overflow-checked arithmetic

Each `_eq` theorem is the whole behaviour of an operation: it succeeds exactly when the true result fits in 64 bits,
gives that result and changes nothing. The `_ok` corollaries give the result as an equation on natural numbers.
-/

namespace Kit

def checkedAdd64 (a b : UInt64) : PTBM UInt64 := do
  let r := a + b
  PTBM.require (r ≥ a) .arithmeticOverflow
  return r

def checkedSub64 (a b : UInt64) : PTBM UInt64 := do
  PTBM.require (a ≥ b) .arithmeticOverflow
  return a - b

def checkedMul64 (a b : UInt64) : PTBM UInt64 := do
  if a == 0 then
    return 0
  else
    let p := a * b
    PTBM.require (p / a == b) .arithmeticOverflow
    return p

/-- `⌊a·b/d⌋` through an unbounded product, as Move's `((a as u128) * (b as u128) / (d as u128)) as u64`. -/
def mulDiv64 (a b d : UInt64) : PTBM UInt64 := do
  PTBM.require (d != 0) .divisionByZero
  let q := a.toNat * b.toNat / d.toNat
  PTBM.require (decide (q < 2 ^ 64)) .arithmeticOverflow
  return UInt64.ofNat q

theorem add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem mul_toNat {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-- The wrapped sum is at least `a` exactly when nothing wrapped. -/
theorem le_add_iff (a b : UInt64) : a ≤ a + b ↔ a.toNat + b.toNat < 2 ^ 64 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
  omega

theorem checkedAdd64_eq (a b : UInt64) (s : PTBState) :
    checkedAdd64 a b s = if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) s else .err .arithmeticOverflow := by
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · simp [checkedAdd64, h, (le_add_iff a b).mpr h]
  · have : ¬ a ≤ a + b := fun h' => h ((le_add_iff a b).mp h')
    simp [checkedAdd64, h, this]

theorem checkedSub64_eq (a b : UInt64) (s : PTBState) :
    checkedSub64 a b s = if b.toNat ≤ a.toNat then .ok (a - b) s else .err .arithmeticOverflow := by
  by_cases h : b.toNat ≤ a.toNat
  · simp [checkedSub64, h, UInt64.le_iff_toNat_le.mpr h]
  · have : ¬ b ≤ a := fun h' => h (UInt64.le_iff_toNat_le.mp h')
    simp [checkedSub64, h, this]

theorem checkedMul64_eq (a b : UInt64) (s : PTBState) :
    checkedMul64 a b s = if a.toNat * b.toNat < 2 ^ 64 then .ok (a * b) s else .err .arithmeticOverflow := by
  unfold checkedMul64
  by_cases ha : a = 0
  · subst ha; simp
  · have ha' : 0 < a.toNat := by
      have : a.toNat ≠ 0 := fun h => ha (UInt64.toNat_inj.mp (by simpa using h))
      omega
    have hab : (a == 0) = false := by simpa using ha
    simp only [hab, Bool.false_eq_true, ite_false]
    have key : (a * b / a == b) = true ↔ a.toNat * b.toNat < 2 ^ 64 := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_mul]
      constructor
      · intro h; apply Classical.byContradiction; intro hn
        have hlt : (a.toNat * b.toNat) % 2 ^ 64 < a.toNat * b.toNat :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by omega)
        have : (a.toNat * b.toNat) % 2 ^ 64 / a.toNat < b.toNat :=
          (Nat.div_lt_iff_lt_mul ha').mpr (by rw [Nat.mul_comm b.toNat]; exact hlt)
        omega
      · intro h; rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ ha']
    by_cases h : a.toNat * b.toNat < 2 ^ 64
    · simp [h, key.mpr h]
    · have : ¬ ((a * b / a == b) = true) := fun h' => h (key.mp h')
      simp [h, this]

theorem checkedAdd64_ok {a b r : UInt64} {s s' : PTBState} (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ s' = s := by
  rw [checkedAdd64_eq] at h; split at h <;> cases h; exact ⟨add_toNat (by assumption), rfl⟩

theorem checkedSub64_ok {a b r : UInt64} {s s' : PTBState} (h : checkedSub64 a b s = .ok r s') :
    r.toNat = a.toNat - b.toNat ∧ b.toNat ≤ a.toNat ∧ s' = s := by
  rw [checkedSub64_eq] at h; split at h <;> cases h; exact ⟨sub_toNat (by assumption), by assumption, rfl⟩

theorem checkedMul64_ok {a b r : UInt64} {s s' : PTBState} (h : checkedMul64 a b s = .ok r s') :
    r.toNat = a.toNat * b.toNat ∧ s' = s := by
  rw [checkedMul64_eq] at h; split at h <;> cases h; exact ⟨mul_toNat (by assumption), rfl⟩

theorem mulDiv64_ok {a b d q : UInt64} {s s' : PTBState} (h : mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ s' = s := by
  obtain ⟨_, _, h1, h2⟩ := PTBM.bind_ok h; obtain ⟨hd, rfl⟩ := PTBM.require_ok h1
  obtain ⟨_, _, h3, h4⟩ := PTBM.bind_ok h2; obtain ⟨hq, rfl⟩ := PTBM.require_ok h3
  obtain ⟨rfl, rfl⟩ := PTBM.pure_ok h4
  refine ⟨?_, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using hq)], rfl⟩
  have : d.toNat ≠ 0 := fun e => by
    have : d = 0 := UInt64.toNat_inj.mp (by simpa using e)
    simp [this] at hd
  omega

end Kit
