/-!
# A 128-bit unsigned integer for the machine

Lean core has no `UInt128`. Sui packages that do `u128` arithmetic (`perps::market` among them) compile to
`CastU128`, `LdConst(u128)`, `Mul` and `Div` on 128-bit values, so the machine needs the type: `U128` is
`Fin (2 ^ 128)` — the value is the mathematical residue, `+`/`*` are the VM's modulo operations and `/` is floor
division (the machine checks the divisor is non-zero before it divides, as the VM aborts).
-/

namespace Spec

abbrev U128 := Fin (2 ^ 128)

namespace U128

theorem two_pow_pos : 0 < 2 ^ 128 := Nat.pow_pos (by decide)

/-- `n` modulo `2^128`: what `CastU128` (from a `u64`) and `LdConst(u128)` produce. -/
def ofNat (n : Nat) : U128 := ⟨n % 2 ^ 128, Nat.mod_lt _ two_pow_pos⟩

def add (a b : U128) : U128 := ofNat (a.val + b.val)
def mul (a b : U128) : U128 := ofNat (a.val * b.val)
def div (a b : U128) : U128 := ofNat (a.val / b.val)

def sub (a b : U128) : U128 := ofNat (a.val - b.val)

def ofU64 (a : UInt64) : U128 := ofNat a.toNat
def toU64 (a : U128) : UInt64 := UInt64.ofNat a.val
@[simp] theorem sub_val (a b : U128) : (sub a b).val = (a.val - b.val) % 2 ^ 128 := rfl

@[simp] theorem ofNat_val (n : Nat) : (ofNat n).val = n % 2 ^ 128 := rfl
@[simp] theorem add_val (a b : U128) : (add a b).val = (a.val + b.val) % 2 ^ 128 := rfl
@[simp] theorem mul_val (a b : U128) : (mul a b).val = a.val * b.val % 2 ^ 128 := rfl
@[simp] theorem div_val (a b : U128) : (div a b).val = a.val / b.val % 2 ^ 128 := rfl

theorem val_lt (a : U128) : a.val < 2 ^ 128 := a.isLt

/-- Division never wraps: `a / b < 2^128` for every `a` and every `b` (with Lean's `x / 0 = 0`). -/
theorem div_val_eq (a b : U128) : (div a b).val = a.val / b.val := by
  rw [div_val]
  by_cases hb : b.val = 0
  · rw [hb, Nat.div_zero, Nat.zero_mod]
  · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (val_lt a))

/-- Multiplication of two residues that fit in 128 bits does not wrap. -/
theorem mul_val_eq_of_fits {a b : U128} (h : a.val * b.val < 2 ^ 128) :
    (mul a b).val = a.val * b.val := by
  rw [mul_val]; exact Nat.mod_eq_of_lt h

@[simp] theorem ofU64_val (a : UInt64) : (ofU64 a).val = a.toNat := by
  simp only [ofU64, ofNat_val]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.toNat_lt (by decide))

theorem ofU64_zero : ofU64 0 = 0 := by
  apply Fin.ext
  simp

theorem ofU64_eq_zero_iff (a : UInt64) : ofU64 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [ofU64_val] at hv
    have hzero : (0 : U128).val = 0 := rfl
    rw [hzero] at hv
    apply UInt64.toNat_inj.mp
    simpa using hv
  · intro h; rw [h]; exact ofU64_zero

@[simp] theorem zero_mul (b : U128) : mul 0 b = 0 := by
  apply Fin.ext; simp [mul_val]

@[simp] theorem mul_zero (a : U128) : mul a 0 = 0 := by
  apply Fin.ext; simp [mul_val]

/-- Two `u64`s multiplied as `u128` always fit: `a * b < 2^128`. -/
theorem mul_ofU64_lt (a b : UInt64) : (ofU64 a).val * (ofU64 b).val < 2 ^ 128 := by
  simp only [ofU64_val]
  have ha : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
  have hb : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
  have h1 : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have h2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  rw [← h2]
  exact h1

/-- The overflow test of `u128` `Add` as the machine evaluates it. -/
def addOverflow (a b : U128) : Bool := decide ((add a b).val < a.val)

/-- The underflow test of `u128` `Sub` as the machine evaluates it. -/
def subOverflow (a b : U128) : Bool := decide (a < b)

/-- When `a ≤ b`, wrapping `u128` subtraction gives `0` (this is the early
`acc_now ≤ funding_entry` branch of `funding_owed_of`). -/
theorem sub_eq_zero_of_le {a b : U128} (h : a ≤ b) : sub a b = 0 := by
  apply Fin.ext
  show (a.val - b.val) % 2 ^ 128 = (0 : U128).val
  have hv : a.val ≤ b.val := by simpa [Fin.le_def] using h
  rw [show (0 : U128).val = 0 from rfl, Nat.sub_eq_zero_of_le hv, Nat.zero_mod]

/-- When `a ≤ b` fails, `a - b` in the VM does not underflow. -/
theorem subOverflow_eq_false_of_not_le {a b : U128} (h : ¬ a ≤ b) : subOverflow a b = false := by
  unfold subOverflow
  rw [decide_eq_false_iff_not]
  intro hc
  exact h (by rw [Fin.le_def, Fin.lt_def] at *; exact Nat.le_of_lt hc)

/-- Two `u64`s added as `u128` never overflow. -/
theorem addOverflow_ofU64 (a b : UInt64) : addOverflow (ofU64 a) (ofU64 b) = false := by
  unfold addOverflow
  rw [decide_eq_false_iff_not]
  simp only [add_val, ofU64_val]
  have hsumN : a.toNat + b.toNat < 2 ^ 128 := by
    have hl := UInt64.toNat_lt a
    have hs := UInt64.toNat_lt b
    have h1 : a.toNat + b.toNat < 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add hl hs
    have h2 : (2 : Nat) ^ 64 + 2 ^ 64 = 2 ^ 65 := by
      rw [show (65 : Nat) = 64 + 1 from rfl, Nat.pow_succ, Nat.mul_two]
    have h3 : (2 : Nat) ^ 65 < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  rw [Nat.mod_eq_of_lt hsumN]
  exact Nat.not_lt.mpr (Nat.le_add_right a.toNat b.toNat)

/-- `b * a / a = b` in `u128` for a non-zero `u64` divisor: the exact division of the funding rate. -/
theorem div_mul_ofU64_of_ne {a b : UInt64} (ha : a ≠ 0) :
    div (mul (ofU64 a) (ofU64 b)) (ofU64 a) = ofU64 b := by
  apply Fin.ext
  rw [div_val_eq, mul_val_eq_of_fits (mul_ofU64_lt a b)]
  simp only [ofU64_val]
  have ha0 : a.toNat ≠ 0 := fun h => ha (UInt64.toNat_inj.mp (by simpa using h))
  have hpos : 0 < a.toNat := Nat.pos_of_ne_zero ha0
  exact Nat.mul_div_right b.toNat hpos

theorem ofNat_eq_zero_iff (n : Nat) : ofNat n = 0 ↔ n % 2 ^ 128 = 0 := by
  constructor
  · intro h; have hv := congrArg Fin.val h; simpa using hv
  · intro h; apply Fin.ext; simpa using h

theorem ofNat_ne_zero {n : Nat} (h : n % 2 ^ 128 ≠ 0) : ofNat n ≠ 0 :=
  fun hc => h ((ofNat_eq_zero_iff n).mp hc)

theorem ext {a b : U128} (h : a.val = b.val) : a = b := Fin.ext h

end U128

end Spec
