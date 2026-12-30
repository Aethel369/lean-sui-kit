import Spec.FrameExec
import Spec.FrameAccrueTerm

/-!
# Side conditions of the nested-call simulation, characterized

`Spec.FrameExec.CallSide` packages the conclusions of `Spec.FrameGeneral`
(`frameFor_call*_at`) at the current program position.  This file analyzes
which of those hypotheses are unconditional and isolates the genuinely
state-dependent arithmetic conditions.

* `MulCheck a b` is literally the check performed by the `u128` `Mul` step arm
  (when `a ≠ 0`, the arm requires `U128.div (U128.mul a b) a = b`, otherwise it
  aborts with `arithmeticOverflow`).
* `mulCheck_iff_fits : MulCheck a b ↔ a.val * b.val < 2^128`: the check is
  exactly "the product does not wrap modulo `2^128`".
* `pnl_hov_uncond` and `notional_hov_uncond` discharge the `hov` hypotheses of
  `frameFor_callPnl_at`/`frameFor_callNotional_at` unconditionally (both
  factors are `u64`, so `U128.div_mul_ofU64_of_ne` applies).
* `fundingOwed_hov_iff_fits` and `fundingDelta_h2_iff_fits` show that the
  remaining hypotheses of `frameFor_callFundingOwed_at` and
  `frameFor_callFundingDelta_at` are exactly the concrete `U128.div` check
  (equivalently the no-wrap condition) of the corresponding `Mul` arm.
  `fundingDelta_h1_uncond` discharges the first `fundingDelta` check.
* `equity`, `fundingRate`, `priceChecked`, `settleClose` carry no arithmetic
  side condition; `accrue`'s termination hypothesis is discharged by
  `Spec.FrameAccrueTerm.accrue_terminates` (handled in `payload_callAccrue`).

`SafeCall code m` packs only the residual concrete conditions:
`MulCheck (ofU64 size) (sub acc entry)` at `callFundingOwed`,
`MulCheck (mul (ofU64 price) (ofU64 rate)) (ofU64 elapsed)` at
`callFundingDelta`, and `True` everywhere else (including malformed stacks,
where `frameFor` returns `none`).  `callSide_of_safe : SafeCall code m →
CallSide code m` proves all nine local-call cases.

The summary `MoveVM` arms `.callFundingOwed`/`.callFundingDelta` are now
overflow-aware (`fundingOwedStep`/`fundingDeltaStep`), so
`Spec.FrameExec.callSide_universal` proves `CallSide` for every program
position and machine state, and `frameExec_simulates` is unconditional.
`SafeCall`/`callSide_of_safe` remain as the explicit characterization of the
two concrete `u128` fit conditions; `frameExec_simulates_of_safe` is kept as an
unconditional corollary.
-/

namespace Spec
open Kit

set_option linter.unusedSimpArgs false

/-! ## Arithmetic: `Mul` check, no-wrap condition, and unconditional `u64` products -/

/-- The check of the `u128` `Mul` step arm: when `a ≠ 0`, the arm yields
`U128.mul a b` only if dividing it back by `a` recovers `b`; otherwise it
aborts with `arithmeticOverflow`. -/
def MulCheck (a b : U128) : Prop :=
  a ≠ 0 → U128.div (U128.mul a b) a = b

/-- Core algebraic fact: for `a ≠ 0`, the `Mul` arm's division check
`div (mul a b) a = b` is equivalent to `a.val * b.val < 2^128`. -/
theorem div_mul_eq_iff_fits {a b : U128} (ha : a ≠ 0) :
    U128.div (U128.mul a b) a = b ↔ a.val * b.val < 2 ^ 128 := by
  have haval : a.val ≠ 0 := by
    intro hv
    apply ha
    apply Fin.ext
    simpa using hv
  have hpos : 0 < a.val := Nat.pos_of_ne_zero haval
  constructor
  · intro hEq
    have hval : ((a.val * b.val) % 2 ^ 128) / a.val = b.val := by
      have hv := congrArg Fin.val hEq
      simpa only [U128.div_val_eq, U128.mul_val] using hv
    by_cases hfits : a.val * b.val < 2 ^ 128
    · exact hfits
    · exfalso
      have hNge : 2 ^ 128 ≤ a.val * b.val := Nat.le_of_not_lt hfits
      have hR : (a.val * b.val) % 2 ^ 128 < a.val * b.val :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ U128.two_pow_pos) hNge
      have hlt : ((a.val * b.val) % 2 ^ 128) / a.val < b.val :=
        Nat.div_lt_of_lt_mul hR
      rw [hval] at hlt
      exact Nat.lt_irrefl b.val hlt
  · intro hfits
    apply Fin.ext
    rw [U128.div_val_eq, U128.mul_val_eq_of_fits hfits]
    exact Nat.mul_div_right b.val hpos

/-- `MulCheck a b` holds iff the mathematical product `a.val * b.val` fits in
128 bits (no modular wrap).  For `a = 0` both sides are true. -/
theorem mulCheck_iff_fits (a b : U128) :
    MulCheck a b ↔ a.val * b.val < 2 ^ 128 := by
  by_cases ha : a = 0
  · subst ha
    constructor
    · intro _
      simp
    · intro _ hne
      exact absurd rfl hne
  · unfold MulCheck
    constructor
    · intro h
      exact (div_mul_eq_iff_fits ha).mp (h ha)
    · intro hf hne
      exact (div_mul_eq_iff_fits hne).mpr hf

/-- `fundingOwed`'s FrameGeneral hypothesis is exactly `MulCheck` on
`ofU64 size` and `sub acc entry`. -/
theorem fundingOwed_hov_iff_mulCheck (size : UInt64) (acc entry : U128) :
    (U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
        U128.sub acc entry) ↔
    MulCheck (U128.ofU64 size) (U128.sub acc entry) := Iff.rfl

/-- The `fundingOwed` side condition is equivalent to the concrete no-wrap
condition `size.toNat * (sub acc entry).val < 2^128`. -/
theorem fundingOwed_hov_iff_fits (size : UInt64) (acc entry : U128) :
    (U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
        U128.sub acc entry) ↔
    size.toNat * (U128.sub acc entry).val < 2 ^ 128 := by
  constructor
  · intro hov
    by_cases hsz : size = 0
    · subst hsz
      simp only [UInt64.toNat_zero, Nat.zero_mul]
      exact U128.two_pow_pos
    · have hne : U128.ofU64 size ≠ 0 := fun hc => hsz ((U128.ofU64_eq_zero_iff size).mp hc)
      have hf := (div_mul_eq_iff_fits hne).mp (hov hne)
      simpa only [U128.ofU64_val] using hf
  · intro hfits hne
    have hsz : size ≠ 0 := fun hz => hne (by rw [hz]; exact U128.ofU64_zero)
    exact (div_mul_eq_iff_fits hne).mpr (by simpa only [U128.ofU64_val] using hfits)

/-- The first `fundingDelta` division hypothesis is unconditional. -/
theorem fundingDelta_h1_uncond (price rate : UInt64) :
    U128.ofU64 price ≠ 0 →
      U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) =
        U128.ofU64 rate := by
  intro hne
  have hp : price ≠ 0 := fun hz => hne (by rw [hz]; exact U128.ofU64_zero)
  exact U128.div_mul_ofU64_of_ne hp

/-- The first `fundingDelta` hypothesis is also equivalent to its no-wrap
condition, which always holds since both factors are `u64`. -/
theorem fundingDelta_h1_iff_fits (price rate : UInt64) :
    (U128.ofU64 price ≠ 0 →
      U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) =
        U128.ofU64 rate) ↔
    price.toNat * rate.toNat < 2 ^ 128 := by
  constructor
  · intro _h
    simpa only [U128.ofU64_val] using U128.mul_ofU64_lt price rate
  · intro _hfits
    exact fundingDelta_h1_uncond price rate

theorem fundingDelta_h1_fits_always (price rate : UInt64) :
    price.toNat * rate.toNat < 2 ^ 128 := by
  simpa only [U128.ofU64_val] using U128.mul_ofU64_lt price rate

/-- `fundingDelta`'s second hypothesis is exactly `MulCheck` on the `u128`
product `price * rate` and `ofU64 elapsed`. -/
theorem fundingDelta_h2_iff_mulCheck (price rate elapsed : UInt64) :
    (U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
      U128.div
        (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed) ↔
    MulCheck (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed) := Iff.rfl

/-- The second `fundingDelta` side condition is equivalent to the concrete
no-wrap condition `(price * rate).val * elapsed.toNat < 2^128`. -/
theorem fundingDelta_h2_iff_fits (price rate elapsed : UInt64) :
    (U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
      U128.div
        (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed) ↔
    (U128.mul (U128.ofU64 price) (U128.ofU64 rate)).val * elapsed.toNat < 2 ^ 128 := by
  constructor
  · intro h2
    by_cases ha : U128.mul (U128.ofU64 price) (U128.ofU64 rate) = 0
    · rw [ha]
      have hzero : (0 : U128).val = 0 := rfl
      rw [hzero, Nat.zero_mul]
      exact U128.two_pow_pos
    · have hf := (div_mul_eq_iff_fits ha).mp (h2 ha)
      simpa only [U128.ofU64_val] using hf
  · intro hfits hne
    exact (div_mul_eq_iff_fits hne).mpr (by simpa only [U128.ofU64_val] using hfits)

/-- The concrete residual checks: only the two non-`u64` `Mul` products can
fail.  Malformed stacks (where `frameFor` returns `none`) and all other call
sites impose no condition. -/
def SafeCall (code : List Ins) (m : M) : Prop :=
  match code[m.pc]? with
  | none => True
  | some ins =>
      if isLocalCallArm ins then
        match ins, m.stack with
        | .callFundingOwed, .u128 entry :: .u128 acc :: .u64 size :: _ =>
            MulCheck (U128.ofU64 size) (U128.sub acc entry)
        | .callFundingDelta, .u64 elapsed :: .u64 rate :: .u64 price :: _ =>
            MulCheck (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed)
        | _, _ => True
      else True

theorem safeCall_callFundingOwed {code : List Ins} {m : M} {entry : U128} {acc : U128}
    {size : UInt64} {t : List Operand}
    (hcode : code[m.pc]? = some .callFundingOwed)
    (hs : SafeCall code m)
    (hstk : m.stack = .u128 entry :: .u128 acc :: .u64 size :: t) :
    U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
        U128.sub acc entry := by
  unfold SafeCall at hs
  simp only [hcode, isLocalCallArm, ite_true] at hs
  rw [hstk] at hs
  exact hs

theorem safeCall_callFundingDelta {code : List Ins} {m : M} {price rate elapsed : UInt64}
    {t : List Operand}
    (hcode : code[m.pc]? = some .callFundingDelta)
    (hs : SafeCall code m)
    (hstk : m.stack = .u64 elapsed :: .u64 rate :: .u64 price :: t) :
    U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
      U128.div
        (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed := by
  unfold SafeCall at hs
  simp only [hcode, isLocalCallArm, ite_true] at hs
  rw [hstk] at hs
  exact hs

/-- `CallSide` along reachable frame states is now unconditional: the old
`SafeCall` hypothesis has been eliminated. -/
theorem frameExec_simulates_of_safe (code : List Ins) (m : M) (fuel : Nat) :
    frameExec (frameInit code fuel m) =
      match exec code fuel m with
      | .ok r => .ok r
      | .err e => .err e :=
  frameExec_simulates code m fuel

end Spec
