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

`CallSide` is **not** universally true for arbitrary states: both residual
products can overflow `u128` (concrete counterexample in
`not_callSide_universal`).  Under `SafeCall` along reachable states,
`frameExec_simulates_of_safe` recovers the frame-machine simulation.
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

/-- The `callPnl` division hypothesis is unconditional: both factors are `u64`. -/
theorem pnl_hov_uncond (size : UInt64) :
    ∀ d : UInt64, U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 d)) (U128.ofU64 size) = U128.ofU64 d := by
  intro d hne
  have hsz : size ≠ 0 := fun hz => hne (by rw [hz]; exact U128.ofU64_zero)
  exact U128.div_mul_ofU64_of_ne hsz

/-- The `callNotional` division hypothesis is unconditional: both factors are `u64`. -/
theorem notional_hov_uncond (size price : UInt64) :
    size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofU64 size) = U128.ofU64 price := by
  intro hsz
  exact U128.div_mul_ofU64_of_ne hsz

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

/-! ## The per-call payload and its reduction to the `frameFor_call*_at` statements -/

/-- The two conclusions required by `CallSide` for a specific frame `f` at
program `code`, machine `m`. -/
def SidePayload (code : List Ins) (m : M) (f : CallFrame) : Prop :=
  (∀ r : M, exec f.callee f.fuel f.entry = .ok r →
      match f.returnTo f.entry r with
      | some m' => step code m = .yield m'
      | none => step code m = .err (.moveAbort 0x20002)) ∧
  (∀ e : Err, exec f.callee f.fuel f.entry = .err e → step code m = .err e)

/-- A `frameFor_call*_at`-style statement (`f.run` agrees with `step`) yields
`SidePayload` by unfolding `CallFrame.run` and case-splitting the callee
outcome and the splice function. -/
theorem sidePayload_of_run {code : List Ins} {m : M} {f : CallFrame}
    (h : match f.run with
      | .ok m' => step code m = .yield m'
      | .err e => step code m = .err e) :
    SidePayload code m f := by
  unfold CallFrame.run at h
  constructor
  · intro r hr
    simp only [hr] at h
    cases hret : f.returnTo f.entry r with
    | none => simp only [hret] at h; exact h
    | some m' => simp only [hret] at h; exact h
  · intro e he
    simp only [he] at h
    exact h

theorem payload_callPnl (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callPnl)
    (hff : frameFor .callPnl m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ isLong price entry size t heq
    have h := frameFor_callPnl_at size entry price isLong (pnl_hov_uncond size) code m t hlook heq
    rw [hff] at h
    exact sidePayload_of_run h
  · contradiction

theorem payload_callEquity (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callEquity)
    (hff : frameFor .callEquity m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ owed price isLong entry size coll t heq
    have h := frameFor_callEquity_at coll size entry price owed isLong code m t hlook heq
    rw [hff] at h
    exact sidePayload_of_run h
  · contradiction

theorem payload_callFundingRate (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callFundingRate)
    (hff : frameFor .callFundingRate m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ fb short long t heq
    have h := frameFor_callFundingRate_at long short fb code m t hlook heq
    rw [hff] at h
    exact sidePayload_of_run h
  · contradiction

theorem payload_callFundingOwed (size : UInt64) (acc entry : U128)
    (code : List Ins) (m : M) (t : List Operand) (f : CallFrame)
    (hlook : code[m.pc]? = some .callFundingOwed)
    (hff : frameFor .callFundingOwed m = some f)
    (hstk : m.stack = .u128 entry :: .u128 acc :: .u64 size :: t)
    (hov : U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
        U128.sub acc entry) :
    SidePayload code m f := by
  have h := frameFor_callFundingOwed_at size acc entry hov code m t hlook hstk
  rw [hff] at h
  exact sidePayload_of_run h

theorem payload_callFundingDelta (price rate elapsed : UInt64)
    (code : List Ins) (m : M) (t : List Operand) (f : CallFrame)
    (hlook : code[m.pc]? = some .callFundingDelta)
    (hff : frameFor .callFundingDelta m = some f)
    (hstk : m.stack = .u64 elapsed :: .u64 rate :: .u64 price :: t)
    (h2 : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
      U128.div
        (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed) :
    SidePayload code m f := by
  have h := frameFor_callFundingDelta_at price rate elapsed
    (fundingDelta_h1_uncond price rate) h2 code m t hlook hstk
  rw [hff] at h
  exact sidePayload_of_run h

theorem payload_callNotional (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callNotional)
    (hff : frameFor .callNotional m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ price size t heq
    have h := frameFor_callNotional_at size price (notional_hov_uncond size price) code m t hlook heq
    rw [hff] at h
    exact sidePayload_of_run h
  · contradiction

/-- `priceChecked` at an arbitrary program position.  Unlike
`frameFor_callPriceChecked_at`, this is stated for an arbitrary `m.feed`
(the callee reads `getD 0 0`, `getD 1 0`, `getD 2 0`, exactly as the summary
arm does), so no `feed = [p, ts, ma]` shape restriction is needed. -/
theorem payload_callPriceChecked (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callPriceChecked)
    (hff : frameFor .callPriceChecked m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ t heq
    injection hff' with hf
    subst hf
    apply sidePayload_of_run
    have h := frame_callPriceChecked (m.feed.getD 0 0) (m.feed.getD 1 0) (m.feed.getD 2 0) m.now
    obtain ⟨h0, hstale, hfresh⟩ := h
    by_cases hp0 : m.feed.getD 0 0 = 0
    · have hexec := h0 hp0
      have hp0dec : decide (m.feed.getD 0 0 = 0) = true := decide_eq_true hp0
      simp only [CallFrame.run, hexec, step, hlook, heq, hp0dec, decide_true,
        Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    · by_cases hOK : priceCheckedOK (m.feed.getD 0 0) (m.feed.getD 1 0) (m.feed.getD 2 0) m.now
      · obtain ⟨r, hr, hrst, hrpc⟩ := hfresh hOK
        have hOK' : m.feed.getD 0 0 ≠ 0 ∧ m.feed.getD 1 0 ≤ m.now ∧
            m.now - m.feed.getD 1 0 ≤ m.feed.getD 2 0 := hOK
        have hdec : decide (m.feed.getD 1 0 ≤ m.now ∧
            m.now - m.feed.getD 1 0 ≤ m.feed.getD 2 0) = true :=
          decide_eq_true ⟨hOK'.2.1, hOK'.2.2⟩
        have hp0F : decide (m.feed.getD 0 0 = 0) = false := decide_eq_false_iff_not.mpr hp0
        simp only [CallFrame.run, hr, hrst, hrpc, step, hlook, heq, hp0F, hdec,
          decide_false, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          List.cons_append, List.nil_append, Nat.reduceAdd]
      · have hst := hstale hp0 hOK
        have hdecF : decide (m.feed.getD 1 0 ≤ m.now ∧
            m.now - m.feed.getD 1 0 ≤ m.feed.getD 2 0) = false := by
          apply decide_eq_false_iff_not.mpr
          intro hc
          exact hOK ⟨hp0, hc.1, hc.2⟩
        have hp0F : decide (m.feed.getD 0 0 = 0) = false := decide_eq_false_iff_not.mpr hp0
        simp only [CallFrame.run, hst, step, hlook, heq, hp0F, hdecF,
          decide_false, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          Nat.reduceAdd]
  · contradiction

/-- `accrue` at an arbitrary program position, without any termination
hypothesis: `Spec.frameAccrueTerm.accrue_terminates` splits on
`accrueModel m.mkt price now`. -/
theorem payload_callAccrue (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callAccrue)
    (hff : frameFor .callAccrue m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ now price t heq
    injection hff' with hf
    subst hf
    apply sidePayload_of_run
    have hterm := accrue_terminates m.mkt price now
    cases hm : accrueModel m.mkt price now with
    | ok s' =>
      rw [hm] at hterm
      obtain ⟨r, hr, hr_mkt, hr_pc⟩ := hterm
      unfold CallFrame.run
      rw [hr]
      dsimp only
      simp only [step, hlook, heq, hm, hr_mkt]
    | error e =>
      rw [hm] at hterm
      unfold CallFrame.run
      rw [hterm]
      dsimp only
      simp only [step, hlook, heq, hm]
  · contradiction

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

theorem payload_callSettleClose (code : List Ins) (m : M) (f : CallFrame)
    (hlook : code[m.pc]? = some .callSettleClose)
    (hff : frameFor .callSettleClose m = some f) : SidePayload code m f := by
  have hff' := hff
  simp only [frameFor] at hff'
  split at hff'
  · rename_i _ price t heq
    have h := frameFor_callSettleClose_at m.mkt m.acct price code m t hlook rfl rfl heq
    rw [hff] at h
    exact sidePayload_of_run h
  · contradiction

/-- All nine local-call cases: the concrete residual conditions in `SafeCall`
imply `CallSide` at an arbitrary program position and machine. -/
theorem callSide_of_safe {code : List Ins} {m : M} (hs : SafeCall code m) :
    CallSide code m := by
  unfold CallSide
  cases hcode : code[m.pc]? with
  | none => simp
  | some ins =>
    simp only [hcode]
    by_cases hloc : isLocalCallArm ins = true
    · simp only [hloc, ite_true]
      cases hff : frameFor ins m with
      | none => simp [hff]
      | some f =>
        simp only [hff]
        cases ins with
        | callPnl => exact payload_callPnl code m f hcode hff
        | callEquity => exact payload_callEquity code m f hcode hff
        | callFundingRate => exact payload_callFundingRate code m f hcode hff
        | callFundingOwed =>
          have hff' := hff
          simp only [frameFor] at hff'
          split at hff'
          · rename_i _ entry acc size t heq
            have hov := safeCall_callFundingOwed (code := code) (m := m) (entry := entry)
              (acc := acc) (size := size) (t := t) hcode hs heq
            exact payload_callFundingOwed size acc entry code m t f hcode hff heq hov
          · contradiction
        | callFundingDelta =>
          have hff' := hff
          simp only [frameFor] at hff'
          split at hff'
          · rename_i _ elapsed rate price t heq
            have h2 := safeCall_callFundingDelta (code := code) (m := m)
              (price := price) (rate := rate) (elapsed := elapsed) (t := t) hcode hs heq
            exact payload_callFundingDelta price rate elapsed code m t f hcode hff heq h2
          · contradiction
        | callNotional => exact payload_callNotional code m f hcode hff
        | callPriceChecked => exact payload_callPriceChecked code m f hcode hff
        | callAccrue => exact payload_callAccrue code m f hcode hff
        | callSettleClose => exact payload_callSettleClose code m f hcode hff
        | _ => simp [isLocalCallArm] at hloc
    · simp [hloc]

/-! ## Non-universality of `CallSide` -/

/-- A concrete `fundingOwed` program state whose `size * (acc - entry)` product
wraps modulo `2^128`: the callee aborts with `arithmeticOverflow` while the
summary `step` always pushes `fundingOwedResult`. -/
def overflowSize : UInt64 := 18446744073709551615
def overflowAcc : U128 := U128.ofNat (2 ^ 127)

def fundingOwedOverflowState : M :=
  { pc := 0, locals := [], stack := [.u128 0, .u128 overflowAcc, .u64 overflowSize], obj := [] }

/-- The overlarge `fundingOwed` product makes the callee abort in the `Mul`
step arm: `exec fundingOwedProgram 40 (owedInit ...)` is
`.err .arithmeticOverflow`. -/
theorem fundingOwed_exec_overflow (size : UInt64) (acc entry : U128)
    (hgt : ¬ acc ≤ entry) (hsz : size ≠ 0)
    (hfail : U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) ≠
      U128.sub acc entry) :
    exec fundingOwedProgram 40 (owedInit size acc entry) = .err .arithmeticOverflow := by
  have hb : decide (acc ≤ entry) = false := decide_eq_false_iff_not.mpr hgt
  have hsz' : (size == 0) = false := by
    cases hh : (size == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) hsz
  have hsubF : U128.subOverflow acc entry = false := U128.subOverflow_eq_false_of_not_le hgt
  have hne : U128.ofU64 size ≠ 0 := fun hc => hsz ((U128.ofU64_eq_zero_iff size).mp hc)
  have hfailF : (U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
      U128.sub acc entry) = False := eq_false hfail
  simp (config := { maxSteps := 4000000 }) only [exec, fundingOwedProgram, owedInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hb,
    hsz', hsubF, hne, hfailF, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]

/-- `CallSide` is not provable for arbitrary states: at a stack where the
`fundingOwed` `u128` product wraps, the callee aborts with
`arithmeticOverflow` but the summary `step` yields. -/
theorem not_callSide_universal :
    ¬ (∀ (code : List Ins) (m : M), CallSide code m) := by
  intro hall
  have hcs := hall [Ins.callFundingOwed] fundingOwedOverflowState
  unfold CallSide at hcs
  simp only [List.getElem?_cons_zero, isLocalCallArm, ite_true, frameFor] at hcs
  have hgt : ¬ overflowAcc ≤ (0 : U128) := by decide
  have hsz : overflowSize ≠ 0 := by decide
  have hne : U128.ofU64 overflowSize ≠ 0 :=
    fun hc => hsz ((U128.ofU64_eq_zero_iff overflowSize).mp hc)
  have hprod : ¬ (overflowSize.toNat * (U128.sub overflowAcc 0).val < 2 ^ 128) := by decide
  have hfail : U128.div (U128.mul (U128.ofU64 overflowSize) (U128.sub overflowAcc 0))
      (U128.ofU64 overflowSize) ≠ U128.sub overflowAcc 0 := by
    intro heq
    exact hprod ((div_mul_eq_iff_fits hne).mp heq)
  have hoverr := fundingOwed_exec_overflow overflowSize overflowAcc 0 hgt hsz hfail
  have hstep := hcs.2 .arithmeticOverflow hoverr
  simp only [step, List.getElem?_cons_zero, ite_true] at hstep
  cases hstep

/-- `CallSide` along reachable frame states, reduced to the concrete
`SafeCall` arithmetic checks. -/
theorem frameExec_simulates_of_safe (code : List Ins) (m : M) (fuel : Nat)
    (hsafe : ∀ t : FrameState, ExecReach (frameInit code fuel m) t → SafeCall t.code t.m) :
    frameExec (frameInit code fuel m) =
      match exec code fuel m with
      | .ok r => .ok r
      | .err e => .err e :=
  frameExec_simulates code m fuel (fun t ht => callSide_of_safe (hsafe t ht))

end Spec
