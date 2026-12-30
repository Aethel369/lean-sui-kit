import Spec.Perps

/-!
# Frame equivalence for the pure math call arms

For each pure math arm of `Spec.step` (`callPnl`, `callEquity`, `callFundingRate`,
`callFundingOwed`, `callFundingDelta`, `callNotional`), running the actual callee
bytecode program from its initial state yields the same result value as the
summary arm computes, and a single arm step on the matching argument stack
produces that result on top of the caller's remaining stack.

These are direct corollaries of the `*_exec` theorems in `Spec.Perps`; no
instruction is re-proved.
-/

namespace Spec
open Kit

/-- `callPnl` frame: `pnlProgram` on `(size, entry, price, is_long)` returns
`pnlResult size entry price isLong` at `pc = 43`, and the arm pushes exactly
that value on top of the caller's tail `t`. -/
theorem frame_callPnl (size entry price : UInt64) (isLong : Bool)
    (hov : ∀ d : UInt64, U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 d)) (U128.ofU64 size) = U128.ofU64 d) :
    match exec pnlProgram 44 (pnlInit size entry price isLong) with
    | .ok r =>
        r.stack = [.u64 (pnlResult size entry price isLong)] ∧ r.pc = 43 ∧
        ∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .bool isLong :: .u64 price :: .u64 entry :: .u64 size :: t →
          step [Ins.callPnl] m = .yield { m with stack := r.stack ++ t, pc := 1 }
    | .err _ => False := by
  have h := pnl_exec size entry price isLong hov
  cases hres : exec pnlProgram 44 (pnlInit size entry price isLong) with
  | ok r =>
    rw [hres] at h
    obtain ⟨hst, hpc⟩ := h
    refine ⟨hst, hpc, ?_⟩
    intro m t hmPc hstk
    simp only [step, hmPc, List.getElem?_cons_zero, hstk, hst, List.cons_append, List.nil_append]
  | err e =>
    rw [hres] at h
    exact h

/-- `callEquity` frame: `equityProgram` returns `equityModel coll size entry
price owed isLong` at `pc = 37`, and the arm pushes that value on top of `t`. -/
theorem frame_callEquity (coll size entry price owed : UInt64) (isLong : Bool) :
    match exec equityProgram 38 (equityInit coll size entry price owed isLong) with
    | .ok r =>
        r.stack = [.u64 (equityModel coll size entry price owed isLong)] ∧ r.pc = 37 ∧
        ∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .u64 owed :: .u64 price :: .bool isLong :: .u64 entry :: .u64 size :: .u64 coll :: t →
          step [Ins.callEquity] m = .yield { m with stack := r.stack ++ t, pc := 1 }
    | .err _ => False := by
  have h := equity_exec coll size entry price owed isLong
  cases hres : exec equityProgram 38 (equityInit coll size entry price owed isLong) with
  | ok r =>
    rw [hres] at h
    obtain ⟨hst, hpc⟩ := h
    refine ⟨hst, hpc, ?_⟩
    intro m t hmPc hstk
    simp only [step, hmPc, List.getElem?_cons_zero, hstk, hst, List.cons_append, List.nil_append]
  | err e =>
    rw [hres] at h
    exact h

/-- `callFundingRate` frame: `fundingRateProgram` returns
`fundingRateResult long short fb` at `pc = 38`, and the arm pushes that value on
top of `t`. -/
theorem frame_callFundingRate (long short fb : UInt64) :
    match exec fundingRateProgram 39 (fundingRateInit long short fb) with
    | .ok r =>
        r.stack = [.u64 (fundingRateResult long short fb)] ∧ r.pc = 38 ∧
        ∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .u64 fb :: .u64 short :: .u64 long :: t →
          step [Ins.callFundingRate] m = .yield { m with stack := r.stack ++ t, pc := 1 }
    | .err _ => False := by
  have h := fundingRate_exec long short fb
  cases hres : exec fundingRateProgram 39 (fundingRateInit long short fb) with
  | ok r =>
    rw [hres] at h
    obtain ⟨hst, hpc⟩ := h
    refine ⟨hst, hpc, ?_⟩
    intro m t hmPc hstk
    simp only [step, hmPc, List.getElem?_cons_zero, hstk, hst, List.cons_append, List.nil_append]
  | err e =>
    rw [hres] at h
    exact h

/-- `callFundingOwed` frame, unconditional: the callee `fundingOwedProgram`
and the summary arm agree on success (pushing `fundingOwedResult` and advancing
to `pc = 39`), and on `arithmeticOverflow` when the `u128` product of
`ofU64 size` and `sub acc entry` wraps. -/
theorem frame_callFundingOwed (size : UInt64) (acc entry : U128) :
    match exec fundingOwedProgram 40 (owedInit size acc entry) with
    | .ok r =>
        r.stack = [.u64 (fundingOwedResult size acc entry)] ∧ r.pc = 39 ∧
        ∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .u128 entry :: .u128 acc :: .u64 size :: t →
          step [Ins.callFundingOwed] m = .yield { m with stack := r.stack ++ t, pc := 1 }
    | .err e =>
        e = .arithmeticOverflow ∧ U128.ofU64 size ≠ 0 ∧
        U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) ≠
          U128.sub acc entry ∧
        (∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .u128 entry :: .u128 acc :: .u64 size :: t →
          step [Ins.callFundingOwed] m = .err e) := by
  by_cases hmul : U128.ofU64 size = 0 ∨
      U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
        U128.sub acc entry
  · have hov : U128.ofU64 size ≠ 0 →
        U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
          U128.sub acc entry := by
      intro hne
      rcases hmul with hz | hd
      · exact absurd hz hne
      · exact hd
    have h := fundingOwed_exec size acc entry hov
    cases hres : exec fundingOwedProgram 40 (owedInit size acc entry) with
    | ok r =>
      rw [hres] at h
      obtain ⟨hst, hpc⟩ := h
      refine ⟨hst, hpc, ?_⟩
      intro m t hmPc hstk
      have hstep := fundingOwedStep_eq_ok size acc entry hmul
      simp only [step, hmPc, List.getElem?_cons_zero, hstk, hstep, hst,
        List.cons_append, List.nil_append]
    | err e =>
      rw [hres] at h
      exact h.elim
  · have hszU : U128.ofU64 size ≠ 0 := by
      intro hz
      exact hmul (Or.inl hz)
    have hfail : U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry))
        (U128.ofU64 size) ≠ U128.sub acc entry := by
      intro hd
      exact hmul (Or.inr hd)
    have hsz : size ≠ 0 := fun hz => hszU (by rw [hz]; exact U128.ofU64_zero)
    have hgt : ¬ acc ≤ entry := by
      intro hle
      apply hfail
      have hzero : U128.sub acc entry = 0 := U128.sub_eq_zero_of_le hle
      rw [hzero, U128.mul_zero]
      apply Fin.ext
      simp [U128.div]
    have hoverr := fundingOwed_exec_overflow size acc entry hgt hsz hfail
    rw [hoverr]
    refine ⟨rfl, hszU, hfail, ?_⟩
    intro m t hmPc hstk
    have hstep := fundingOwedStep_eq_err hszU hfail
    simp only [step, hmPc, List.getElem?_cons_zero, hstk, hstep]

/-- `callFundingDelta` frame, unconditional: the callee `fundingDeltaProgram`
and the summary arm agree on success (pushing `fundingDeltaResult` and
advancing to `pc = 12`) and on `arithmeticOverflow` when the second `u128`
product wraps. -/
theorem frame_callFundingDelta (price rate elapsed : UInt64) :
    match exec fundingDeltaProgram 13 (callArgs [price, rate, elapsed]) with
    | .ok r =>
        r = { pc := 12, locals := [.uninit, .uninit, .uninit],
              stack := [.u128 (fundingDeltaResult price rate elapsed)], obj := [] } ∧
        (∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .u64 elapsed :: .u64 rate :: .u64 price :: t →
          step [Ins.callFundingDelta] m =
            .yield { m with stack := [.u128 (fundingDeltaResult price rate elapsed)] ++ t, pc := 1 })
    | .err e =>
        e = .arithmeticOverflow ∧
        U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 ∧
        U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
          (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) ≠ U128.ofU64 elapsed ∧
        (∀ (m : M) (t : List Operand), m.pc = 0 →
          m.stack = .u64 elapsed :: .u64 rate :: .u64 price :: t →
          step [Ins.callFundingDelta] m = .err e) := by
  have h1 : U128.ofU64 price ≠ 0 →
      U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) =
        U128.ofU64 rate := by
    intro hp
    have hp' : price ≠ 0 := fun hz => hp (by rw [hz]; exact U128.ofU64_zero)
    exact U128.div_mul_ofU64_of_ne hp'
  by_cases hmul : U128.mul (U128.ofU64 price) (U128.ofU64 rate) = 0 ∨
      U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed
  · have h2 : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
        U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
          (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed := by
      intro hne
      rcases hmul with hz | hd
      · exact absurd hz hne
      · exact hd
    have h := fundingDelta_exec price rate elapsed h1 h2
    rw [h]
    dsimp only
    refine ⟨?_, ?_⟩
    · simp [fundingDeltaResult]
    · intro m t hmPc hstk
      have hstep := fundingDeltaStep_eq_ok price rate elapsed hmul
      simp only [step, hmPc, List.getElem?_cons_zero, hstk, hstep,
        List.cons_append, List.nil_append]
  · have hpz : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 := fun hz => hmul (Or.inl hz)
    have hfail : U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) ≠ U128.ofU64 elapsed :=
      fun hd => hmul (Or.inr hd)
    have hov := fundingDelta_exec_overflow price rate elapsed h1 ⟨hpz, hfail⟩
    rw [hov]
    refine ⟨rfl, hpz, hfail, ?_⟩
    intro m t hmPc hstk
    have hstep := fundingDeltaStep_eq_err hpz hfail
    simp only [step, hmPc, List.getElem?_cons_zero, hstk, hstep]

/-- `callNotional` frame: `notionalProgram` on `(size, price)` returns
`notionalResult size price` at `pc = 7` (under the multiplication-no-overflow
hypothesis of `notional_exec`), and the arm pushes that value on top of `t`.
The summary arm itself uses `notionalResult` unconditionally; this theorem only
holds, as `notional_exec` does, under `hov`. -/
theorem frame_callNotional (size price : UInt64)
    (hov : size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofU64 size) = U128.ofU64 price) :
    exec notionalProgram 8 (callArgs [size, price]) =
      .ok { pc := 7, locals := [.uninit, .uninit],
            stack := [.u128 (notionalResult size price)], obj := [] } ∧
    (∀ (m : M) (t : List Operand), m.pc = 0 →
      m.stack = .u64 price :: .u64 size :: t →
      step [Ins.callNotional] m =
        .yield { m with stack := [.u128 (notionalResult size price)] ++ t, pc := 1 }) := by
  have h := notional_exec size price hov
  constructor
  · simpa [notionalResult] using h
  · intro m t hmPc hstk
    simp only [step, hmPc, List.getElem?_cons_zero, hstk, List.cons_append, List.nil_append]

end Spec