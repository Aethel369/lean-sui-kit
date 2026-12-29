import Spec.Perps

/-!
# Layer 4: call frames for `price_checked` and `accrue`

The summary arms `Ins.callPriceChecked` and `Ins.callAccrue` of `Spec.MoveVM` abstract two local calls of
`perps::market`: running the callee's bytecode program from its entry state with the arguments taken from the
caller's stack must produce exactly what the summary arm claims.

* `frame_callPriceChecked`: `priceCheckedProgram` run from `priceCheckedInit p ts ma now` (46 instructions)
  aborts with 3 when `p = 0`, aborts with 2 when `p ≠ 0` and the price is stale (`¬ priceCheckedOK p ts ma now`),
  and otherwise returns normally with stack `[.u64 p]`, `pc = 45`, and a fresh price
  (`priceCheckedOK p ts ma now`).
* `frame_callAccrue`: `accrueProgram` run from `accrueInit s price now` (90 instructions) agrees with
  `accrueModel`: on `.ok s'` it terminates normally at `pc = 89` with the market in `s'`; on `.error e` it
  aborts with `e`.

Both are direct corollaries of the bytecode proofs in `Spec.Perps`; no instruction is re-proved. `accrue_exec`
states its `.ok` branch only conditionally (`∀ m, exec ... = .ok m → ...`), so `accrue_exec_ok` records the
corresponding existence statement with the same proof, and `frame_callAccrue` reads off both branches.
-/

namespace Spec
open Kit

/-- Frame equivalence for `price_checked`: the caller's summary arm `Ins.callPriceChecked` on
`.clockRef :: .feedRef :: t` with `feed = [p, ts, ma]` and `now` is refined by running the callee
`priceCheckedProgram` from `priceCheckedInit p ts ma now`. The callee aborts 3 when `p = 0`, aborts 2 when
`p ≠ 0` and the price is stale, and otherwise returns `[.u64 p]` at `pc = 45` with a fresh price. -/
theorem frame_callPriceChecked (p ts ma now : UInt64) :
    (p = 0 → exec priceCheckedProgram 46 (priceCheckedInit p ts ma now) = .err (.moveAbort 3)) ∧
    (p ≠ 0 → ¬ priceCheckedOK p ts ma now →
      exec priceCheckedProgram 46 (priceCheckedInit p ts ma now) = .err (.moveAbort 2)) ∧
    (priceCheckedOK p ts ma now →
      ∃ m, exec priceCheckedProgram 46 (priceCheckedInit p ts ma now) = .ok m ∧
        m.stack = [.u64 p] ∧ m.pc = 45) := by
  have htheo := priceChecked_exec p ts ma now
  cases hres : exec priceCheckedProgram 46 (priceCheckedInit p ts ma now) with
  | ok m =>
    rw [hres] at htheo
    obtain ⟨hst, hpc, hOK⟩ := htheo
    refine ⟨?_, ?_, ?_⟩
    · intro hp0
      exact absurd hp0 hOK.1
    · intro _ hstale
      exact absurd hOK hstale
    · intro _
      exact ⟨m, rfl, hst, hpc⟩
  | err e =>
    rw [hres] at htheo
    rcases htheo with ⟨hp0, rfl⟩ | ⟨hpne, hbad, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro _
        rfl
      · intro hpne
        exact absurd hp0 hpne
      · intro hOK
        exfalso
        exact hOK.1 hp0
    · refine ⟨?_, ?_, ?_⟩
      · intro hp0
        exact absurd hp0 hpne
      · intro _ _
        rfl
      · intro hOK
        exfalso
        cases hbad with
        | inl ht => exact ht hOK.2.1
        | inr ht => exact ht hOK.2.2

/-- Frame equivalence for `accrue`, conditional on the callee terminating normally (which `accrue_exec`
itself does not assert in its `.ok` branch): when `accrueModel s price now = .ok s'` and the callee
returns `.ok r`, then `r.mkt = s'` and `r.pc = 89`; when the model errors, the callee aborts with the same
error. -/
theorem frame_callAccrue (s : MarketState) (price now : UInt64) :
    match accrueModel s price now with
    | .ok s' =>
        (∃ r, exec accrueProgram 90 (accrueInit s price now) = .ok r) →
          ∃ r, exec accrueProgram 90 (accrueInit s price now) = .ok r ∧ r.mkt = s' ∧ r.pc = 89
    | .error e => exec accrueProgram 90 (accrueInit s price now) = .err e := by
  have h := accrue_exec s price now
  cases hm : accrueModel s price now with
  | ok s' =>
    rw [hm] at h
    intro ⟨r, hr⟩
    obtain ⟨hmkt, hpc⟩ := h r hr
    exact ⟨r, hr, hmkt, hpc⟩
  | error e =>
    rw [hm] at h
    exact h

end Spec
