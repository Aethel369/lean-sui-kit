import Spec.CallFrames

/-!
# Unconditional termination and call frames for `accrue`

`Spec.Perps.accrue_exec` states its `.ok` branch only conditionally
(`∀ m, exec accrueProgram 90 (accrueInit s price now) = .ok m → m.mkt = s' ∧ m.pc = 89`),
so `Spec.frame_callAccrue` and `Spec.frameFor_callAccrue` carry an explicit termination
hypothesis `hterm : ∃ r, exec ... = .ok r`.

This file discharges that hypothesis: `accrue_terminates` proves that whenever
`accrueModel s price now = .ok s'`, the bytecode actually returns `.ok r` at `pc = 89`
with `r.mkt = s'` (and on `.error e` it aborts with `e`). `frame_callAccrue_total` and
`frameFor_callAccrue_total` are the unconditional versions of the two existing
theorems.
-/

namespace Spec
open Kit

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
/-- `accrueProgram` (90 instructions) never gets stuck on a model-success input: if
`accrueModel s price now = .ok s'`, the callee terminates at `pc = 89` with the market
in `s'`; if the model errors, it aborts with the same error. -/
theorem accrue_terminates (s : MarketState) (price now : UInt64) :
    match accrueModel s price now with
    | .ok s' => ∃ r, exec accrueProgram 90 (accrueInit s price now) = .ok r ∧ r.mkt = s' ∧ r.pc = 89
    | .error e => exec accrueProgram 90 (accrueInit s price now) = .err e := by
  unfold accrueModel
  by_cases hlt : s.lastFundingMs < now
  · have hel : accrueElapsed s now = now - s.lastFundingMs := by
      unfold accrueElapsed; rw [ite_eq_left hlt]
    have hpos : 0 < accrueElapsed s now := by rw [hel]; exact u64_sub_pos hlt
    have hltb : decide (s.lastFundingMs < now) = true := decide_eq_true hlt
    have hpostb : decide ((0 : UInt64) < now - s.lastFundingMs) = true := decide_eq_true (u64_sub_pos hlt)
    have hsubE : (now < s.lastFundingMs) = False :=
      eq_false (fun hc => Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp hc) (UInt64.lt_iff_toNat_lt.mp hlt))
    have hovT : U128.addOverflow (U128.ofU64 s.longSize) (U128.ofU64 s.shortSize) = false :=
      U128.addOverflow_ofU64 s.longSize s.shortSize
    rw [ite_eq_left hpos]
    by_cases htot : 0 < accrueTotal s
    · have htot' : (0 : U128) < U128.add (U128.ofU64 s.longSize) (U128.ofU64 s.shortSize) := by
        unfold accrueTotal at htot; exact htot
      have htotb : decide ((0 : U128) < U128.add (U128.ofU64 s.longSize) (U128.ofU64 s.shortSize)) = true :=
        decide_eq_true htot'
      rw [ite_eq_left htot]
      unfold accrueStep accrueDelta
      rw [hel]
      by_cases hds : fundingDeltaSafe price (fundingRateResult s.longSize s.shortSize s.fundingBps) (now - s.lastFundingMs)
      · rw [ite_eq_left hds]
        have hdelta_ok := fundingDeltaStep_eq_ok_of_safe hds
        by_cases hlo : s.shortSize < s.longSize
        · have hlob : decide (s.shortSize < s.longSize) = true := decide_eq_true hlo
          rw [ite_eq_left hlo]
          cases hov : U128.addOverflow s.fundingLong
              (fundingDeltaResult price (fundingRateResult s.longSize s.shortSize s.fundingBps) (now - s.lastFundingMs))
          · simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
              hovT, htotb, hdelta_ok, hlob, hov, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
            exact ⟨_, rfl, rfl, rfl⟩
          · simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
              hovT, htotb, hdelta_ok, hlob, hov, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
        · have hlob : decide (s.shortSize < s.longSize) = false := decide_eq_false_iff_not.mpr hlo
          rw [ite_eq_right hlo]
          by_cases hsh : s.longSize < s.shortSize
          · have hshb : decide (s.longSize < s.shortSize) = true := decide_eq_true hsh
            rw [ite_eq_left hsh]
            cases hov : U128.addOverflow s.fundingShort
                (fundingDeltaResult price (fundingRateResult s.longSize s.shortSize s.fundingBps) (now - s.lastFundingMs))
            · simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
                List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
                hovT, htotb, hdelta_ok, hlob, hshb, hov, decide_true, decide_false, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
              exact ⟨_, rfl, rfl, rfl⟩
            · simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
                List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
                hovT, htotb, hdelta_ok, hlob, hshb, hov, decide_true, decide_false, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
          · have hshb : decide (s.longSize < s.shortSize) = false := decide_eq_false_iff_not.mpr hsh
            rw [ite_eq_right hsh]
            simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
              hovT, htotb, hdelta_ok, hlob, hshb, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
            exact ⟨_, rfl, rfl, rfl⟩
      · rw [ite_eq_right hds]
        have hdelta_err := fundingDeltaStep_eq_err_of_not_safe hds
        simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
          hovT, htotb, hdelta_err, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
    · have htotb : decide ((0 : U128) < U128.add (U128.ofU64 s.longSize) (U128.ofU64 s.shortSize)) = false := by
        apply decide_eq_false_iff_not.mpr
        unfold accrueTotal at htot; exact htot
      rw [ite_eq_right htot]
      simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, hpostb, hsubE,
        hovT, htotb, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
      exact ⟨_, rfl, rfl, rfl⟩
  · have hel0 : accrueElapsed s now = 0 := by
      unfold accrueElapsed; rw [ite_eq_right hlt]
    have hnpos : ¬ (0 < accrueElapsed s now) := by
      rw [hel0]; intro h; exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp h)
    have hltb : decide (s.lastFundingMs < now) = false := decide_eq_false_iff_not.mpr hlt
    rw [ite_eq_right hnpos]
    simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
    exact ⟨_, rfl, rfl, rfl⟩

/-- Unconditional `frame_callAccrue`: on model success the callee returns `.ok r` with
`r.mkt = s'` and `r.pc = 89`; on model error it aborts with the same error. -/
theorem frame_callAccrue_total (s : MarketState) (price now : UInt64) :
    match accrueModel s price now with
    | .ok s' => ∃ r, exec accrueProgram 90 (accrueInit s price now) = .ok r ∧ r.mkt = s' ∧ r.pc = 89
    | .error e => exec accrueProgram 90 (accrueInit s price now) = .err e :=
  accrue_terminates s price now

set_option linter.unusedSimpArgs false in
/-- Unconditional `frameFor_callAccrue`: the frame `frameFor .callAccrue m` run
from `.u64 now :: .u64 price :: .marketRef :: t` agrees with the summary
`step [Ins.callAccrue] m`, with no termination hypothesis. -/
theorem frameFor_callAccrue_total (s : MarketState) (price now : UInt64)
    (m : M) (t : List Operand)
    (hpc : m.pc = 0) (hmkt : m.mkt = s)
    (hstk : m.stack = .u64 now :: .u64 price :: .marketRef :: t) :
    (match frameFor .callAccrue m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callAccrue] m = .yield m'
         | .err e => step [Ins.callAccrue] m = .err e)
     | none => False) := by
  have h := frame_callAccrue_total s price now
  have hfr : frameFor .callAccrue m =
      some { callee := accrueProgram, fuel := 90, entry := accrueInit s price now, returnTo := fun _ r => some { m with stack := t, mkt := r.mkt, pc := m.pc + 1 } } := by
    simp only [frameFor, hstk, hmkt]
  cases hm : accrueModel s price now with
  | ok s' =>
    rw [hm] at h
    rcases h with ⟨r, hr, hr_mkt, hr_pc⟩
    rw [hfr]
    simp only [CallFrame.run, hr, hr_mkt, hmkt, step, List.getElem?_cons_zero, hstk, hm,
      hpc, ite_true]
  | error e =>
    rw [hm] at h
    rw [hfr]
    simp only [CallFrame.run, h, hmkt, step, List.getElem?_cons_zero, hstk, hm, hpc]

end Spec
