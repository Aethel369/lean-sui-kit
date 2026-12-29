import Spec.FramePriceAccrue
import Spec.FrameMath
import Spec.FrameSettle

/-!
# Layer 4: real call frames for the local calls of `perps::market`

For every local-call instruction of `Spec.MoveVM` (`callPnl`, `callEquity`,
`callPriceChecked`, `callAccrue`, `callFundingRate`, `callFundingOwed`,
`callFundingDelta`, `callNotional`, `callSettleClose`) a `CallFrame` is built
from the caller's stack arguments: it holds the **actual callee bytecode
program**, its fuel and its entry state. `CallFrame.run` executes that program
with `Spec.exec` and reconstructs the caller state from the callee's return
value/state. The theorems `frameFor_call*` prove that running the frame agrees
exactly with the summary `step` of the original machine (`.ok m'` ↔ `.yield
m'`, and errors coincide).
-/

namespace Spec
open Kit

/-- A call frame: the callee program, fuel, entry machine, and how to splice the
callee result back into the saved caller state. -/
structure CallFrame where
  callee : List Ins
  fuel : Nat
  entry : M
  returnTo : M → M → Option M

/-- Run the callee bytecode from `entry` with `fuel`; on success splice its
result into the caller with `returnTo`. -/
def CallFrame.run (f : CallFrame) : Out :=
  match exec f.callee f.fuel f.entry with
  | .ok r =>
      match f.returnTo f.entry r with
      | some m' => .ok m'
      | none => .err (.moveAbort 0x20002)
  | .err e => .err e

/-- Build the call frame for a local-call instruction from the caller state. -/
def frameFor : Ins → M → Option CallFrame
  | .callPnl, m =>
      match m.stack with
      | .bool isLong :: .u64 price :: .u64 entry :: .u64 size :: t =>
          some { callee := pnlProgram, fuel := 44, entry := pnlInit size entry price isLong, returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callEquity, m =>
      match m.stack with
      | .u64 owed :: .u64 price :: .bool isLong :: .u64 entry :: .u64 size :: .u64 coll :: t =>
          some { callee := equityProgram, fuel := 38, entry := equityInit coll size entry price owed isLong, returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callFundingRate, m =>
      match m.stack with
      | .u64 fb :: .u64 short :: .u64 long :: t =>
          some { callee := fundingRateProgram, fuel := 39, entry := fundingRateInit long short fb, returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callFundingOwed, m =>
      match m.stack with
      | .u128 entry :: .u128 acc :: .u64 size :: t =>
          some { callee := fundingOwedProgram, fuel := 40, entry := owedInit size acc entry, returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callFundingDelta, m =>
      match m.stack with
      | .u64 elapsed :: .u64 rate :: .u64 price :: t =>
          some { callee := fundingDeltaProgram, fuel := 13, entry := callArgs [price, rate, elapsed], returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callNotional, m =>
      match m.stack with
      | .u64 price :: .u64 size :: t =>
          some { callee := notionalProgram, fuel := 8, entry := callArgs [size, price], returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callPriceChecked, m =>
      match m.stack with
      | .clockRef :: .feedRef :: t =>
          some { callee := priceCheckedProgram, fuel := 46, entry := priceCheckedInit (m.feed.getD 0 0) (m.feed.getD 1 0) (m.feed.getD 2 0) m.now, returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } }
      | _ => none
  | .callAccrue, m =>
      match m.stack with
      | .u64 now :: .u64 price :: .marketRef :: t =>
          some { callee := accrueProgram, fuel := 90, entry := accrueInit m.mkt price now, returnTo := fun _ r => some { m with stack := t, mkt := r.mkt, pc := m.pc + 1 } }
      | _ => none
  | .callSettleClose, m =>
      match m.stack with
      | .ctxRef :: .u64 price :: .addr :: .marketRef :: t =>
          some { callee := settleCloseProgram, fuel := 246, entry := scEntry m.mkt m.acct true price, returnTo := fun _ r => some { m with stack := r.stack ++ t, mkt := r.mkt, acct := r.acct, pc := m.pc + 1 } }
      | _ => none
  | _, _ => none

set_option linter.unusedSimpArgs false in
theorem frameFor_callPnl (size entry price : UInt64) (isLong : Bool)
    (hov : ∀ d : UInt64, U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 d)) (U128.ofU64 size) = U128.ofU64 d)
    (m : M) (t : List Operand) (hpc : m.pc = 0)
    (hstk : m.stack = .bool isLong :: .u64 price :: .u64 entry :: .u64 size :: t) :
    (match frameFor .callPnl m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callPnl] m = .yield m'
         | .err e => step [Ins.callPnl] m = .err e)
     | none => False) := by
  have hf := frame_callPnl size entry price isLong hov
  cases hres : exec pnlProgram 44 (pnlInit size entry price isLong) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, hpc', hstep⟩ := hf
    have hs := hstep m t hpc hstk
    simp only [frameFor, hstk, CallFrame.run, hres, hs, hst, hpc, List.cons_append, List.append_nil]
  | err e =>
    rw [hres] at hf
    exact hf.elim

set_option linter.unusedSimpArgs false in
theorem frameFor_callEquity (coll size entry price owed : UInt64) (isLong : Bool)
    (m : M) (t : List Operand) (hpc : m.pc = 0)
    (hstk : m.stack = .u64 owed :: .u64 price :: .bool isLong :: .u64 entry :: .u64 size :: .u64 coll :: t) :
    (match frameFor .callEquity m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callEquity] m = .yield m'
         | .err e => step [Ins.callEquity] m = .err e)
     | none => False) := by
  have hf := frame_callEquity coll size entry price owed isLong
  cases hres : exec equityProgram 38 (equityInit coll size entry price owed isLong) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, hpc', hstep⟩ := hf
    have hs := hstep m t hpc hstk
    simp only [frameFor, hstk, CallFrame.run, hres, hs, hst, hpc, List.cons_append, List.append_nil]
  | err e =>
    rw [hres] at hf
    exact hf.elim

set_option linter.unusedSimpArgs false in
theorem frameFor_callFundingRate (long short fb : UInt64) (m : M) (t : List Operand)
    (hpc : m.pc = 0) (hstk : m.stack = .u64 fb :: .u64 short :: .u64 long :: t) :
    (match frameFor .callFundingRate m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callFundingRate] m = .yield m'
         | .err e => step [Ins.callFundingRate] m = .err e)
     | none => False) := by
  have hf := frame_callFundingRate long short fb
  cases hres : exec fundingRateProgram 39 (fundingRateInit long short fb) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, hpc', hstep⟩ := hf
    have hs := hstep m t hpc hstk
    simp only [frameFor, hstk, CallFrame.run, hres, hs, hst, hpc, List.cons_append, List.append_nil]
  | err e =>
    rw [hres] at hf
    exact hf.elim

set_option linter.unusedSimpArgs false in
theorem frameFor_callFundingOwed (size : UInt64) (acc entry : U128)
    (hov : U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) =
        U128.sub acc entry)
    (m : M) (t : List Operand) (hpc : m.pc = 0)
    (hstk : m.stack = .u128 entry :: .u128 acc :: .u64 size :: t) :
    (match frameFor .callFundingOwed m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callFundingOwed] m = .yield m'
         | .err e => step [Ins.callFundingOwed] m = .err e)
     | none => False) := by
  have hf := frame_callFundingOwed size acc entry hov
  cases hres : exec fundingOwedProgram 40 (owedInit size acc entry) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, hpc', hstep⟩ := hf
    have hs := hstep m t hpc hstk
    simp only [frameFor, hstk, CallFrame.run, hres, hs, hst, hpc, List.cons_append, List.append_nil]
  | err e =>
    rw [hres] at hf
    exact hf.elim

set_option linter.unusedSimpArgs false in
theorem frameFor_callFundingDelta (price rate elapsed : UInt64)
    (h1 : U128.ofU64 price ≠ 0 →
      U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) = U128.ofU64 rate)
    (h2 : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
      U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed)
    (m : M) (t : List Operand) (hpc : m.pc = 0)
    (hstk : m.stack = .u64 elapsed :: .u64 rate :: .u64 price :: t) :
    (match frameFor .callFundingDelta m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callFundingDelta] m = .yield m'
         | .err e => step [Ins.callFundingDelta] m = .err e)
     | none => False) := by
  have hf := frame_callFundingDelta price rate elapsed h1 h2
  obtain ⟨hok, hstep⟩ := hf
  have hs := hstep m t hpc hstk
  simp only [frameFor, hstk, CallFrame.run, hok, hs, hpc, List.cons_append, List.append_nil]

set_option linter.unusedSimpArgs false in
theorem frameFor_callNotional (size price : UInt64)
    (hov : size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofU64 size) = U128.ofU64 price)
    (m : M) (t : List Operand) (hpc : m.pc = 0)
    (hstk : m.stack = .u64 price :: .u64 size :: t) :
    (match frameFor .callNotional m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callNotional] m = .yield m'
         | .err e => step [Ins.callNotional] m = .err e)
     | none => False) := by
  have hf := frame_callNotional size price hov
  obtain ⟨hok, hstep⟩ := hf
  have hs := hstep m t hpc hstk
  simp only [frameFor, hstk, CallFrame.run, hok, hs, hpc, List.cons_append, List.append_nil]

set_option linter.unusedSimpArgs false in
theorem frameFor_callPriceChecked (p ts ma now : UInt64) (m : M) (t : List Operand)
    (hpc : m.pc = 0) (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hstk : m.stack = .clockRef :: .feedRef :: t) :
    (match frameFor .callPriceChecked m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callPriceChecked] m = .yield m'
         | .err e => step [Ins.callPriceChecked] m = .err e)
     | none => False) := by
  have h := frame_callPriceChecked p ts ma now
  obtain ⟨h0, hstale, hfresh⟩ := h
  have hget0 : m.feed.getD 0 0 = p := by simp [hfeed]
  have hget1 : m.feed.getD 1 0 = ts := by simp [hfeed]
  have hget2 : m.feed.getD 2 0 = ma := by simp [hfeed]
  have hfr : frameFor .callPriceChecked m =
      some { callee := priceCheckedProgram, fuel := 46, entry := priceCheckedInit p ts ma now, returnTo := fun _ r => some { m with stack := r.stack ++ t, pc := m.pc + 1 } } := by
    simp only [frameFor, hstk, hget0, hget1, hget2, hnow]
  by_cases hp0 : p = 0
  · have hexec := h0 hp0
    have hp0dec : decide (p = 0) = true := decide_eq_true hp0
    rw [hfr]
    simp only [CallFrame.run, hexec, step, List.getElem?_cons_zero, hstk, hfeed, hnow, hpc,
      List.getD_cons_zero, List.getD_cons_succ, eq_self_iff_true, hp0dec, decide_true,
      Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
  · by_cases hOK : priceCheckedOK p ts ma now
    · have hfreshOK := hfresh hOK
      rcases hfreshOK with ⟨r, hr, hrst, hrpc⟩
      rw [hfr]
      have hOK' : p ≠ 0 ∧ ts ≤ now ∧ now - ts ≤ ma := hOK
      have hdec : decide (ts ≤ now ∧ now - ts ≤ ma) = true :=
        decide_eq_true ⟨hOK'.2.1, hOK'.2.2⟩
      have hp0F : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp0
      simp only [CallFrame.run, hr, hrst, step, List.getElem?_cons_zero, hstk, hfeed, hnow,
        hpc, hget0, hget1, hget2, hp0F, hdec, decide_false, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    · have hst := hstale hp0 hOK
      rw [hfr]
      have hdecF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := by
        apply decide_eq_false_iff_not.mpr
        intro hc
        exact hOK ⟨hp0, hc.1, hc.2⟩
      have hp0F : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp0
      simp only [CallFrame.run, hst, step, List.getElem?_cons_zero, hstk, hfeed, hnow, hpc,
        hget0, hget1, hget2, hp0F, hdecF, decide_false, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ,
        Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem frameFor_callAccrue (s : MarketState) (price now : UInt64)
    (hterm : ∃ r, exec accrueProgram 90 (accrueInit s price now) = .ok r)
    (m : M) (t : List Operand)
    (hpc : m.pc = 0) (hmkt : m.mkt = s)
    (hstk : m.stack = .u64 now :: .u64 price :: .marketRef :: t) :
    (match frameFor .callAccrue m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callAccrue] m = .yield m'
         | .err e => step [Ins.callAccrue] m = .err e)
     | none => False) := by
  have h := frame_callAccrue s price now
  have hfr : frameFor .callAccrue m =
      some { callee := accrueProgram, fuel := 90, entry := accrueInit s price now, returnTo := fun _ r => some { m with stack := t, mkt := r.mkt, pc := m.pc + 1 } } := by
    simp only [frameFor, hstk, hmkt]
  cases hm : accrueModel s price now with
  | ok s' =>
    rw [hm] at h
    rcases h hterm with ⟨r, hr, hr_mkt, hr_pc⟩
    rw [hfr]
    simp only [CallFrame.run, hr, hr_mkt, hmkt, step, List.getElem?_cons_zero, hstk, hm,
      hpc, ite_true]
  | error e =>
    rw [hm] at h
    rw [hfr]
    simp only [CallFrame.run, h, hmkt, step, List.getElem?_cons_zero, hstk, hm, hpc]

set_option linter.unusedSimpArgs false in
theorem frameFor_callSettleClose (s : MarketState) (a : AccountState) (price : UInt64)
    (m : M) (t : List Operand) (hpc : m.pc = 0) (hmkt : m.mkt = s) (hacct : m.acct = a)
    (hstk : m.stack = .ctxRef :: .u64 price :: .addr :: .marketRef :: t) :
    (match frameFor .callSettleClose m with
     | some f => (match f.run with
         | .ok m' => step [Ins.callSettleClose] m = .yield m'
         | .err e => step [Ins.callSettleClose] m = .err e)
     | none => False) := by
  have h := frame_callSettleClose s a price
  have hfr : frameFor .callSettleClose m =
      some { callee := settleCloseProgram, fuel := 246, entry := scEntry s a true price, returnTo := fun _ r => some { m with stack := r.stack ++ t, mkt := r.mkt, acct := r.acct, pc := m.pc + 1 } } := by
    simp only [frameFor, hstk, hmkt, hacct]
  cases hm : settleCloseModel s a price with
  | ok pair =>
    rcases pair with ⟨mkt', pay⟩
    rw [hm] at h
    rcases h with ⟨r, hr, hrpc, hrstk, hrmkt, hracct⟩
    rw [hfr]
    simp only [CallFrame.run, hr, hrstk, hrmkt, hracct, hmkt, hacct, hm, step,
      List.getElem?_cons_zero, hstk, hpc, List.cons_append, List.nil_append, Nat.reduceAdd]
  | error e =>
    rw [hm] at h
    rw [hfr]
    simp only [CallFrame.run, h, hmkt, hacct, hm, step, List.getElem?_cons_zero, hstk, hpc]

end Spec
