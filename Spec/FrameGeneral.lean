import Spec.CallFrames

/-!
# Generalized call frames at arbitrary code positions

`Spec.CallFrames` proves the call-frame equivalences `frameFor_call*` for the
single-instruction programs `[Ins.callX]` at `pc = 0`.  The market programs call
these instructions at arbitrary `pc` inside a larger `code : List Ins`.  This
file restates each equivalence for an arbitrary program and an arbitrary caller
state, assuming only that the instruction at `m.pc` is the relevant local call.

The extraction of the callee result is unchanged (`Spec.FrameMath`,
`Spec.FramePriceAccrue`, `Spec.FrameSettle`); only the caller-side `step` is
evaluated at the actual program position.  `frameFor_at_covers` records all
nine covered local calls and their theorem names.
-/

namespace Spec
open Kit

/- `callPnl` frame at an arbitrary program position. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callPnl_at (size entry price : UInt64) (isLong : Bool)
    (hov : ∀ d : UInt64, U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 d)) (U128.ofU64 size) = U128.ofU64 d)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callPnl)
    (hstk : m.stack = .bool isLong :: .u64 price :: .u64 entry :: .u64 size :: t) :
    (match frameFor .callPnl m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have hf := frame_callPnl size entry price isLong hov
  cases hres : exec pnlProgram 44 (pnlInit size entry price isLong) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, _, _⟩ := hf
    simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hst,
      List.cons_append, List.nil_append]
  | err e =>
    rw [hres] at hf
    exact hf.elim

/- `callEquity` frame at an arbitrary program position. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callEquity_at (coll size entry price owed : UInt64) (isLong : Bool)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callEquity)
    (hstk : m.stack = .u64 owed :: .u64 price :: .bool isLong :: .u64 entry :: .u64 size :: .u64 coll :: t) :
    (match frameFor .callEquity m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have hf := frame_callEquity coll size entry price owed isLong
  cases hres : exec equityProgram 38 (equityInit coll size entry price owed isLong) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, _, _⟩ := hf
    simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hst,
      List.cons_append, List.nil_append]
  | err e =>
    rw [hres] at hf
    exact hf.elim

/- `callFundingRate` frame at an arbitrary program position. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callFundingRate_at (long short fb : UInt64)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callFundingRate)
    (hstk : m.stack = .u64 fb :: .u64 short :: .u64 long :: t) :
    (match frameFor .callFundingRate m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have hf := frame_callFundingRate long short fb
  cases hres : exec fundingRateProgram 39 (fundingRateInit long short fb) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, _, _⟩ := hf
    simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hst,
      List.cons_append, List.nil_append]
  | err e =>
    rw [hres] at hf
    exact hf.elim

/- `callFundingOwed` frame at an arbitrary program position, unconditional:
the summary arm now mirrors the callee's `Mul` overflow check. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callFundingOwed_at (size : UInt64) (acc entry : U128)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callFundingOwed)
    (hstk : m.stack = .u128 entry :: .u128 acc :: .u64 size :: t) :
    (match frameFor .callFundingOwed m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have hf := frame_callFundingOwed size acc entry
  cases hres : exec fundingOwedProgram 40 (owedInit size acc entry) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hst, _, _⟩ := hf
    by_cases hmul : fundingOwedSafe size acc entry
    · have hstep := fundingOwedStep_eq_ok_of_safe hmul
      simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hst, hstep,
        List.cons_append, List.nil_append]
    · have hszU : U128.ofU64 size ≠ 0 := fun hz => hmul (Or.inl hz)
      have hfail : U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size) ≠
          U128.sub acc entry := fun hd => hmul (Or.inr hd)
      have hsz : size ≠ 0 := fun hz => hszU (by rw [hz]; exact U128.ofU64_zero)
      have hgt : ¬ acc ≤ entry := by
        intro hle
        apply hfail
        have hzero : U128.sub acc entry = 0 := U128.sub_eq_zero_of_le hle
        rw [hzero, U128.mul_zero]
        apply Fin.ext
        simp [U128.div]
      have hoverr := fundingOwed_exec_overflow size acc entry hgt hsz hfail
      rw [hoverr] at hres
      cases hres
  | err e =>
    rw [hres] at hf
    obtain ⟨he, hszU, hfail, _⟩ := hf
    subst he
    have hstep := fundingOwedStep_eq_err hszU hfail
    simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hstep]

/- `callFundingDelta` frame at an arbitrary program position, unconditional. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callFundingDelta_at (price rate elapsed : UInt64)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callFundingDelta)
    (hstk : m.stack = .u64 elapsed :: .u64 rate :: .u64 price :: t) :
    (match frameFor .callFundingDelta m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have hf := frame_callFundingDelta price rate elapsed
  cases hres : exec fundingDeltaProgram 13 (callArgs [price, rate, elapsed]) with
  | ok r =>
    rw [hres] at hf
    obtain ⟨hr, hstep⟩ := hf
    subst hr
    by_cases hmul : fundingDeltaSafe price rate elapsed
    · have hst := fundingDeltaStep_eq_ok_of_safe hmul
      simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hst,
        List.cons_append, List.nil_append]
    · have hpz : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 :=
        fun hz => hmul (Or.inl hz)
      have hfail : U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate))
            (U128.ofU64 elapsed)) (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) ≠
          U128.ofU64 elapsed := fun hd => hmul (Or.inr hd)
      have h1 : U128.ofU64 price ≠ 0 →
          U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) =
            U128.ofU64 rate := by
        intro hp
        have hp' : price ≠ 0 := fun hz => hp (by rw [hz]; exact U128.ofU64_zero)
        exact U128.div_mul_ofU64_of_ne hp'
      have hoverr := fundingDelta_exec_overflow price rate elapsed h1 ⟨hpz, hfail⟩
      rw [hoverr] at hres
      cases hres
  | err e =>
    rw [hres] at hf
    obtain ⟨he, hpz, hfail, _⟩ := hf
    subst he
    have hstep := fundingDeltaStep_eq_err hpz hfail
    simp only [step, hlook, frameFor, hstk, CallFrame.run, hres, hstep]

/- `callNotional` frame at an arbitrary program position. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callNotional_at (size price : UInt64)
    (hov : size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofU64 size) = U128.ofU64 price)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callNotional)
    (hstk : m.stack = .u64 price :: .u64 size :: t) :
    (match frameFor .callNotional m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have hf := frame_callNotional size price hov
  obtain ⟨hok, _⟩ := hf
  simp only [step, hlook, frameFor, hstk, CallFrame.run, hok,
    List.cons_append, List.nil_append]

/- `callPriceChecked` frame at an arbitrary program position. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callPriceChecked_at (p ts ma now : UInt64)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callPriceChecked)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hstk : m.stack = .clockRef :: .feedRef :: t) :
    (match frameFor .callPriceChecked m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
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
    simp only [CallFrame.run, hexec, step, hlook, hstk, hfeed, hnow,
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
      simp only [CallFrame.run, hr, hrst, step, hlook, hstk, hfeed, hnow,
        hget0, hget1, hget2, hp0F, hdec, decide_false, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    · have hst := hstale hp0 hOK
      rw [hfr]
      have hdecF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := by
        apply decide_eq_false_iff_not.mpr
        intro hc
        exact hOK ⟨hp0, hc.1, hc.2⟩
      have hp0F : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp0
      simp only [CallFrame.run, hst, step, hlook, hstk, hfeed, hnow,
        hget0, hget1, hget2, hp0F, hdecF, decide_false, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ,
        Nat.reduceAdd]

/- `callAccrue` frame at an arbitrary program position.  As in
`frameFor_callAccrue`, the normal-termination side is conditional on the callee
returning `.ok`. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callAccrue_at (s : MarketState) (price now : UInt64)
    (hterm : ∃ r, exec accrueProgram 90 (accrueInit s price now) = .ok r)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callAccrue) (hmkt : m.mkt = s)
    (hstk : m.stack = .u64 now :: .u64 price :: .marketRef :: t) :
    (match frameFor .callAccrue m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have h := frame_callAccrue s price now
  have hfr : frameFor .callAccrue m =
      some { callee := accrueProgram, fuel := 90, entry := accrueInit s price now, returnTo := fun _ r => some { m with stack := t, mkt := r.mkt, pc := m.pc + 1 } } := by
    simp only [frameFor, hstk, hmkt]
  cases hm : accrueModel s price now with
  | ok s' =>
    rw [hm] at h
    rcases h hterm with ⟨r, hr, hr_mkt, _⟩
    rw [hfr]
    simp only [CallFrame.run, hr, hr_mkt, hmkt, step, hlook, hstk, hm, ite_true]
  | error e =>
    rw [hm] at h
    rw [hfr]
    simp only [CallFrame.run, h, hmkt, step, hlook, hstk, hm]

/- `callSettleClose` frame at an arbitrary program position. -/
set_option linter.unusedSimpArgs false in
theorem frameFor_callSettleClose_at (s : MarketState) (a : AccountState) (price : UInt64)
    (code : List Ins) (m : M) (t : List Operand)
    (hlook : code[m.pc]? = some .callSettleClose)
    (hmkt : m.mkt = s) (hacct : m.acct = a)
    (hstk : m.stack = .ctxRef :: .u64 price :: .addr :: .marketRef :: t) :
    (match frameFor .callSettleClose m with
     | some f => (match f.run with
         | .ok m' => step code m = .yield m'
         | .err e => step code m = .err e)
     | none => False) := by
  have h := frame_callSettleClose s a price
  have hfr : frameFor .callSettleClose m =
      some { callee := settleCloseProgram, fuel := 246, entry := scEntry s a true price, returnTo := fun _ r => some { m with stack := r.stack ++ t, mkt := r.mkt, acct := r.acct, pc := m.pc + 1 } } := by
    simp only [frameFor, hstk, hmkt, hacct]
  cases hm : settleCloseModel s a price with
  | ok pair =>
    rcases pair with ⟨mkt', pay⟩
    rw [hm] at h
    rcases h with ⟨r, hr, _, hrstk, hrmkt, hracct⟩
    rw [hfr]
    simp only [CallFrame.run, hr, hrstk, hrmkt, hracct, hmkt, hacct, hm, step, hlook, hstk,
      List.cons_append, List.nil_append, Nat.reduceAdd]
  | error e =>
    rw [hm] at h
    rw [hfr]
    simp only [CallFrame.run, h, hmkt, hacct, hm, step, hlook, hstk]

/- The nine local calls covered by the generalized frame theorems. -/
def frameFor_at_instructions : List Ins :=
  [.callPnl, .callEquity, .callFundingRate, .callFundingOwed, .callFundingDelta,
   .callNotional, .callPriceChecked, .callAccrue, .callSettleClose]

/- The corresponding theorem names, in the same order. -/
def frameFor_at_theoremNames : List String :=
  ["frameFor_callPnl_at", "frameFor_callEquity_at", "frameFor_callFundingRate_at",
   "frameFor_callFundingOwed_at", "frameFor_callFundingDelta_at", "frameFor_callNotional_at",
   "frameFor_callPriceChecked_at", "frameFor_callAccrue_at", "frameFor_callSettleClose_at"]

/- All nine local calls have an arbitrary-position frame theorem. -/
theorem frameFor_at_covers :
    frameFor_at_instructions.length = 9 ∧
    frameFor_at_theoremNames.length = 9 ∧
    frameFor_at_instructions.Nodup ∧
    frameFor_at_theoremNames.Nodup := by
  decide

end Spec
