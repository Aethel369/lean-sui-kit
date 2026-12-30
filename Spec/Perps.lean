import Spec.MoveVM

/-!
# `perps::market`: bytecode-level refinement, layer 1

The two pure `u128` functions of the module as the compiler emits them (sui 1.86.1):

* `notional_of(size, price)` — 8 instructions:
  `MoveLoc 0; CastU128; MoveLoc 1; CastU128; Mul; LdConst(u128, 1000000); Div; Ret`;
* `funding_delta(price, rate_bps, elapsed)` — 13 instructions:
  `MoveLoc 0; CastU128; MoveLoc 1; CastU128; Mul; MoveLoc 2; CastU128; Mul; LdConst 10000; LdConst 3600000; Mul;
  Div; Ret`.

`notional_exec` and `fundingDelta_exec` run them on the machine of `Spec.MoveVM` for every argument, with the one
run-time possibility the VM has: a `u128` multiplication that does not fit aborts (`arithmeticOverflow`); the
division is checked to be by a non-zero constant (`U128.ofNat 1000000`, `10000 * 3600000`).
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000

theorem notional_exec (size price : UInt64)
    (hov : size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofU64 size) = U128.ofU64 price) :
    exec notionalProgram 8 (callArgs [size, price]) =
      .ok { pc := 7, locals := [.uninit, .uninit],
            stack := [.u128 (U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price))
              (U128.ofNat 1000000))], obj := [] } := by
  have hden : (U128.ofNat 1000000) ≠ 0 := U128.ofNat_ne_zero (n := 1000000) (by decide)
  by_cases h0 : size = 0
  · subst h0
    have hz : U128.ofU64 0 = 0 := U128.ofU64_zero
    simp (config := { maxSteps := 4000000 }) only [exec, notionalProgram, callArgs, step, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hz, U128.zero_mul, ite_true, Nat.reduceAdd, hden, ite_false]
  · have hne : U128.ofU64 size ≠ 0 := fun hc => h0 ((U128.ofU64_eq_zero_iff size).mp hc)
    have hd := hov h0
    simp (config := { maxSteps := 4000000 }) only [exec, notionalProgram, callArgs, step, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hne, ite_false, hd, ite_true, Nat.reduceAdd, hden]

theorem fundingDelta_exec (price rate elapsed : UInt64)
    (h1 : U128.ofU64 price ≠ 0 →
      U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) = U128.ofU64 rate)
    (h2 : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 →
      U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed) :
    exec fundingDeltaProgram 13 (callArgs [price, rate, elapsed]) =
      .ok { pc := 12, locals := [.uninit, .uninit, .uninit],
            stack := [.u128 (U128.div
              (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
              (U128.mul (U128.ofNat 10000) (U128.ofNat 3600000)))], obj := [] } := by
  have h10 : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  have hden : U128.mul (U128.ofNat 10000) (U128.ofNat 3600000) ≠ 0 := by decide
  have hdd : U128.div (U128.mul (U128.ofNat 10000) (U128.ofNat 3600000)) (U128.ofNat 10000)
      = U128.ofNat 3600000 := by decide
  by_cases hp : U128.ofU64 price = 0
  · rw [hp, U128.zero_mul]
    simp (config := { maxSteps := 4000000 }) only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_zero,
      List.set_cons_succ, hp, ite_true, U128.zero_mul, h10, hden, hdd, ite_false, Nat.reduceAdd]
  · have hA := h1 hp
    by_cases ha : U128.mul (U128.ofU64 price) (U128.ofU64 rate) = 0
    · have hA' : U128.div 0 (U128.ofU64 price) = U128.ofU64 rate := by rw [ha] at hA; exact hA
      simp (config := { maxSteps := 4000000 }) only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hp, ite_false, ha, hA', ite_true, U128.zero_mul, h10, hden, hdd, Nat.reduceAdd]
    · have hB := h2 ha
      simp (config := { maxSteps := 4000000 }) only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hp, ite_false, hA, ite_true, ha, hB, h10, hden, hdd, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
/-- When the second `funding_delta` product wraps modulo `2^128`, the program
aborts in the second `Mul` arm with `arithmeticOverflow`. -/
theorem fundingDelta_exec_overflow (price rate elapsed : UInt64)
    (hf1 : U128.ofU64 price ≠ 0 →
      U128.div (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 price) = U128.ofU64 rate)
    (hf2 : U128.mul (U128.ofU64 price) (U128.ofU64 rate) ≠ 0 ∧
      U128.div
        (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
        (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) ≠ U128.ofU64 elapsed) :
    exec fundingDeltaProgram 13 (callArgs [price, rate, elapsed]) = .err .arithmeticOverflow := by
  have h10 : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  have ha := hf2.1
  have hB := hf2.2
  have hp : U128.ofU64 price ≠ 0 := by
    intro hp0
    apply ha
    rw [hp0, U128.zero_mul]
  have hA := hf1 hp
  have hBF : (U128.div
      (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
      (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) = U128.ofU64 elapsed) = False :=
    eq_false hB
  simp (config := { maxSteps := 4000000 }) only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hp, ite_false, hA, ite_true, ha, hBF, Nat.reduceAdd]

/-- The bytecode result of `notional_of`, read as a `Nat`, is `size * price / 1000000` whenever the product fits
in 128 bits (the condition under which `Mul` does not abort). -/
theorem notional_val_eq (size price : UInt64) (h : size.toNat * price.toNat < 2 ^ 128) :
    (U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofNat 1000000)).val
      = size.toNat * price.toNat / 1000000 := by
  rw [U128.div_val_eq]
  have hm : (U128.mul (U128.ofU64 size) (U128.ofU64 price)).val = size.toNat * price.toNat := by
    rw [← U128.ofU64_val size, ← U128.ofU64_val price]
    apply U128.mul_val_eq_of_fits
    simpa using h
  have hd : (U128.ofNat 1000000).val = 1000000 := by
    simp (config := { maxSteps := 4000000 }) only [U128.ofNat_val]
  rw [hm, hd]

/-- `perps::market::funding_owed_of(size : u64, acc : u128, entry : u128) : u64`, 40 instructions. -/
def fundingOwedProgram : List Ins :=
  [.copyLoc 1, .copyLoc 2, .le, .brFalse 7,
   .ldTrue, .stLoc 3, .branch 11,
   .copyLoc 0, .ldU64 0, .eq, .stLoc 3,
   .moveLoc 3, .brFalse 16,
   .ldU64 0, .stLoc 5, .branch 38,
   .moveLoc 0, .castU128, .moveLoc 1, .moveLoc 2, .sub, .mul,
   .ldConst128 (U128.ofNat 1000000), .div, .stLoc 6,
   .copyLoc 6, .ldConst128 (U128.ofNat 18446744073709551615), .gt, .brFalse 33,
   .ldConst128 (U128.ofNat 18446744073709551615), .castU64, .stLoc 4, .branch 36,
   .moveLoc 6, .castU64, .stLoc 4,
   .moveLoc 4, .stLoc 5,
   .moveLoc 5, .ret]

/-- The entry state of `funding_owed_of`: its three parameters and the four locals the compiler allocated. -/
def owedInit (size : UInt64) (acc entry : U128) : M :=
  { pc := 0, locals := [.u64 size, .u128 acc, .u128 entry, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [] }

set_option linter.unusedSimpArgs false in
theorem fundingOwed_exec (size : UInt64) (acc entry : U128)
    (hov : U128.ofU64 size ≠ 0 → U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry))
      (U128.ofU64 size) = U128.sub acc entry) :
    match exec fundingOwedProgram 40 (owedInit size acc entry) with
    | .ok m => m.stack = [.u64 (fundingOwedResult size acc entry)] ∧ m.pc = 39
    | .err _ => False := by
  unfold fundingOwedResult
  have h10 : U128.ofNat 1000000 ≠ 0 := U128.ofNat_ne_zero (n := 1000000) (by decide)
  by_cases h1 : acc ≤ entry
  · rw [ite_eq_left (Or.inl h1)]
    have hb : decide (acc ≤ entry) = true := decide_eq_true h1
    simp (config := { maxSteps := 4000000 }) only [exec, fundingOwedProgram, owedInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hb, decide_true, Bool.not_true, ite_false, ite_true,
      Nat.reduceAdd]
    exact ⟨rfl, rfl⟩
  · have hb : decide (acc ≤ entry) = false := decide_eq_false_iff_not.mpr h1
    by_cases h2 : size = 0
    · subst h2
      rw [ite_eq_left (Or.inr rfl)]
      simp (config := { maxSteps := 4000000 }) only [exec, fundingOwedProgram, owedInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ, hb, decide_false, Bool.not_false, ite_false, ite_true,
        Nat.reduceAdd, decide_true]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by simp [h1, h2])]
      have hsz : (size == 0) = false := by
        cases hh : (size == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp hh) h2
      have hsubF : U128.subOverflow acc entry = false := U128.subOverflow_eq_false_of_not_le h1
      have hne : U128.ofU64 size ≠ 0 := fun hc => h2 ((U128.ofU64_eq_zero_iff size).mp hc)
      have hmul : U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofU64 size)
          = U128.sub acc entry := hov hne
      by_cases h3 : U128.ofNat 18446744073709551615 < fundingOwedCore size acc entry
      · rw [ite_eq_left h3]
        have hgt : decide (U128.ofNat 18446744073709551615 < fundingOwedCore size acc entry) = true :=
          decide_eq_true h3
        unfold fundingOwedCore at hgt
        simp (config := { maxSteps := 4000000 }) only [exec, fundingOwedProgram, owedInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hb, decide_false, hsz,
          decide_true, hsubF, hne, hmul, fundingOwedCore, h10, hgt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          Nat.reduceAdd]
        simp
      · rw [ite_eq_right h3]
        have hgt : decide (U128.ofNat 18446744073709551615 < fundingOwedCore size acc entry) = false :=
          decide_eq_false_iff_not.mpr h3
        unfold fundingOwedCore at hgt
        simp (config := { maxSteps := 4000000 }) only [exec, fundingOwedProgram, owedInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hb, decide_false, hsz,
          decide_true, hsubF, hne, hmul, fundingOwedCore, h10, hgt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          Nat.reduceAdd]
        exact ⟨trivial, trivial⟩

set_option linter.unusedSimpArgs false in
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

/-- `perps::market::pnl_of(size : u64, entry : u64, mark : u64, is_long : bool) : u64`, 44 instructions. -/
def pnlProgram : List Ins :=
  [.moveLoc 3, .brFalse 7,
   .moveLoc 2, .moveLoc 1, .stLoc 5, .stLoc 4, .branch 11,
   .moveLoc 1, .moveLoc 2, .stLoc 5, .stLoc 4,
   .moveLoc 4, .moveLoc 5, .stLoc 9, .stLoc 8,
   .copyLoc 8, .copyLoc 9, .le, .brFalse 22,
   .ldTrue, .stLoc 6, .branch 26,
   .copyLoc 0, .ldU64 0, .eq, .stLoc 6,
   .moveLoc 6, .brFalse 31,
   .ldU64 0, .stLoc 7, .branch 42,
   .moveLoc 0, .castU128, .moveLoc 8, .moveLoc 9, .sub, .castU128, .mul,
   .ldConst128 (U128.ofNat 1000000), .div, .castU64, .stLoc 7,
   .moveLoc 7, .ret]

/-- The entry state of `pnl_of`: its four parameters and the six locals the compiler allocated. -/
def pnlInit (size entry mark : UInt64) (isLong : Bool) : M :=
  { pc := 0,
    locals := [.u64 size, .u64 entry, .u64 mark, .bool isLong, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit],
    stack := [], obj := [] }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem pnl_exec (size entry mark : UInt64) (isLong : Bool)
    (hov : ∀ d : UInt64, U128.ofU64 size ≠ 0 →
      U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 d)) (U128.ofU64 size) = U128.ofU64 d) :
    match exec pnlProgram 44 (pnlInit size entry mark isLong) with
    | .ok m => m.stack = [.u64 (pnlResult size entry mark isLong)] ∧ m.pc = 43
    | .err _ => False := by
  have h10 : U128.ofNat 1000000 ≠ 0 := U128.ofNat_ne_zero (n := 1000000) (by decide)
  have hbeq : ∀ (b : UInt64), b = 0 → (b == 0) = true := by
    intro b h; simp [h]
  have hbne : ∀ (b : UInt64), b ≠ 0 → (b == 0) = false := by
    intro b h
    cases hh : (b == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) h
  have hne0 : ∀ (b : UInt64), b ≠ 0 → U128.ofU64 b ≠ 0 := by
    intro b hc hz
    exact hc ((U128.ofU64_eq_zero_iff b).mp hz)
  cases isLong with
  | true =>
    simp (config := { maxSteps := 4000000 }) only [pnlResult]
    by_cases h1 : mark ≤ entry
    · have h1t : (mark ≤ entry) = True := eq_true h1
      have hb : decide (mark ≤ entry) = true := decide_eq_true h1
      simp (config := { maxSteps := 4000000 }) only [exec, pnlProgram, pnlInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ, h1t, true_or, ite_true, hb, decide_true, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
      simp
    · have hb : decide (mark ≤ entry) = false := decide_eq_false_iff_not.mpr h1
      have h1f : (mark ≤ entry) = False := eq_false h1
      have hnlt : ¬ (mark < entry) := by
        intro hc
        rw [UInt64.lt_iff_toNat_lt] at hc
        exact h1 (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt hc)
      by_cases h2 : size = 0
      · have h2t : (size = 0) = True := eq_true h2
        have hin : (size == 0) = true := hbeq size h2
        simp (config := { maxSteps := 4000000 }) only [exec, pnlProgram, pnlInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, h1f, false_or, h2t, ite_true, hb, hin, decide_true,
          decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
        simp
      · have h2f : (size = 0) = False := eq_false h2
        have hsz : (size == 0) = false := hbne size h2
        have hne : U128.ofU64 size ≠ 0 := hne0 size h2
        have hmul : U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 (mark - entry)))
            (U128.ofU64 size) = U128.ofU64 (mark - entry) := hov (mark - entry) hne
        simp (config := { maxSteps := 4000000 }) only [exec, pnlProgram, pnlInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, h1f, h2f, false_or, or_false, ite_false, hb, hsz,
          hnlt, hne, hmul, pnlCore, h10, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ite_true, Nat.reduceAdd]
        simp
  | false =>
    simp (config := { maxSteps := 4000000 }) only [pnlResult]
    by_cases h1 : entry ≤ mark
    · have h1t : (entry ≤ mark) = True := eq_true h1
      have hb : decide (entry ≤ mark) = true := decide_eq_true h1
      simp (config := { maxSteps := 4000000 }) only [exec, pnlProgram, pnlInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ, h1t, true_or, ite_true, hb, decide_true, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
      simp
    · have hb : decide (entry ≤ mark) = false := decide_eq_false_iff_not.mpr h1
      have h1f : (entry ≤ mark) = False := eq_false h1
      have hnlt : ¬ (entry < mark) := by
        intro hc
        rw [UInt64.lt_iff_toNat_lt] at hc
        exact h1 (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt hc)
      by_cases h2 : size = 0
      · have h2t : (size = 0) = True := eq_true h2
        have hin : (size == 0) = true := hbeq size h2
        simp (config := { maxSteps := 4000000 }) only [exec, pnlProgram, pnlInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, h1f, false_or, h2t, ite_true, hb, hin, decide_true,
          decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
        simp
      · have h2f : (size = 0) = False := eq_false h2
        have hsz : (size == 0) = false := hbne size h2
        have hne : U128.ofU64 size ≠ 0 := hne0 size h2
        have hmul : U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 (entry - mark)))
            (U128.ofU64 size) = U128.ofU64 (entry - mark) := hov (entry - mark) hne
        simp (config := { maxSteps := 4000000 }) only [exec, pnlProgram, pnlInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, h1f, h2f, false_or, or_false, ite_false, hb, hsz,
          hnlt, hne, hmul, pnlCore, h10, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ite_true, Nat.reduceAdd]
        simp

/-- `perps::market::funding_rate_bps(long_size, short_size, funding_bps) : u64`, 39 instructions. -/
def fundingRateProgram : List Ins :=
  [.copyLoc 0, .castU128, .copyLoc 1, .castU128, .add, .stLoc 6,
   .copyLoc 6, .ldU128 0, .eq, .brFalse 13,
   .ldU64 0, .stLoc 4, .branch 37,
   .copyLoc 0, .copyLoc 1, .gt, .brFalse 22,
   .moveLoc 0, .moveLoc 1, .sub, .stLoc 3, .branch 26,
   .moveLoc 1, .moveLoc 0, .sub, .stLoc 3,
   .moveLoc 3, .stLoc 5,
   .moveLoc 2, .castU128, .moveLoc 5, .castU128, .mul,
   .moveLoc 6, .div, .castU64, .stLoc 4,
   .moveLoc 4, .ret]

def fundingRateInit (long short fb : UInt64) : M :=
  { pc := 0, locals := [.u64 long, .u64 short, .u64 fb, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [] }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem fundingRate_exec (long short fb : UInt64) :
    match exec fundingRateProgram 39 (fundingRateInit long short fb) with
    | .ok m => m.stack = [.u64 (fundingRateResult long short fb)] ∧ m.pc = 38
    | .err _ => False := by
  have haddov : U128.addOverflow (U128.ofU64 long) (U128.ofU64 short) = false :=
    U128.addOverflow_ofU64 long short
  unfold fundingRateResult
  by_cases ht : fundingRateTotal long short = 0
  · have hP : U128.add (U128.ofU64 long) (U128.ofU64 short) = 0 := by
      unfold fundingRateTotal at ht; exact ht
    have hPt : (U128.add (U128.ofU64 long) (U128.ofU64 short) = 0) = True := eq_true hP
    have htb : decide (U128.add (U128.ofU64 long) (U128.ofU64 short) = 0) = true := decide_eq_true hP
    rw [ite_eq_left ht]
    simp (config := { maxSteps := 4000000 }) only [exec, fundingRateProgram, fundingRateInit, step, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, fundingRateTotal, haddov,
      hPt, htb, decide_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
      Nat.reduceAdd]
    simp
  · rw [ite_eq_right ht]
    have hPn : ¬ (U128.add (U128.ofU64 long) (U128.ofU64 short) = 0) := by
      unfold fundingRateTotal at ht; exact ht
    have hPnf : (U128.add (U128.ofU64 long) (U128.ofU64 short) = 0) = False := eq_false hPn
    have htb : decide (U128.add (U128.ofU64 long) (U128.ofU64 short) = 0) = false :=
      decide_eq_false_iff_not.mpr hPn
    by_cases hsk : short < long
    · have hsb : decide (short < long) = true := decide_eq_true hsk
      have hskT : (short < long) = True := eq_true hsk
      have hsub : ¬ (long < short) := fun hc => Nat.lt_asymm hc hsk
      have hsubE : (long < short) = False := eq_false hsub
      by_cases hfb : U128.ofU64 fb = 0
      · have hfbT : (U128.ofU64 fb = 0) = True := eq_true hfb
        simp (config := { maxSteps := 4000000 }) only [exec, fundingRateProgram, fundingRateInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, fundingRateTotal,
          fundingRateSkew, fundingRateRatio, haddov, hPnf, htb, hskT, hsb, hsubE, hfbT, hfb,
          U128.zero_mul, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
        simp
      · have hfbF : (U128.ofU64 fb = 0) = False := eq_false hfb
        have hfbne : fb ≠ 0 := fun h => hfb ((U128.ofU64_eq_zero_iff fb).mpr h)
        have hmul : U128.div (U128.mul (U128.ofU64 fb) (U128.ofU64 (long - short)))
            (U128.ofU64 fb) = U128.ofU64 (long - short) := U128.div_mul_ofU64_of_ne hfbne
        simp (config := { maxSteps := 4000000 }) only [exec, fundingRateProgram, fundingRateInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, fundingRateTotal,
          fundingRateSkew, fundingRateRatio, haddov, hPnf, htb, hskT, hsb, hsubE, hfbF, hPn, hmul,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
          ite_true, Nat.reduceAdd]
        simp
    · have hsb : decide (short < long) = false := decide_eq_false_iff_not.mpr hsk
      have hskF : (short < long) = False := eq_false hsk
      by_cases hfb : U128.ofU64 fb = 0
      · have hfbT : (U128.ofU64 fb = 0) = True := eq_true hfb
        simp (config := { maxSteps := 4000000 }) only [exec, fundingRateProgram, fundingRateInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, fundingRateTotal,
          fundingRateSkew, fundingRateRatio, haddov, hPnf, htb, hskF, hsb, hsk, hfbT, hfb,
          U128.zero_mul, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
        simp
      · have hfbF : (U128.ofU64 fb = 0) = False := eq_false hfb
        have hfbne : fb ≠ 0 := fun h => hfb ((U128.ofU64_eq_zero_iff fb).mpr h)
        have hmul : U128.div (U128.mul (U128.ofU64 fb) (U128.ofU64 (short - long)))
            (U128.ofU64 fb) = U128.ofU64 (short - long) := U128.div_mul_ofU64_of_ne hfbne
        simp (config := { maxSteps := 4000000 }) only [exec, fundingRateProgram, fundingRateInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, fundingRateTotal,
          fundingRateSkew, fundingRateRatio, haddov, hPnf, htb, hskF, hsb, hsk, hfbF, hPn, hmul,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
          ite_true, Nat.reduceAdd]
        simp

/-- `perps::market::equity_of(collateral, size, entry_price, is_long, price, funding_owed) : u64`, 38 instructions
(two `Call pnl_of`, the `u128` sums `gross`/`debit`, the `Le` branch and `Sub`/`CastU64`). -/
def equityProgram : List Ins :=
  [.copyLoc 1, .copyLoc 2, .copyLoc 4, .copyLoc 3, .callPnl, .stLoc 8,
   .moveLoc 1, .moveLoc 4, .moveLoc 2, .moveLoc 3, .callPnl, .stLoc 10,
   .moveLoc 0, .castU128, .moveLoc 8, .castU128, .add, .stLoc 9,
   .moveLoc 10, .castU128, .moveLoc 5, .castU128, .add, .stLoc 7,
   .copyLoc 9, .copyLoc 7, .le, .brFalse 31,
   .ldU64 0, .stLoc 6, .branch 36,
   .moveLoc 9, .moveLoc 7, .sub, .castU64, .stLoc 6,
   .moveLoc 6, .ret]

def equityInit (coll size entry price owed : UInt64) (isLong : Bool) : M :=
  { pc := 0,
    locals := [.u64 coll, .u64 size, .u64 entry, .bool isLong, .u64 price, .u64 owed, .uninit, .uninit,
      .uninit, .uninit, .uninit],
    stack := [], obj := [] }


set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem equity_exec (coll size entry price owed : UInt64) (isLong : Bool) :
    match exec equityProgram 38 (equityInit coll size entry price owed isLong) with
    | .ok m => m.stack = [.u64 (equityModel coll size entry price owed isLong)] ∧ m.pc = 37
    | .err _ => False := by
  have hov1 : U128.addOverflow (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong)) = false :=
    U128.addOverflow_ofU64 coll (pnlResult size entry price isLong)
  have hov2 : U128.addOverflow (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed) = false :=
    U128.addOverflow_ofU64 (pnlResult size price entry isLong) owed
  unfold equityModel
  by_cases hle : U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong))
      ≤ U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)
  · have hleT : (U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong))
        ≤ U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)) = True := eq_true hle
    have hloc : decide (U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong))
        ≤ U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)) = true :=
      decide_eq_true hle
    simp (config := { maxSteps := 4000000 }) only [exec, equityProgram, equityInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hov1, hov2, hleT, hloc, decide_true, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
    simp
  · have hleF : (U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong))
        ≤ U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)) = False := eq_false hle
    have hloc : decide (U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong))
        ≤ U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)) = false :=
      decide_eq_false_iff_not.mpr hle
    have hsubF : U128.subOverflow (U128.add (U128.ofU64 coll)
          (U128.ofU64 (pnlResult size entry price isLong)))
        (U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)) = false :=
      U128.subOverflow_eq_false_of_not_le hle
    have hsubT : (U128.subOverflow (U128.add (U128.ofU64 coll)
          (U128.ofU64 (pnlResult size entry price isLong)))
        (U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed)) = true) = False := by
      rw [hsubF]
      exact Bool.false_eq_true
    simp (config := { maxSteps := 4000000 }) only [exec, equityProgram, equityInit, step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hov1, hov2, hleF, hloc, hsubF, hsubT, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
    simp

/-! ## Layer 2: references, `FreezeRef` and the clock (`price_checked`, 46 instructions) -/

/-- `0 < x` from `x ≠ 0`, for `u64`. -/
theorem u64_pos_of_ne_zero {x : UInt64} (h : x ≠ 0) : (0 : UInt64) < x := by
  rw [UInt64.lt_iff_toNat_lt]
  exact Nat.pos_of_ne_zero (fun hz => h (UInt64.toNat_inj.mp (by simpa using hz)))

/-- `x ≠ 0` from `0 < x`, for `u64`. -/
theorem u64_ne_zero_of_pos {x : UInt64} (h : (0 : UInt64) < x) : x ≠ 0 := by
  intro hc
  rw [hc] at h
  exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp h)

/-- `perps::market::price_checked(feed: &PriceFeed, clock: &Clock) : u64`, 46 instructions:
`ImmBorrowField` + `ReadRef` on the feed (price, ts_ms, max_age_ms), `Call clock::timestamp_ms`, `Gt`/`Ge`/`Sub`/`Le`
and the aborts 3 (`EBadPrice`) and 2 (`EStalePrice`). -/
def priceCheckedProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 0, .readRef, .ldU64 0, .gt, .brFalse 7,
   .branch 13,
   .moveLoc 0, .pop, .moveLoc 1, .pop, .ldU64 3, .abort 3,
   .moveLoc 1, .callTsMs, .stLoc 3,
   .copyLoc 3, .copyLoc 0, .immBorrowField 1, .readRef, .ge, .brFalse 33,
   .moveLoc 3, .copyLoc 0, .immBorrowField 1, .readRef, .sub,
   .copyLoc 0, .immBorrowField 2, .readRef, .le, .stLoc 2, .branch 35,
   .ldFalse, .stLoc 2,
   .moveLoc 2, .brFalse 38,
   .branch 42,
   .moveLoc 0, .pop, .ldU64 2, .abort 2,
   .moveLoc 0, .immBorrowField 0, .readRef, .ret]

/-- The entry state of `price_checked`: the feed reference (its three `u64` fields: price, ts_ms, max_age_ms), the
clock reference (holding `now`) and the two locals the compiler allocated (`%#1 : bool`, `now : u64`). -/
def priceCheckedInit (price ts maxAge now : UInt64) : M :=
  { pc := 0, locals := [.feedRef, .clockRef, .uninit, .uninit], stack := [],
    obj := [], feed := [price, ts, maxAge], now := now }

/-- What `price_checked` checks: a positive price, and a timestamp that is neither in the future nor too old. -/
def priceCheckedOK (price ts maxAge now : UInt64) : Prop :=
  price ≠ 0 ∧ ts ≤ now ∧ now - ts ≤ maxAge

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem priceChecked_exec (price ts maxAge now : UInt64) :
    match exec priceCheckedProgram 46 (priceCheckedInit price ts maxAge now) with
    | .ok m => m.stack = [.u64 price] ∧ m.pc = 45 ∧ priceCheckedOK price ts maxAge now
    | .err e =>
        (price = 0 ∧ e = .moveAbort 3) ∨
        (price ≠ 0 ∧ (¬ ts ≤ now ∨ ¬ (now - ts ≤ maxAge)) ∧ e = .moveAbort 2) := by
  by_cases hp : price = 0
  · have hgF : decide ((0 : UInt64) < price) = false := by
      rw [decide_eq_false_iff_not, hp]
      intro hpos
      exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hpos)
    simp (config := { maxSteps := 4000000 }) only [exec, priceCheckedProgram, priceCheckedInit, step, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hgF, decide_false, decide_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
    exact Or.inl ⟨hp, trivial⟩
  · have hpg : decide ((0 : UInt64) < price) = true := decide_eq_true (u64_pos_of_ne_zero hp)
    by_cases hs : ts ≤ now
    · have hsb : decide (ts ≤ now) = true := decide_eq_true hs
      have hsN : ts.toNat ≤ now.toNat := UInt64.le_iff_toNat_le.mp hs
      have hsubE : (now < ts) = False :=
        eq_false (fun hc => Nat.not_lt.mpr hsN (UInt64.lt_iff_toNat_lt.mp hc))
      by_cases hm : now - ts ≤ maxAge
      · have hmb : decide (now - ts ≤ maxAge) = true := decide_eq_true hm
        simp (config := { maxSteps := 4000000 }) only [exec, priceCheckedProgram, priceCheckedInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpg, hsb, hmb, hsubE,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
          ite_true, Nat.reduceAdd]
        unfold priceCheckedOK
        exact ⟨trivial, trivial, hp, hs, hm⟩
      · have hmb : decide (now - ts ≤ maxAge) = false := decide_eq_false_iff_not.mpr hm
        simp (config := { maxSteps := 4000000 }) only [exec, priceCheckedProgram, priceCheckedInit, step, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpg, hsb, hmb, hsubE,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
          ite_true, Nat.reduceAdd]
        exact Or.inr ⟨hp, Or.inr hm, trivial⟩
    · have hsb : decide (ts ≤ now) = false := decide_eq_false_iff_not.mpr hs
      simp (config := { maxSteps := 4000000 }) only [exec, priceCheckedProgram, priceCheckedInit, step, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpg, hsb, decide_true,
        decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
        Nat.reduceAdd]
      exact Or.inr ⟨hp, Or.inl hs, trivial⟩

/-! ## Layer 2 (cont.): the `Market` reference — `accrue` (90 instructions) -/

/-- `0 < b - a` from `a < b`, for `u64`: the `elapsed` subtraction of `accrue` never underflows in this branch. -/
theorem u64_sub_pos {a b : UInt64} (h : a < b) : (0 : UInt64) < b - a := by
  rw [UInt64.lt_iff_toNat_lt]
  have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))
  rw [UInt64.toNat_sub_of_le b a hle]
  exact Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp h)

/-- `perps::market::accrue(market: &mut Market, price: u64, now: u64)`, 90 instructions: the `Market` field
reads/writes through `ImmBorrowField`/`MutBorrowField` (`last_funding_ms` → 3, `long_size` → 0, `short_size` → 1,
`funding_bps` → 2, `funding_long` → 4, `funding_short` → 5), `Call funding_rate_bps`, `Call funding_delta`, and the
`u64`/`u128` `Add`s of the funding accumulators. -/
def accrueProgram : List Ins :=
  [.copyLoc 2, .copyLoc 0, .immBorrowField 3, .readRef, .gt, .brFalse 13,
   .copyLoc 2, .copyLoc 0, .immBorrowField 3, .readRef, .sub, .stLoc 3, .branch 15,
   .ldU64 0, .stLoc 3,
   .moveLoc 3, .stLoc 5,
   .copyLoc 5, .ldU64 0, .gt, .brFalse 87,
   .copyLoc 0, .immBorrowField 0, .readRef, .castU128,
   .copyLoc 0, .immBorrowField 1, .readRef, .castU128, .add,
   .ldU128 0, .gt, .brFalse 82,
   .copyLoc 0, .immBorrowField 0, .readRef,
   .copyLoc 0, .immBorrowField 1, .readRef,
   .copyLoc 0, .immBorrowField 2, .readRef,
   .callFundingRate, .stLoc 6,
   .moveLoc 1, .moveLoc 6, .moveLoc 5, .callFundingDelta, .stLoc 4,
   .copyLoc 0, .immBorrowField 0, .readRef,
   .copyLoc 0, .immBorrowField 1, .readRef, .gt, .brFalse 66,
   .copyLoc 0, .immBorrowField 4, .readRef, .moveLoc 4, .add,
   .copyLoc 0, .mutBorrowField 4, .writeRef, .branch 82,
   .copyLoc 0, .immBorrowField 1, .readRef,
   .copyLoc 0, .immBorrowField 0, .readRef, .gt, .brFalse 82,
   .copyLoc 0, .immBorrowField 5, .readRef, .moveLoc 4, .add,
   .copyLoc 0, .mutBorrowField 5, .writeRef,
   .moveLoc 2, .moveLoc 0, .mutBorrowField 3, .writeRef, .branch 89,
   .moveLoc 0, .pop,
   .ret]

def accrueInit (s : MarketState) (price now : UInt64) : M :=
  { pc := 0, locals := [.marketRef, .u64 price, .u64 now, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
theorem accrue_exec (s : MarketState) (price now : UInt64) :
    match accrueModel s price now with
    | .ok s' => ∀ m, exec accrueProgram 90 (accrueInit s price now) = .ok m → m.mkt = s' ∧ m.pc = 89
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
            intro m hm
            injection hm with hm'
            subst hm'
            exact ⟨rfl, rfl⟩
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
              intro m hm
              injection hm with hm'
              subst hm'
              exact ⟨rfl, rfl⟩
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
            intro m hm
            injection hm with hm'
            subst hm'
            exact ⟨rfl, rfl⟩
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
      intro m hm
      injection hm with hm'
      subst hm'
      exact ⟨rfl, rfl⟩
  · have hel0 : accrueElapsed s now = 0 := by
      unfold accrueElapsed; rw [ite_eq_right hlt]
    have hnpos : ¬ (0 < accrueElapsed s now) := by
      rw [hel0]; intro h; exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp h)
    have hltb : decide (s.lastFundingMs < now) = false := decide_eq_false_iff_not.mpr hlt
    rw [ite_eq_right hnpos]
    simp (config := { maxSteps := 4000000 }) only [exec, accrueProgram, accrueInit, step, MarketState.read, MarketState.write, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hltb, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd]
    intro m hm
    injection hm with hm'
    subst hm'
    exact ⟨rfl, rfl⟩

/-- The first 31 instructions of `perps::market::settle_close` (the two guards `accounts.contains(who)` →
`ENoAccount` = 5 and `rec.size > 0` → `ENoPosition` = 13), plus a `ret` sentinel at pc 31 where the guarded body
starts. Locals: 0 `market`, 1 `who` (address), 2 `price`, 3 `ctx`, 18 `rec : Account`; the rest uninitialised. -/
def settleGuardProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 6, .copyLoc 1, .tableContains, .brFalse 6, .branch 12,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 5, .abort 5,
   .copyLoc 0, .immBorrowField 6, .copyLoc 1, .tableBorrow, .readRef, .stLoc 18,
   .immBorrowLoc 18, .immBorrowField 0, .readRef, .ldU64 0, .gt, .brFalse 25,
   .branch 31,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 13, .abort 13,
   .ret]

def settleGuardInit (s : MarketState) (a : AccountState) (present : Bool) (price : UInt64) : M :=
  { pc := 0,
    locals := [.marketRef, .addr, .u64 price, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [], mkt := s, acct := a, acctPresent := present }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem settleGuard_exec (s : MarketState) (a : AccountState) (present : Bool) (price : UInt64) :
    (present = false → exec settleGuardProgram 32 (settleGuardInit s a present price) = .err (.moveAbort 5)) ∧
    (present = true → a.size = 0 →
      exec settleGuardProgram 32 (settleGuardInit s a present price) = .err (.moveAbort 13)) ∧
    (present = true → 0 < a.size →
      ∀ m, exec settleGuardProgram 32 (settleGuardInit s a present price) = .ok m →
        m.pc = 31 ∧ m.stack = [] ∧ m.mkt = s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    subst hp
    simp (config := { maxSteps := 4000000 }) only [exec, settleGuardProgram, settleGuardInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  · intro hp hs
    subst hp
    have hgb : decide ((0 : UInt64) < a.size) = false := by rw [hs]; rfl
    simp (config := { maxSteps := 4000000 }) only [exec, settleGuardProgram, settleGuardInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      AccountState.read, hgb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      Nat.reduceAdd]
  · intro hp hs m hm
    subst hp
    have hgb : decide ((0 : UInt64) < a.size) = true := decide_eq_true hs
    simp (config := { maxSteps := 4000000 }) only [exec, settleGuardProgram, settleGuardInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      AccountState.read, hgb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      Nat.reduceAdd] at hm ⊢
    injection hm with hm'
    subst hm'
    exact ⟨rfl, rfl, rfl⟩

/-- `settle_close` instructions 31–78 on top of the guard prefix: `acc_now` (`is_long` branch over
`Market.funding_long`/`funding_short`), `owed = funding_owed_of(size, acc_now, funding_entry)`,
`gain = pnl_of(size, entry_price, price, is_long)`, `loss = pnl_of(size, price, entry_price, is_long)`. Entry pc 31,
exit pc 79 (a `ret` sentinel). -/
def settleCalcProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 6, .copyLoc 1, .tableContains, .brFalse 6, .branch 12,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 5, .abort 5,
   .copyLoc 0, .immBorrowField 6, .copyLoc 1, .tableBorrow, .readRef, .stLoc 18,
   .immBorrowLoc 18, .immBorrowField 0, .readRef, .ldU64 0, .gt, .brFalse 25,
   .branch 31,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 13, .abort 13,
   .immBorrowLoc 18, .immBorrowField 1, .readRef, .brFalse 40,
   .copyLoc 0, .immBorrowField 4, .readRef, .stLoc 4, .branch 44,
   .copyLoc 0, .immBorrowField 5, .readRef, .stLoc 4,
   .moveLoc 4, .stLoc 8,
   .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .moveLoc 8,
   .immBorrowLoc 18, .immBorrowField 3, .readRef,
   .callFundingOwed, .stLoc 15,
   .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .immBorrowLoc 18, .immBorrowField 2, .readRef,
   .copyLoc 2,
   .immBorrowLoc 18, .immBorrowField 1, .readRef,
   .callPnl, .stLoc 12,
   .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .copyLoc 2,
   .immBorrowLoc 18, .immBorrowField 2, .readRef,
   .immBorrowLoc 18, .immBorrowField 1, .readRef,
   .callPnl, .stLoc 13,
   .ret]

/-- Entry state of the computation block: the locals of `settleGuardInit` with `rec : Account` (local 18) already
read out of the table, `pc = 31`. -/
def settleCalcInit (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  { pc := 31,
    locals := [.marketRef, .addr, .u64 price, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .acctVal, .uninit],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem settleCalc_exec (s : MarketState) (a : AccountState) (price : UInt64)
    (hsafe : fundingOwedSafe a.size (settleAccNow s a) a.fundingEntry) :
    match exec settleCalcProgram 60 (settleCalcInit s a price) with
    | .ok m => m.pc = 79 ∧ m.stack = [] ∧
        m.locals[15]? = some (.u64 (fundingOwedResult a.size (settleAccNow s a) a.fundingEntry)) ∧
        m.locals[12]? = some (.u64 (pnlResult a.size a.entryPrice price a.isLong)) ∧
        m.locals[13]? = some (.u64 (pnlResult a.size price a.entryPrice a.isLong))
    | .err _ => False := by
  unfold settleAccNow at hsafe ⊢
  cases ha : a.isLong
  · simp only [ha, Bool.false_eq_true, ite_false] at hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hsafe
    simp (config := { maxSteps := 4000000 }) only [exec, settleCalcProgram, settleCalcInit, step,
      MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ha, ite_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, Option.some.injEq, Nat.reduceAdd, hstep]
    simp
  · simp only [ha, ite_true] at hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hsafe
    simp (config := { maxSteps := 4000000 }) only [exec, settleCalcProgram, settleCalcInit, step,
      MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ha, ite_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, Option.some.injEq, Nat.reduceAdd, hstep]
    simp

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem settleCalc_exec_overflow (s : MarketState) (a : AccountState) (price : UInt64)
    (hnot : ¬ fundingOwedSafe a.size (settleAccNow s a) a.fundingEntry) :
    exec settleCalcProgram 60 (settleCalcInit s a price) = .err .arithmeticOverflow := by
  unfold settleAccNow at hnot
  cases ha : a.isLong
  · simp only [ha, Bool.false_eq_true, ite_false] at hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnot
    simp (config := { maxSteps := 4000000 }) only [exec, settleCalcProgram, settleCalcInit, step,
      MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ha, ite_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, Nat.reduceAdd, hstep]
  · simp only [ha, ite_true] at hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnot
    simp (config := { maxSteps := 4000000 }) only [exec, settleCalcProgram, settleCalcInit, step,
      MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ha, ite_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, Nat.reduceAdd, hstep]

/-! ## `Balance<SUI>` conservation over the machine -/

/-- `MutBorrowField Market.vault; ReadRef; balance::split`: the vault loses `amt`, the new balance has `amt`. -/
def splitVaultProg : List Ins := [.balSplitField 7, .ret]

/-- `balance::join` of a `Balance` into `Market.vault`. -/
def joinVaultProg : List Ins := [.balJoinField 7, .ret]

set_option linter.unusedSimpArgs false in
theorem splitVault_conserves (s : MarketState) (amt : UInt64) :
    (amt ≤ s.vault →
      ∀ m, exec splitVaultProg 2
          { pc := 0, locals := [], stack := [.u64 amt, .marketField 7], obj := [], mkt := s } = .ok m →
        m.stack = [.bal amt] ∧ m.mkt.vault = s.vault - amt ∧ m.mkt.liquidity = s.liquidity ∧
        m.mkt.vault.toNat + amt.toNat = s.vault.toNat) ∧
    (¬ (amt ≤ s.vault) →
      exec splitVaultProg 2
          { pc := 0, locals := [], stack := [.u64 amt, .marketField 7], obj := [], mkt := s } =
        .err (.moveAbort 0x2000b)) := by
  refine ⟨?_, ?_⟩
  · intro h m hm
    have hle : amt.toNat ≤ s.vault.toNat := UInt64.le_iff_toNat_le.mp h
    have hT : (amt ≤ s.vault) = True := eq_true h
    simp (config := { maxSteps := 4000000 }) only [exec, splitVaultProg, step, List.getElem?_cons_zero, List.getElem?_cons_succ, MarketState.balOf,
      MarketState.setBal, hT, decide_true, ite_true, ite_false, Nat.reduceAdd] at hm ⊢
    injection hm with hm'
    subst hm'
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [UInt64.toNat_sub_of_le s.vault amt h]
    exact Nat.sub_add_cancel hle
  · intro h
    have hF : (amt ≤ s.vault) = False := eq_false h
    simp (config := { maxSteps := 4000000 }) only [exec, splitVaultProg, step, List.getElem?_cons_zero, List.getElem?_cons_succ, MarketState.balOf,
      MarketState.setBal, hF, decide_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem joinVault_conserves (s : MarketState) (amt : UInt64)
    (hno : ¬ (s.vault + amt < s.vault)) :
    ∀ m, exec joinVaultProg 2
        { pc := 0, locals := [], stack := [.bal amt, .marketField 7], obj := [], mkt := s } = .ok m →
      m.stack = [.u64 (s.vault + amt)] ∧ m.mkt.vault = s.vault + amt ∧ m.mkt.liquidity = s.liquidity := by
  intro m hm
  have hnoF : (s.vault + amt < s.vault) = False := eq_false hno
  simp (config := { maxSteps := 4000000 }) only [exec, joinVaultProg, step, List.getElem?_cons_zero, List.getElem?_cons_succ, MarketState.balOf,
    MarketState.setBal, hnoF, decide_true, ite_true, ite_false, Nat.reduceAdd] at hm ⊢
  injection hm with hm'
  subst hm'
  exact ⟨rfl, rfl, rfl⟩

/-- `settle_close` instructions 79–99: `notional_of(size, price)`, the fee `notional * open_fee_bps / 10000` as
`u64` (local 10), then `settle = market.vault.split(rec.collateral)` (local 19, a `Balance<SUI>`). Prefix 0–78;
entry pc 79, exit pc 100 (a `ret` sentinel). -/
def settleFeeProgram : List Ins :=
  [.copyLoc 0, .immBorrowField 6, .copyLoc 1, .tableContains, .brFalse 6, .branch 12,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 5, .abort 5,
   .copyLoc 0, .immBorrowField 6, .copyLoc 1, .tableBorrow, .readRef, .stLoc 18,
   .immBorrowLoc 18, .immBorrowField 0, .readRef, .ldU64 0, .gt, .brFalse 25,
   .branch 31,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 13, .abort 13,
   .immBorrowLoc 18, .immBorrowField 1, .readRef, .brFalse 40,
   .copyLoc 0, .immBorrowField 4, .readRef, .stLoc 4, .branch 44,
   .copyLoc 0, .immBorrowField 5, .readRef, .stLoc 4,
   .moveLoc 4, .stLoc 8,
   .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .moveLoc 8,
   .immBorrowLoc 18, .immBorrowField 3, .readRef,
   .callFundingOwed, .stLoc 15,
   .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .immBorrowLoc 18, .immBorrowField 2, .readRef,
   .copyLoc 2,
   .immBorrowLoc 18, .immBorrowField 1, .readRef,
   .callPnl, .stLoc 12,
   .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .copyLoc 2,
   .immBorrowLoc 18, .immBorrowField 2, .readRef,
   .immBorrowLoc 18, .immBorrowField 1, .readRef,
   .callPnl, .stLoc 13,
   .immBorrowLoc 18, .immBorrowField 0, .readRef, .moveLoc 2, .callNotional,
   .copyLoc 0, .immBorrowField 9, .readRef, .castU128, .mul, .ldConst128 (U128.ofNat 10000), .div,
   .castU64, .stLoc 10,
   .copyLoc 0, .mutBorrowField 7, .immBorrowLoc 18, .immBorrowField 4, .readRef, .balSplitField 7, .stLoc 19,
   .ret]

def settleFeeInit (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  { pc := 79,
    locals := [.marketRef, .addr, .u64 price, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .acctVal, .uninit],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem settleFee_exec (s : MarketState) (a : AccountState) (price : UInt64)
    (hcoll : a.collateral ≤ s.vault)
    (hmul : notionalResult a.size price ≠ 0 →
      U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) = U128.ofU64 s.openFeeBps) :
    match exec settleFeeProgram 25 (settleFeeInit s a price) with
    | .ok m => m.pc = 100 ∧ m.stack = [] ∧
        m.locals[10]? = some (.u64 (U128.div
          (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
          (U128.ofNat 10000)).toU64) ∧
        m.locals[19]? = some (.bal a.collateral) ∧
        m.mkt.vault = s.vault - a.collateral ∧
        m.mkt.vault.toNat + a.collateral.toNat = s.vault.toNat
    | .err _ => False := by
  have hT : (a.collateral ≤ s.vault) = True := eq_true hcoll
  have h10 : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  have h10F : (U128.ofNat 10000 = 0) = False := eq_false h10
  have hle : a.collateral.toNat ≤ s.vault.toNat := UInt64.le_iff_toNat_le.mp hcoll
  by_cases hN : notionalResult a.size price = 0
  · have hNF : (notionalResult a.size price = 0) = True := eq_true hN
    simp (config := { maxSteps := 4000000 }) only [exec, settleFeeProgram, settleFeeInit, step,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hT, h10F, hNF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, U128.zero_mul, Nat.reduceAdd]
    refine ⟨trivial, trivial, ?_, trivial, trivial, ?_⟩
    · rw [hN, U128.zero_mul]
    · rw [UInt64.toNat_sub_of_le s.vault a.collateral hcoll]
      exact Nat.sub_add_cancel hle
  · have hNf : (notionalResult a.size price = 0) = False := eq_false hN
    have hM : (U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) = U128.ofU64 s.openFeeBps) = True := eq_true (hmul hN)
    simp (config := { maxSteps := 4000000 }) only [exec, settleFeeProgram, settleFeeInit, step,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hT, h10F, hNf, hM, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp
    rw [UInt64.toNat_sub_of_le s.vault a.collateral hcoll]
    exact Nat.sub_add_cancel hle

/-- `settle_close` instructions 100–123: the `gain > 0` block — `balance::value(liquidity) ≥ gain` else abort 8
(`EVaultInsolvent`), then `settle.join(liquidity.split(gain))`; falls to pc 124 in both the `gain = 0` skip and the
join path. Dummy `ret`s at 0–99 keep the absolute jump targets of the bytecode. -/
def settleGainProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .copyLoc 12, .ldU64 0, .gt, .brFalse 124,
   .copyLoc 0, .immBorrowField 8, .balValueField 8, .copyLoc 12, .ge, .brFalse 111,
   .branch 117,
   .moveLoc 0, .pop, .moveLoc 3, .pop, .ldU64 8, .abort 8,
   .mutBorrowLoc 19, .copyLoc 0, .mutBorrowField 8, .copyLoc 12, .balSplitField 8, .balJoin, .pop,
   .ret]

def settleGainInit (s : MarketState) (gain settleAmt : UInt64) : M :=
  { pc := 100,
    locals := [.marketRef, .uninit, .uninit, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .u64 gain, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .bal settleAmt],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem settleGain_exec (s : MarketState) (gain settleAmt : UInt64)
    (hno : ¬ (settleAmt + gain < settleAmt)) :
    match exec settleGainProgram 25 (settleGainInit s gain settleAmt) with
    | .ok m => m.pc = 124 ∧ m.stack = [] ∧
        ((gain = 0 ∧ m.mkt = s ∧ m.locals[19]? = some (.bal settleAmt)) ∨
         (0 < gain ∧ gain ≤ s.liquidity ∧ m.mkt.vault = s.vault ∧
          m.mkt.liquidity = s.liquidity - gain ∧
          m.locals[19]? = some (.bal (settleAmt + gain)) ∧
          m.mkt.liquidity.toNat + gain.toNat = s.liquidity.toNat))
    | .err e => 0 < gain ∧ s.liquidity < gain ∧ e = .moveAbort 8 := by
  have hnoF : (settleAmt + gain < settleAmt) = False := eq_false hno
  by_cases hg : gain = 0
  · have hgf : decide ((0 : UInt64) < gain) = false := by rw [hg]; rfl
    simp (config := { maxSteps := 4000000 }) only [exec, settleGainProgram, settleGainInit, step,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hgf, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, Nat.reduceAdd]
    refine ⟨trivial, trivial, Or.inl ⟨?_, trivial, trivial⟩⟩
    exact hg
  · have hpos : (0 : UInt64) < gain := u64_pos_of_ne_zero hg
    have hgb : decide ((0 : UInt64) < gain) = true := decide_eq_true hpos
    by_cases hle : gain ≤ s.liquidity
    · have hleb : decide (gain ≤ s.liquidity) = true := decide_eq_true hle
      have hlen : gain.toNat ≤ s.liquidity.toNat := UInt64.le_iff_toNat_le.mp hle
      have hleT : (gain ≤ s.liquidity) = True := eq_true hle
      simp (config := { maxSteps := 4000000 }) only [exec, settleGainProgram, settleGainInit, step,
        MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hgb, hleb, hleT, hnoF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Nat.reduceAdd]
      refine ⟨trivial, trivial, Or.inr ⟨hpos, trivial, trivial, trivial, trivial, ?_⟩⟩
      rw [UInt64.toNat_sub_of_le s.liquidity gain hle]
      exact Nat.sub_add_cancel hlen
    · have hleb : decide (gain ≤ s.liquidity) = false := decide_eq_false_iff_not.mpr hle
      have hgt : s.liquidity < gain := by
        rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at hle
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_le hle) (fun hEq => hle (Nat.le_of_eq hEq.symm))
      simp (config := { maxSteps := 4000000 }) only [exec, settleGainProgram, settleGainInit, step,
        MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hgb, hleb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Nat.reduceAdd]
      exact ⟨hpos, hgt, trivial⟩

/-- `settle_close` instructions 124–142: `debit = loss + owed` in `u128`, then `pay = min(settle.value(), debit)`:
if `debit > settle.value()` the `u64` `settle.value()` (local 5) is used, else `debit as u64` (`CastU64`). Exit pc 143. -/
def settlePayProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .moveLoc 13, .castU128, .moveLoc 15, .castU128, .add, .stLoc 9,
   .copyLoc 9, .immBorrowLoc 19, .balValue, .castU128, .gt, .brFalse 140,
   .immBorrowLoc 19, .balValue, .stLoc 5, .branch 143,
   .moveLoc 9, .castU64, .stLoc 5,
   .ret]

def settlePayInit (s : MarketState) (loss owed settleAmt : UInt64) : M :=
  { pc := 124,
    locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .u64 loss, .uninit, .u64 owed, .uninit, .uninit, .uninit, .bal settleAmt],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem settlePay_exec (s : MarketState) (loss owed settleAmt : UInt64) :
    match exec settlePayProgram 25 (settlePayInit s loss owed settleAmt) with
    | .ok m => m.pc = 143 ∧ m.stack = [] ∧ m.mkt = s ∧
        ((decide (U128.ofU64 settleAmt < U128.add (U128.ofU64 loss) (U128.ofU64 owed)) = true ∧
            m.locals[5]? = some (.u64 settleAmt) ∧
            m.locals[9]? = some (.u128 (U128.add (U128.ofU64 loss) (U128.ofU64 owed)))) ∨
         (decide (U128.ofU64 settleAmt < U128.add (U128.ofU64 loss) (U128.ofU64 owed)) = false ∧
            m.locals[5]? = some (.u64 (U128.add (U128.ofU64 loss) (U128.ofU64 owed)).toU64)))
    | .err _ => False := by
  have hov : U128.addOverflow (U128.ofU64 loss) (U128.ofU64 owed) = false :=
    U128.addOverflow_ofU64 loss owed
  cases hd : decide (U128.ofU64 settleAmt < U128.add (U128.ofU64 loss) (U128.ofU64 owed)) with
  | true =>
    simp (config := { maxSteps := 4000000 }) only [exec, settlePayProgram, settlePayInit, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hov, hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    exact ⟨trivial, trivial, trivial, Or.inl ⟨trivial, trivial, trivial⟩⟩
  | false =>
    simp (config := { maxSteps := 4000000 }) only [exec, settlePayProgram, settlePayInit, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hov, hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    exact ⟨trivial, trivial, trivial, Or.inr ⟨trivial, trivial⟩⟩

/-- `settle_close` instructions 156–168: `fee_eff = min(fee, settle.value())` into local 11 (that is local 6 then
local 11 of the bytecode). Exit pc 169. -/
def settleFeeEffProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .copyLoc 10, .immBorrowLoc 19, .balValue, .gt, .brFalse 165,
   .immBorrowLoc 19, .balValue, .stLoc 6, .branch 167,
   .moveLoc 10, .stLoc 6,
   .moveLoc 6, .stLoc 11,
   .ret]

def settleFeeEffInit (s : MarketState) (fee settleAmt : UInt64) : M :=
  { pc := 156,
    locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
      .u64 fee, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .bal settleAmt],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem settleFeeEff_exec (s : MarketState) (fee settleAmt : UInt64) :
    match exec settleFeeEffProgram 20 (settleFeeEffInit s fee settleAmt) with
    | .ok m => m.pc = 169 ∧ m.stack = [] ∧ m.mkt = s ∧
        ((decide (settleAmt < fee) = true ∧ m.locals[11]? = some (.u64 settleAmt) ∧
            m.locals[10]? = some (.u64 fee)) ∨
         (decide (settleAmt < fee) = false ∧ m.locals[11]? = some (.u64 fee) ∧
            m.locals[10]? = some .uninit))
    | .err _ => False := by
  cases hd : decide (settleAmt < fee) with
  | true =>
    simp (config := { maxSteps := 4000000 }) only [exec, settleFeeEffProgram, settleFeeEffInit, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    exact ⟨trivial, trivial, trivial, Or.inl ⟨trivial, trivial, trivial⟩⟩
  | false =>
    simp (config := { maxSteps := 4000000 }) only [exec, settleFeeEffProgram, settleFeeEffInit, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    exact ⟨trivial, trivial, trivial, Or.inr ⟨trivial, trivial, trivial⟩⟩

/-- `settle_close` instructions 143–155: `pay` into local 16, then if `pay > 0` the join
`liquidity.join(settle.split(pay))` (local 19 loses `pay`, `liquidity` gains `pay`). Exit pc 156 in both cases. -/
def settlePayJoinProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .moveLoc 5, .stLoc 16,
   .copyLoc 16, .ldU64 0, .gt, .brFalse 156,
   .copyLoc 0, .mutBorrowField 8, .mutBorrowLoc 19, .moveLoc 16, .balSplit, .balJoinField 8, .pop,
   .ret]

def settlePayJoinInit (s : MarketState) (pay settleAmt : UInt64) : M :=
  { pc := 143,
    locals := [.marketRef, .uninit, .uninit, .uninit, .uninit, .u64 pay, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .bal settleAmt],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem settlePayJoin_exec (s : MarketState) (pay settleAmt : UInt64)
    (hle : pay ≤ settleAmt) (hno : ¬ (s.liquidity + pay < s.liquidity)) :
    match exec settlePayJoinProgram 25 (settlePayJoinInit s pay settleAmt) with
    | .ok m => m.pc = 156 ∧ m.stack = [] ∧ m.mkt.vault = s.vault ∧
        ((decide ((0 : UInt64) < pay) = true ∧
            m.mkt.liquidity = s.liquidity + pay ∧
            m.locals[19]? = some (.bal (settleAmt - pay)) ∧
            m.locals[16]? = some .uninit) ∨
         (decide ((0 : UInt64) < pay) = false ∧ m.mkt = s ∧
            m.locals[16]? = some (.u64 pay) ∧ m.locals[19]? = some (.bal settleAmt)))
    | .err _ => False := by
  have hleT : (pay ≤ settleAmt) = True := eq_true hle
  have hnoF : (s.liquidity + pay < s.liquidity) = False := eq_false hno
  cases hd : decide ((0 : UInt64) < pay) with
  | true =>
    simp (config := { maxSteps := 4000000 }) only [exec, settlePayJoinProgram, settlePayJoinInit, step,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hd, hleT, hnoF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    exact ⟨trivial, trivial, trivial, Or.inl ⟨trivial, trivial, trivial, trivial⟩⟩
  | false =>
    simp (config := { maxSteps := 4000000 }) only [exec, settlePayJoinProgram, settlePayJoinInit, step,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hd, hleT, hnoF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    exact ⟨trivial, trivial, trivial, Or.inr ⟨trivial, trivial, trivial, trivial⟩⟩

/-- `settle_close` instructions 169–204: if `fee_eff > 0`, `insurance.join(settle.split(fee_eff))` (field 10), then
the `is_long` branch subtracting the position `size` from `Market.long_size` (0) or `Market.short_size` (1). Exit
`pc = 205`. -/
def settleCloseStepProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .copyLoc 11, .ldU64 0, .gt, .brFalse 180,
   .copyLoc 0, .mutBorrowField 10, .mutBorrowLoc 19, .moveLoc 11, .balSplit, .balJoinField 10, .pop,
   .immBorrowLoc 18, .immBorrowField 1, .readRef, .brFalse 195,
   .copyLoc 0, .immBorrowField 0, .readRef, .immBorrowLoc 18, .immBorrowField 0, .readRef, .sub,
   .copyLoc 0, .mutBorrowField 0, .writeRef, .branch 205,
   .copyLoc 0, .immBorrowField 1, .readRef, .immBorrowLoc 18, .immBorrowField 0, .readRef, .sub,
   .copyLoc 0, .mutBorrowField 1, .writeRef,
   .ret]

def settleCloseStepInit (s : MarketState) (a : AccountState) (feeEff settleAmt : UInt64) : M :=
  { pc := 169,
    locals := [.marketRef, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .u64 feeEff, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .acctVal, .bal settleAmt],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem settleCloseStep_exec (s : MarketState) (a : AccountState) (feeEff settleAmt : UInt64)
    (hle : feeEff ≤ settleAmt) (hno : ¬ (s.insurance + feeEff < s.insurance))
    (hlt : ¬ (s.longSize < a.size)) (hst : ¬ (s.shortSize < a.size)) :
    match exec settleCloseStepProgram 45 (settleCloseStepInit s a feeEff settleAmt) with
    | .ok m => m.pc = 205 ∧ m.stack = [] ∧
        m.mkt.vault = s.vault ∧ m.mkt.liquidity = s.liquidity ∧
        m.mkt.insurance = (if decide ((0 : UInt64) < feeEff) then s.insurance + feeEff else s.insurance) ∧
        m.locals[19]? = some (.bal (if decide ((0 : UInt64) < feeEff) then settleAmt - feeEff else settleAmt)) ∧
        m.mkt.longSize = (if a.isLong then s.longSize - a.size else s.longSize) ∧
        m.mkt.shortSize = (if a.isLong then s.shortSize else s.shortSize - a.size)
    | .err _ => False := by
  have hleT : (feeEff ≤ settleAmt) = True := eq_true hle
  have hnoF : (s.insurance + feeEff < s.insurance) = False := eq_false hno
  have hltF : (s.longSize < a.size) = False := eq_false hlt
  have hstF : (s.shortSize < a.size) = False := eq_false hst
  cases hfee : decide ((0 : UInt64) < feeEff) with
  | true =>
    cases ha : a.isLong with
    | true =>
      simp (config := { maxSteps := 6000000 }) only [exec, settleCloseStepProgram, settleCloseStepInit, step,
        MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hfee, ha, hleT, hnoF, hltF, hstF, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })
    | false =>
      simp (config := { maxSteps := 6000000 }) only [exec, settleCloseStepProgram, settleCloseStepInit, step,
        MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hfee, ha, hleT, hnoF, hltF, hstF, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })
  | false =>
    cases ha : a.isLong with
    | true =>
      simp (config := { maxSteps := 6000000 }) only [exec, settleCloseStepProgram, settleCloseStepInit, step,
        MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hfee, ha, hleT, hnoF, hltF, hstF, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })
    | false =>
      simp (config := { maxSteps := 6000000 }) only [exec, settleCloseStepProgram, settleCloseStepInit, step,
        MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hfee, ha, hleT, hnoF, hltF, hstF, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })

/-- `settle_close` instructions 205–245: `table::borrow_mut` of the caller's `Account` (local 7), zeroing of
`size`/`entry_price`/`collateral`/`funding_entry`, `payout = settle.value()`, `coin::from_balance`, `object::id<Market>`,
`Pack Closed` + `event::emit<Closed>` and the return of the coin. End at 245 (`Ret`). -/
def settleCloseFinishProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .copyLoc 0, .mutBorrowField 6, .copyLoc 1, .tableBorrow, .stLoc 7,
   .ldU64 0, .copyLoc 7, .mutBorrowField 0, .writeRef,
   .ldU64 0, .copyLoc 7, .mutBorrowField 2, .writeRef,
   .ldU64 0, .copyLoc 7, .mutBorrowField 4, .writeRef,
   .ldU128 0, .moveLoc 7, .mutBorrowField 3, .writeRef,
   .immBorrowLoc 19, .balValue, .stLoc 17,
   .moveLoc 19, .moveLoc 3, .coinFromBalance, .stLoc 14,
   .moveLoc 0, .freezeRef, .objectIdMarket,
   .moveLoc 1, .immBorrowLoc 18, .immBorrowField 0, .readRef,
   .moveLoc 12, .moveLoc 17, .packClosed, .emitClosed,
   .moveLoc 14, .ret]

def settleCloseFinishInit (s : MarketState) (a : AccountState) (gain settleAmt : UInt64) : M :=
  { pc := 205,
    locals := [.marketRef, .addr, .uninit, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .u64 gain, .uninit, .uninit, .uninit, .uninit, .uninit, .acctVal, .bal settleAmt],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem settleCloseFinish_exec (s : MarketState) (a : AccountState) (gain settleAmt : UInt64) :
    match exec settleCloseFinishProgram 60 (settleCloseFinishInit s a gain settleAmt) with
    | .ok m => m.pc = 245 ∧ m.stack = [.coin settleAmt] ∧ m.mkt = s ∧
        m.acct = { a with size := 0, entryPrice := 0, collateral := 0, fundingEntry := 0 } ∧
        m.locals[14]? = some .uninit ∧ m.locals[19]? = some .uninit ∧
        m.locals[17]? = some .uninit ∧ m.locals[7]? = some .uninit ∧
        m.locals[12]? = some .uninit ∧ m.locals[1]? = some .uninit ∧
        m.locals[3]? = some .uninit ∧ m.locals[0]? = some .uninit
    | .err _ => False := by
  simp (config := { maxSteps := 6000000 }) only [exec, settleCloseFinishProgram, settleCloseFinishInit, step,
    MarketState.read, MarketState.write, AccountState.read, AccountState.write,
    MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    Nat.reduceAdd]
  simp

/-- `withdraw` instructions 0–14: the `amount > 0` guard (`Gt` on `amount` vs 0, `BrFalse 5`, `Branch 15`,
`Abort 1`). Exit `pc = 15` when `0 < amount`. -/
def withdrawGuardProgram : List Ins :=
  [.copyLoc 2, .ldU64 0, .gt, .brFalse 5, .branch 15,
   .moveLoc 0, .pop, .moveLoc 1, .pop, .moveLoc 4, .pop, .moveLoc 3, .pop, .ldU64 1, .abort 1,
   .ret]

def withdrawGuardInit (s : MarketState) (amount : UInt64) : M :=
  { pc := 0,
    locals := [.marketRef, .feedRef, .u64 amount, .clockRef, .ctxRef],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem withdrawGuard_exec (s : MarketState) (amount : UInt64) :
    match exec withdrawGuardProgram 20 (withdrawGuardInit s amount) with
    | .ok m => decide ((0 : UInt64) < amount) = true ∧ m.pc = 15 ∧ m.stack = [] ∧ m.mkt = s
    | .err e => decide ((0 : UInt64) < amount) = false ∧ e = .moveAbort 1 := by
  cases hd : decide ((0 : UInt64) < amount) with
  | true =>
    simp (config := { maxSteps := 4000000 }) only [exec, withdrawGuardProgram, withdrawGuardInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp
  | false =>
    simp (config := { maxSteps := 4000000 }) only [exec, withdrawGuardProgram, withdrawGuardInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp

/-- `withdraw` instructions 15–39: `price_checked`, `accrue` (modeled as identity here), `tx_context::sender`,
`who` into local 17, `table::contains` and the no-account abort 5; exit `pc = 40`. -/
def withdrawGateProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .moveLoc 1, .copyLoc 3, .callPriceChecked, .stLoc 14,
   .copyLoc 0, .copyLoc 14, .moveLoc 3, .callTsMs, .callAccrue,
   .copyLoc 4, .freezeRef, .callSender, .stLoc 17,
   .copyLoc 0, .immBorrowField 6, .copyLoc 17, .tableContains,
   .brFalse 34, .branch 40,
   .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 5, .abort 5,
   .ret]

def withdrawGateInit (s : MarketState) (present : Bool) (p ts ma now : UInt64) : M :=
  { pc := 15,
    locals := [.marketRef, .feedRef, .uninit, .clockRef, .ctxRef, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [], mkt := s, feed := [p, ts, ma], now := now, acctPresent := present }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem withdrawGate_exec (s s' : MarketState) (present : Bool) (p ts ma now : UInt64)
    (hp : p ≠ 0) (hts : ts ≤ now) (hage : now - ts ≤ ma) (hacc : accrueModel s p now = .ok s') :
    match exec withdrawGateProgram 60 (withdrawGateInit s present p ts ma now) with
    | .ok m => present = true ∧ m.pc = 40 ∧ m.stack = [] ∧
        m.locals[14]? = some (.u64 p) ∧ m.locals[17]? = some .addr ∧ m.mkt = s'
    | .err e => present = false ∧ e = .moveAbort 5 := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfr : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true ⟨hts, hage⟩
  cases hpr : present with
  | true =>
    simp (config := { maxSteps := 4000000 }) only [exec, withdrawGateProgram, withdrawGateInit, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ, hpr, hpF, hfr, hacc, decide_true,
      decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp (config := { maxSteps := 4000000 })
  | false =>
    simp (config := { maxSteps := 4000000 }) only [exec, withdrawGateProgram, withdrawGateInit, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ, hpr, hpF, hfr, hacc, decide_true,
      decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp (config := { maxSteps := 4000000 })

/-- The cumulative funding accumulator `withdraw` picks for the account (local 11 or 16). -/
def withdrawAccNow (s : MarketState) (a : AccountState) : U128 :=
  if a.isLong then s.fundingLong else s.fundingShort

/-- `funding_owed_of(size, acc_now, funding_entry)` as `withdraw` computes it. -/
def withdrawOwed (s : MarketState) (a : AccountState) : UInt64 :=
  fundingOwedResult a.size (withdrawAccNow s a) a.fundingEntry

/-- `collateral - owed`: the free collateral `withdraw` checks the amount against. -/
def withdrawFree (s : MarketState) (a : AccountState) : UInt64 :=
  a.collateral - withdrawOwed s a

/-- `withdraw` instructions 40–97: `table::borrow` + `ReadRef` of the caller's `Account` (local 15), the funding
accumulators (locals 11/16), `acc_now` (local 8), `owed = funding_owed_of` (local 13), the `collateral < owed`
guard (`Abort 6` otherwise), `free = collateral - owed` (local 9) and the `amount ≤ free` test. Exits:
`pc = 104` when `amount ≤ free`, `pc = 98` otherwise. -/
def withdrawLedgerProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .copyLoc 0, .immBorrowField 6, .copyLoc 17, .tableBorrow, .readRef, .stLoc 15,
   .copyLoc 0, .immBorrowField 4, .readRef, .stLoc 11,
   .copyLoc 0, .immBorrowField 5, .readRef, .stLoc 16,
   .immBorrowLoc 15, .immBorrowField 1, .readRef, .brFalse 61,
   .copyLoc 11, .stLoc 5, .branch 63,
   .copyLoc 16, .stLoc 5,
   .moveLoc 5, .stLoc 8,
   .immBorrowLoc 15, .immBorrowField 0, .readRef,
   .moveLoc 8, .immBorrowLoc 15, .immBorrowField 3, .readRef, .callFundingOwed, .stLoc 13,
   .copyLoc 13, .immBorrowLoc 15, .immBorrowField 4, .readRef, .lt, .brFalse 81, .branch 87,
   .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 6, .abort 6,
   .immBorrowLoc 15, .immBorrowField 4, .readRef, .moveLoc 13, .sub, .stLoc 9,
   .copyLoc 2, .copyLoc 9, .le, .brFalse 98, .branch 104,
   .ret, .ret, .ret, .ret, .ret, .ret, .ret]

def withdrawLedgerInit (s : MarketState) (a : AccountState) (amount : UInt64) : M :=
  { pc := 40,
    locals := [.marketRef, .uninit, .u64 amount, .uninit, .ctxRef, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .addr],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem withdrawLedger_exec (s : MarketState) (a : AccountState) (amount : UInt64)
    (hgt : withdrawOwed s a < a.collateral)
    (hsafe : fundingOwedSafe a.size (withdrawAccNow s a) a.fundingEntry) :
    match exec withdrawLedgerProgram 70 (withdrawLedgerInit s a amount) with
    | .ok m => m.stack = [] ∧ m.mkt = s ∧ m.acct = a ∧
        m.locals[2]? = some (.u64 amount) ∧ m.locals[15]? = some .acctVal ∧
        m.locals[11]? = some (.u128 s.fundingLong) ∧ m.locals[16]? = some (.u128 s.fundingShort) ∧
        m.locals[9]? = some (.u64 (withdrawFree s a)) ∧
        m.locals[13]? = some .uninit ∧ m.locals[8]? = some .uninit ∧ m.locals[17]? = some .addr ∧
        ((decide (amount ≤ withdrawFree s a) = true ∧ m.pc = 104) ∨
         (decide (amount ≤ withdrawFree s a) = false ∧ m.pc = 98))
    | .err _ => False := by
  unfold withdrawOwed withdrawAccNow at hgt
  unfold withdrawAccNow at hsafe
  cases ha : a.isLong with
  | true =>
    have hg : fundingOwedResult a.size s.fundingLong a.fundingEntry < a.collateral := by simpa [ha] using hgt
    have hsafeL : fundingOwedSafe a.size s.fundingLong a.fundingEntry := by
      simpa [ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hsafeL
    have hgd : decide (fundingOwedResult a.size s.fundingLong a.fundingEntry < a.collateral) = true :=
      decide_eq_true hg
    have hltn : ¬ (a.collateral < fundingOwedResult a.size s.fundingLong a.fundingEntry) := by
      intro h
      rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.lt_iff_toNat_lt] at hg
      omega
    have hcn : ¬ (a.collateral ≤ fundingOwedResult a.size s.fundingLong a.fundingEntry) := by
      intro h
      have h1 := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.lt_iff_toNat_lt] at hg
      omega
    cases hd : decide (amount ≤ withdrawFree s a) with
    | true =>
      have hdl : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry) = true := by
        simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hd
      have hneg : ¬ (a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry < amount) := by
        intro h
        have h2 := decide_eq_true_eq.mp hdl
        rw [UInt64.lt_iff_toNat_lt] at h
        rw [UInt64.le_iff_toNat_le] at h2
        omega
      simp (config := { maxSteps := 6000000 }) only [exec, withdrawLedgerProgram, withdrawLedgerInit, step,
        MarketState.read, AccountState.read, withdrawAccNow, withdrawOwed, withdrawFree,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        ha, hd, hdl, hgd, hgt, hstep, ite_eq_right hneg, ite_eq_right hcn, ite_eq_right hltn, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })
    | false =>
      have hdl : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry) = false := by
        simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hd
      have hpos : a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry < amount := by
        have h2 := decide_eq_false_iff_not.mp hdl
        rw [UInt64.le_iff_toNat_le] at h2
        rw [UInt64.lt_iff_toNat_lt]
        omega
      simp (config := { maxSteps := 6000000 }) only [exec, withdrawLedgerProgram, withdrawLedgerInit, step,
        MarketState.read, AccountState.read, withdrawAccNow, withdrawOwed, withdrawFree,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        ha, hd, hdl, hgd, hgt, hstep, ite_eq_left hpos, ite_eq_right hcn, ite_eq_right hltn, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })
  | false =>
    have hg : fundingOwedResult a.size s.fundingShort a.fundingEntry < a.collateral := by simpa [ha] using hgt
    have hsafeL : fundingOwedSafe a.size s.fundingShort a.fundingEntry := by
      simpa [ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hsafeL
    have hgd : decide (fundingOwedResult a.size s.fundingShort a.fundingEntry < a.collateral) = true :=
      decide_eq_true hg
    have hltn : ¬ (a.collateral < fundingOwedResult a.size s.fundingShort a.fundingEntry) := by
      intro h
      rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.lt_iff_toNat_lt] at hg
      omega
    have hcn : ¬ (a.collateral ≤ fundingOwedResult a.size s.fundingShort a.fundingEntry) := by
      intro h
      have h1 := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.lt_iff_toNat_lt] at hg
      omega
    cases hd : decide (amount ≤ withdrawFree s a) with
    | true =>
      have hdl : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry) = true := by
        simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hd
      have hneg : ¬ (a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry < amount) := by
        intro h
        have h2 := decide_eq_true_eq.mp hdl
        rw [UInt64.lt_iff_toNat_lt] at h
        rw [UInt64.le_iff_toNat_le] at h2
        omega
      simp (config := { maxSteps := 6000000 }) only [exec, withdrawLedgerProgram, withdrawLedgerInit, step,
        MarketState.read, AccountState.read, withdrawAccNow, withdrawOwed, withdrawFree,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        ha, hd, hdl, hgd, hgt, hstep, ite_eq_right hneg, ite_eq_right hcn, ite_eq_right hltn, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })
    | false =>
      have hdl : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry) = false := by
        simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hd
      have hpos : a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry < amount := by
        have h2 := decide_eq_false_iff_not.mp hdl
        rw [UInt64.le_iff_toNat_le] at h2
        rw [UInt64.lt_iff_toNat_lt]
        omega
      simp (config := { maxSteps := 6000000 }) only [exec, withdrawLedgerProgram, withdrawLedgerInit, step,
        MarketState.read, AccountState.read, withdrawAccNow, withdrawOwed, withdrawFree,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        ha, hd, hdl, hgd, hgt, hstep, ite_eq_left hpos, ite_eq_right hcn, ite_eq_right hltn, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
      simp (config := { maxSteps := 4000000 })

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem withdrawLedger_exec_overflow (s : MarketState) (a : AccountState) (amount : UInt64)
    (hnot : ¬ fundingOwedSafe a.size (withdrawAccNow s a) a.fundingEntry) :
    exec withdrawLedgerProgram 70 (withdrawLedgerInit s a amount) = .err .arithmeticOverflow := by
  unfold withdrawAccNow at hnot
  cases ha : a.isLong with
  | true =>
    have hnotL : ¬ fundingOwedSafe a.size s.fundingLong a.fundingEntry := by
      simpa [ha] using hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnotL
    simp (config := { maxSteps := 6000000 }) only [exec, withdrawLedgerProgram, withdrawLedgerInit, step,
      MarketState.read, AccountState.read, withdrawAccNow, withdrawOwed, withdrawFree,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
  | false =>
    have hnotS : ¬ fundingOwedSafe a.size s.fundingShort a.fundingEntry := by
      simpa [ha] using hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnotS
    simp (config := { maxSteps := 6000000 }) only [exec, withdrawLedgerProgram, withdrawLedgerInit, step,
      MarketState.read, AccountState.read, withdrawAccNow, withdrawOwed, withdrawFree,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]

/-- `withdraw` instructions 135–171: `table::borrow_mut` of the caller's `Account` (local 7), `collateral := kept`,
`funding_entry := long_acc/short_acc` by the `is_long` branch, `coin::take` from `Market.vault` into `out` (local 12),
`object::id<Market>`, `who`, `amount`, `Pack[9](Withdrawn)` + `event::emit<Withdrawn>`, and the return of the
`Coin<SUI>`. End at 171 (`Ret`). -/
def withdrawPayProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .copyLoc 0, .mutBorrowField 6, .copyLoc 17, .tableBorrow, .stLoc 7,
   .moveLoc 10, .copyLoc 7, .mutBorrowField 4, .writeRef,
   .immBorrowLoc 15, .immBorrowField 1, .readRef, .brFalse 151,
   .moveLoc 11, .stLoc 6, .branch 153,
   .moveLoc 16, .stLoc 6,
   .moveLoc 6, .moveLoc 7, .mutBorrowField 3, .writeRef,
   .copyLoc 0, .mutBorrowField 7, .copyLoc 2, .moveLoc 4, .coinTake, .stLoc 12,
   .moveLoc 0, .freezeRef, .objectIdMarket,
   .moveLoc 17, .moveLoc 2, .packWithdrawn, .emitClosed,
   .moveLoc 12, .ret]

def withdrawPayInit (s : MarketState) (a : AccountState) (kept : UInt64) (longAcc shortAcc : U128)
    (amount : UInt64) : M :=
  { pc := 135,
    locals := [.marketRef, .uninit, .u64 amount, .uninit, .ctxRef, .uninit, .uninit, .uninit, .uninit,
      .uninit, .u64 kept, .u128 longAcc, .uninit, .uninit, .uninit, .acctVal, .u128 shortAcc, .addr],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem withdrawPay_exec (s : MarketState) (a : AccountState) (kept : UInt64) (longAcc shortAcc : U128)
    (amount : UInt64) (hv : amount ≤ s.vault) :
    match exec withdrawPayProgram 60 (withdrawPayInit s a kept longAcc shortAcc amount) with
    | .ok m => m.pc = 171 ∧ m.stack = [.coin amount] ∧
        m.mkt = { s with vault := s.vault - amount } ∧
        m.acct = { a with collateral := kept, fundingEntry := if a.isLong then longAcc else shortAcc } ∧
        m.locals[12]? = some .uninit ∧ m.locals[2]? = some .uninit ∧ m.locals[15]? = some .acctVal ∧
        m.locals[17]? = some .uninit ∧ m.locals[0]? = some .uninit ∧ m.locals[7]? = some .uninit ∧
        m.locals[6]? = some .uninit ∧ m.locals[10]? = some .uninit ∧ m.locals[4]? = some .uninit
    | .err _ => False := by
  have hvT : decide (amount ≤ s.vault) = true := decide_eq_true hv
  cases ha : a.isLong with
  | true =>
    simp (config := { maxSteps := 6000000 }) only [exec, withdrawPayProgram, withdrawPayInit, step,
      MarketState.read, MarketState.write, MarketState.balOf, MarketState.setBal,
      AccountState.read, AccountState.write,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hvT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp (config := { maxSteps := 4000000 })
  | false =>
    simp (config := { maxSteps := 6000000 }) only [exec, withdrawPayProgram, withdrawPayInit, step,
      MarketState.read, MarketState.write, MarketState.balOf, MarketState.setBal,
      AccountState.read, AccountState.write,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hvT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp (config := { maxSteps := 4000000 })


/-- `kept = free - amount` in `withdraw` (instructions 104–107). -/
def withdrawKept (free amount : UInt64) : UInt64 := free - amount

/-- The `u128` product `kept * max_leverage` the `Mul` arm computes. -/
def withdrawLeveraged (s : MarketState) (kept : UInt64) : U128 :=
  U128.mul (U128.ofU64 kept) (U128.ofU64 s.maxLeverage)

/-- `withdraw` instructions 98–103: the `amount > free` path, which drops `market` and `ctx` and aborts 6. -/
def withdrawAbort6Program : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 6, .abort 6]

set_option linter.unusedSimpArgs false in
theorem withdrawAbort6_exec (s : MarketState) :
    exec withdrawAbort6Program 10
        { pc := 98, locals := [.marketRef, .uninit, .uninit, .uninit, .ctxRef], stack := [], obj := [], mkt := s }
      = .err (.moveAbort 6) := by
  simp [exec, withdrawAbort6Program, step]

/-- `withdraw` instructions 104–134: `kept = free - amount` (local 10), the `size > 0` test, and the leverage check
`notional_of(size, price) ≤ kept * max_leverage` (`Mul` on `u128` with its overflow check, `Le`, `Abort 12`).
Exit `pc = 135` when the check passes or the size is 0. -/
def withdrawKeptProgram : List Ins :=
  [.ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret, .ret,
   .moveLoc 9, .copyLoc 2, .sub, .stLoc 10,
   .immBorrowLoc 15, .immBorrowField 0, .readRef, .ldU64 0, .gt, .brFalse 135,
   .immBorrowLoc 15, .immBorrowField 0, .readRef, .moveLoc 14, .callNotional,
   .copyLoc 10, .castU128, .copyLoc 0, .immBorrowField 11, .readRef, .castU128, .mul, .le, .brFalse 129, .branch 135,
   .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 12, .abort 12,
   .ret]

def withdrawKeptInit (s : MarketState) (a : AccountState) (amount free p : UInt64) : M :=
  { pc := 104,
    locals := [.marketRef, .uninit, .u64 amount, .uninit, .ctxRef, .uninit, .uninit, .uninit, .uninit,
      .u64 free, .uninit, .uninit, .uninit, .uninit, .u64 p, .acctVal],
    stack := [], obj := [], mkt := s, acct := a }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem withdrawKept_exec (s : MarketState) (a : AccountState) (amount free p : UInt64)
    (hle : amount ≤ free)
    (hmul : U128.ofU64 (withdrawKept free amount) = 0 ∨
      U128.div (U128.mul (U128.ofU64 (withdrawKept free amount)) (U128.ofU64 s.maxLeverage))
        (U128.ofU64 (withdrawKept free amount)) = U128.ofU64 s.maxLeverage) :
    match exec withdrawKeptProgram 60 (withdrawKeptInit s a amount free p) with
    | .ok m => m.pc = 135 ∧ m.stack = [] ∧ m.mkt = s ∧
        m.locals[10]? = some (.u64 (withdrawKept free amount)) ∧
        (decide ((0 : UInt64) < a.size) = false ∨
          (decide ((0 : UInt64) < a.size) = true ∧
            decide (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) = true))
    | .err e => decide ((0 : UInt64) < a.size) = true ∧
        decide (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) = false ∧
        e = .moveAbort 12 := by
  have hsubn : ¬ (free < amount) := by
    intro h
    have h1 := UInt64.le_iff_toNat_le.mp hle
    rw [UInt64.lt_iff_toNat_lt] at h
    omega
  have hwk : free - amount = withdrawKept free amount := rfl
  have hlev : U128.mul (U128.ofU64 (withdrawKept free amount)) (U128.ofU64 s.maxLeverage) =
      withdrawLeveraged s (withdrawKept free amount) := rfl
  cases hs : decide ((0 : UInt64) < a.size) with
  | false =>
    simp (config := { maxSteps := 6000000 }) only [exec, withdrawKeptProgram, withdrawKeptInit, step,
      MarketState.read, AccountState.read, hwk, hlev,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hs, ite_eq_right hsubn, decide_true, decide_false, ite_true, ite_false, eq_self_iff_true,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
    simp (config := { maxSteps := 4000000 })
  | true =>
    by_cases hk : U128.ofU64 (withdrawKept free amount) = 0
    ·
      have hmul0 : U128.mul (U128.ofU64 (withdrawKept free amount)) (U128.ofU64 s.maxLeverage) = 0 := by
        rw [hk]; unfold U128.mul; simp [U128.ofNat]
      cases hl : decide (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) with
      | true =>
        have hleP : notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount) :=
          of_decide_eq_true hl
        have hlev0 : withdrawLeveraged s (withdrawKept free amount) = 0 := by
          unfold withdrawLeveraged; exact hmul0
        have h1 : (notionalResult a.size p).val ≤ (withdrawLeveraged s (withdrawKept free amount)).val :=
          Fin.le_def.mp hleP
        have h2 : (notionalResult a.size p).val ≤ 0 := by rw [hlev0] at h1; simpa using h1
        have hz : notionalResult a.size p = 0 := Fin.ext (Nat.le_zero.mp h2)
        have h0B : decide (notionalResult a.size p ≤ (0 : U128)) = true :=
          decide_eq_true (by rw [hz]; simp)
        simp (config := { maxSteps := 6000000 }) only [exec, withdrawKeptProgram, withdrawKeptInit, step,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hmul0, hl, hlev0, h0B, ite_eq_right hsubn, decide_true, decide_false,
          ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true, Bool.not_true, Bool.not_false,
          Nat.reduceAdd]
        simp (config := { maxSteps := 4000000 })
      | false =>
        have hnP : ¬ (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) :=
          of_decide_eq_false hl
        have hlev0 : withdrawLeveraged s (withdrawKept free amount) = 0 := by
          unfold withdrawLeveraged; exact hmul0
        have hnleV : ¬ (notionalResult a.size p).val ≤ (withdrawLeveraged s (withdrawKept free amount)).val :=
          fun h => hnP (Fin.le_def.mpr h)
        have h2 : ¬ (notionalResult a.size p).val ≤ 0 := by rw [hlev0] at hnleV; exact hnleV
        have h0B : decide (notionalResult a.size p ≤ (0 : U128)) = false :=
          decide_eq_false_iff_not.mpr (fun h => h2 (Fin.le_def.mp h))
        simp (config := { maxSteps := 6000000 }) only [exec, withdrawKeptProgram, withdrawKeptInit, step,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hmul0, hl, hlev0, h0B, ite_eq_right hsubn, decide_true, decide_false,
          ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true, Bool.not_true, Bool.not_false,
          Nat.reduceAdd]
        simp (config := { maxSteps := 4000000 })
    ·
      have hdiv : U128.div (withdrawLeveraged s (withdrawKept free amount))
            (U128.ofU64 (withdrawKept free amount)) = U128.ofU64 s.maxLeverage := by
        unfold withdrawLeveraged
        rcases hmul with h | h
        · exact absurd h hk
        · exact h
      cases hl : decide (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) with
      | true =>
        simp (config := { maxSteps := 6000000 }) only [exec, withdrawKeptProgram, withdrawKeptInit, step,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hdiv, hl, ite_eq_right hk, ite_eq_left hdiv, ite_eq_right hsubn, decide_true, decide_false,
          ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true, Bool.not_true, Bool.not_false,
          Nat.reduceAdd]
        simp (config := { maxSteps := 4000000 })
      | false =>
        simp (config := { maxSteps := 6000000 }) only [exec, withdrawKeptProgram, withdrawKeptInit, step,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hdiv, hl, ite_eq_right hk, ite_eq_left hdiv, ite_eq_right hsubn, decide_true, decide_false,
          ite_true, ite_false, eq_self_iff_true, Bool.false_eq_true, Bool.not_true, Bool.not_false,
          Nat.reduceAdd]
        simp (config := { maxSteps := 4000000 })


set_option linter.unusedSimpArgs false in
/-- The machine arm `Ins.callPriceChecked` computes the same thing as the 46 instructions of
`priceCheckedProgram`: on `pc = 0`, stack `.clockRef :: .feedRef :: t` and `feed = [p, ts, ma]`, one step of the
arm yields the state the bytecode yields (stack `r.stack ++ t`, `pc = 1`) or aborts with the same error. -/
theorem callPriceChecked_refines (m : M) (t : List Operand) (p ts ma : UInt64)
    (hpc : m.pc = 0) (hst : m.stack = .clockRef :: .feedRef :: t) (hf : m.feed = [p, ts, ma]) :
    match exec priceCheckedProgram 46 (priceCheckedInit p ts ma m.now) with
    | .ok r => step [Ins.callPriceChecked] m = .yield { m with stack := r.stack ++ t, pc := 1 }
    | .err e => step [Ins.callPriceChecked] m = .err e := by
  cases hres : exec priceCheckedProgram 46 (priceCheckedInit p ts ma m.now) with
  | ok r =>
    have h := priceChecked_exec p ts ma m.now
    rw [hres] at h
    obtain ⟨hstack, -, hOK⟩ := h
    unfold priceCheckedOK at hOK
    obtain ⟨hp, hts, hage⟩ := hOK
    have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr (fun h0 => hp h0)
    have hfr : decide (ts ≤ m.now ∧ m.now - ts ≤ ma) = true := decide_eq_true ⟨hts, hage⟩
    simp (config := { maxSteps := 4000000 }) only [step, List.getElem?_cons_zero, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd, hpc, hst, hf, hstack, hpF, hfr, decide_true,
      decide_false, eq_self_iff_true, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false]
  | err e =>
    have h := priceChecked_exec p ts ma m.now
    rw [hres] at h
    rcases h with ⟨hp0, rfl⟩ | ⟨hp, hstale, rfl⟩
    · have hpT : decide (p = 0) = true := decide_eq_true hp0
      simp (config := { maxSteps := 4000000 }) only [step, List.getElem?_cons_zero, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd, hpc, hst, hf, hpT, decide_true, eq_self_iff_true, ite_true]
    · have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
      have hfrF : decide (ts ≤ m.now ∧ m.now - ts ≤ ma) = false := by
        refine decide_eq_false_iff_not.mpr ?_
        rintro ⟨h1, h2⟩
        rcases hstale with hs | ha
        · exact hs h1
        · exact ha h2
      simp (config := { maxSteps := 4000000 }) only [step, List.getElem?_cons_zero, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd, hpc, hst, hf, hpF, hfrF, decide_true,
        decide_false, eq_self_iff_true, ite_true, ite_false, Bool.false_eq_true, Bool.not_true]

/-- `close` (17 instructions): `price_checked`, `price` (local 4), `accrue` at `clock::timestamp_ms`,
`tx_context::sender`, and `settle_close(&mut Market, who, price, ctx)` whose result is returned. Index 16 is `Ret`. -/
def closeProgram : List Ins :=
  [.moveLoc 1, .copyLoc 2, .callPriceChecked, .stLoc 4,
   .copyLoc 0, .copyLoc 4, .moveLoc 2, .callTsMs, .callAccrue,
   .moveLoc 0, .copyLoc 3, .freezeRef, .callSender,
   .moveLoc 4, .moveLoc 3, .callSettleClose,
   .ret]

def closeInit (s : MarketState) (a : AccountState) (p ts ma now : UInt64) : M :=
  { pc := 0, locals := [.marketRef, .feedRef, .clockRef, .ctxRef, .uninit], stack := [], obj := [],
    feed := [p, ts, ma], now := now, mkt := s, acct := a }

/-- The pure semantics of `close`: `price_checked` (abort 3 on a zero price, abort 2 on a stale feed), then
`accrue` (`accrueModel s p now`, with its errors), then `settle_close` (`settleCloseModel s' a p`, with its errors). -/
def closeModel (s : MarketState) (a : AccountState) (p ts ma now : UInt64) :
    Except Err (MarketState × UInt64) :=
  if decide (p = 0) then .error (.moveAbort 3)
  else if decide (ts ≤ now ∧ now - ts ≤ ma) then
    match accrueModel s p now with
    | .error e => .error e
    | .ok s' => settleCloseModel s' a p
  else .error (.moveAbort 2)

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
/-- `close`: the 17 instructions end at `pc = 16` (the `Ret`) with the callee's `Coin<SUI>` on the stack, the
market in the post-`settle_close` state `mkt'`, the caller's `Account` zeroed (`settleCloseAcct`) and the exact
`payout` of `closeModel s a p ts ma now` (or the same abort). No freshness/accrue hypotheses: `closeModel`
mirrors `price_checked`'s aborts 3/2, `accrueModel`'s errors and `settleCloseModel`'s errors. -/
theorem close_exec (s : MarketState) (a : AccountState) (p ts ma now : UInt64) :
    match closeModel s a p ts ma now with
    | .ok (mkt', pay) =>
        match exec closeProgram 30 (closeInit s a p ts ma now) with
        | .ok m => m.pc = 16 ∧ m.stack = [.coin pay] ∧ m.mkt = mkt' ∧
            m.acct = settleCloseAcct a ∧
            m.locals[0]? = some .uninit ∧ m.locals[1]? = some .uninit ∧ m.locals[2]? = some .uninit ∧
            m.locals[3]? = some .uninit ∧ m.locals[4]? = some .uninit
        | .err _ => False
    | .error e => exec closeProgram 30 (closeInit s a p ts ma now) = .err e := by
  unfold closeModel
  by_cases hp : p = 0
  · have hpT : decide (p = 0) = true := decide_eq_true hp
    simp only [hpT, ite_true, decide_true, eq_self_iff_true, ite_false, Bool.false_eq_true]
    simp (config := { maxSteps := 6000000 }) only [exec, closeProgram, closeInit, step, MarketState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      List.getD_cons_zero, List.getD_cons_succ, hpT, decide_true, decide_false, eq_self_iff_true,
      ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd]
  · have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
    by_cases hfr : ts ≤ now ∧ now - ts ≤ ma
    · have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
      simp only [hpF, hfrT, ite_false, ite_true, Bool.false_eq_true]
      cases hacc : accrueModel s p now with
      | error e =>
        simp only [hacc]
        simp (config := { maxSteps := 6000000 }) only [exec, closeProgram, closeInit, step, MarketState.read,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd,
          hpF, hfrT, hacc, decide_true, decide_false, eq_self_iff_true, ite_true, ite_false,
          Bool.false_eq_true, Bool.not_true, Bool.not_false]
      | ok s' =>
        simp only [hacc]
        cases hm : settleCloseModel s' a p with
        | ok pr =>
          rcases pr with ⟨mkt', pay⟩
          simp only [hm]
          simp (config := { maxSteps := 6000000 }) only [exec, closeProgram, closeInit, step, MarketState.read,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd,
            hpF, hfrT, hacc, hm, decide_true, decide_false, eq_self_iff_true, ite_true, ite_false,
            Bool.false_eq_true, Bool.not_true, Bool.not_false, settleCloseAcct]
          simp (config := { maxSteps := 4000000 })
        | error e =>
          simp only [hm]
          simp (config := { maxSteps := 6000000 }) only [exec, closeProgram, closeInit, step, MarketState.read,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd,
            hpF, hfrT, hacc, hm, decide_true, decide_false, eq_self_iff_true, ite_true, ite_false,
            Bool.false_eq_true, Bool.not_true, Bool.not_false]
    · have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hfr
      simp only [hpF, hfrF, ite_false, Bool.false_eq_true]
      simp (config := { maxSteps := 6000000 }) only [exec, closeProgram, closeInit, step, MarketState.read,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, Nat.reduceAdd,
        hpF, hfrF, decide_true, decide_false, eq_self_iff_true, ite_true, ite_false,
        Bool.false_eq_true, Bool.not_true, Bool.not_false]

/-- Full `withdraw` literal (172 instructions), reconstructed from the six proved tramo literals.
The tramo files use `.ret` padding outside the tramo range; this drops the padding and keeps the
actual instructions at indices 0–171. -/
def withdrawProgram : List Ins :=
  withdrawGuardProgram.take 15 ++
  (withdrawGateProgram.drop 15).take 25 ++
  (withdrawLedgerProgram.drop 40).take 58 ++
  (withdrawAbort6Program.drop 98).take 6 ++
  (withdrawKeptProgram.drop 104).take 31 ++
  withdrawPayProgram.drop 135

end Spec
