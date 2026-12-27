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
    simp only [exec, notionalProgram, callArgs, step, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hz, U128.zero_mul, ite_true, Nat.reduceAdd, hden, ite_false]
  · have hne : U128.ofU64 size ≠ 0 := fun hc => h0 ((U128.ofU64_eq_zero_iff size).mp hc)
    have hd := hov h0
    simp only [exec, notionalProgram, callArgs, step, List.map_cons, List.map_nil,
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
    simp only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_zero,
      List.set_cons_succ, hp, ite_true, U128.zero_mul, h10, hden, hdd, ite_false, Nat.reduceAdd]
  · have hA := h1 hp
    by_cases ha : U128.mul (U128.ofU64 price) (U128.ofU64 rate) = 0
    · have hA' : U128.div 0 (U128.ofU64 price) = U128.ofU64 rate := by rw [ha] at hA; exact hA
      simp only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hp, ite_false, ha, hA', ite_true, U128.zero_mul, h10, hden, hdd, Nat.reduceAdd]
    · have hB := h2 ha
      simp only [exec, fundingDeltaProgram, callArgs, step, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hp, ite_false, hA, ite_true, ha, hB, h10, hden, hdd, Nat.reduceAdd]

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
    simp only [U128.ofNat_val]
  rw [hm, hd]

end Spec
