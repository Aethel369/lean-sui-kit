import Spec.MoveVM

/-!
# `perps::market::new_market` (99 instructions)

Refined end-to-end against `Spec.exec`: `newMarketModel` (three guard groups, all abort 9, then constructs the
`Market` with zero balances / sizes / accumulators, `lp_supply = 0`, `last_funding_ms = now`, the five parameters
and `paused = false`; emits `MarketCreated` and shares the object).
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def newMarketState (mmr openFee maxLev maxSize funding now : UInt64) : MarketState :=
  { longSize := 0, shortSize := 0, fundingBps := funding, lastFundingMs := now,
    fundingLong := 0, fundingShort := 0, vault := 0, liquidity := 0,
    openFeeBps := openFee, insurance := 0, maxLeverage := maxLev, lpSupply := 0,
    mmrBps := mmr, maxSize := maxSize, paused := false }

def newMarketModel (mmr openFee maxLev maxSize funding now : UInt64) : Except Err MarketState :=
  if decide (1 ≤ maxLev) then
    if decide (0 < maxSize) then
      if decide (mmr < 10000) then
        if decide (openFee ≤ 1000) then
          if decide (funding ≤ 10000) then
            if decide (U128.mul (U128.ofU64 mmr) (U128.ofU64 maxLev) < U128.ofNat 10000) then
              .ok (newMarketState mmr openFee maxLev maxSize funding now)
            else .error (.moveAbort 9)
          else .error (.moveAbort 9)
        else .error (.moveAbort 9)
      else .error (.moveAbort 9)
    else .error (.moveAbort 9)
  else .error (.moveAbort 9)

def newMarketProgram : List Ins :=
  [.copyLoc 2, .ldU64 1, .ge, .brFalse 9,
   .copyLoc 3, .ldU64 0, .gt, .stLoc 7, .branch 11,
   .ldFalse, .stLoc 7,
   .moveLoc 7, .brFalse 14, .branch 20,
   .moveLoc 6, .pop, .moveLoc 5, .pop, .ldU64 9, .abort 9,
   .copyLoc 0, .ldU64 10000, .lt, .brFalse 36,
   .copyLoc 1, .ldU64 1000, .le, .brFalse 33,
   .copyLoc 4, .ldU64 10000, .le, .stLoc 8, .branch 38,
   .ldFalse, .stLoc 8, .branch 38,
   .ldFalse, .stLoc 8,
   .moveLoc 8, .brFalse 41, .branch 47,
   .moveLoc 6, .pop, .moveLoc 5, .pop, .ldU64 9, .abort 9,
   .copyLoc 0, .castU128, .copyLoc 2, .castU128, .mul,
   .ldConst128 (U128.ofNat 10000), .lt, .brFalse 56, .branch 62,
   .moveLoc 6, .pop, .moveLoc 5, .pop, .ldU64 9, .abort 9,
   .copyLoc 6, .callObjectNew, .copyLoc 6, .freezeRef, .callSender,
   .balZero, .balZero, .balZero,
   .ldU64 0, .ldU64 0, .ldU64 0, .ldU128 0, .ldU128 0,
   .moveLoc 5, .callTsMs,
   .copyLoc 4, .copyLoc 0, .copyLoc 1, .copyLoc 2, .copyLoc 3,
   .ldFalse, .moveLoc 6, .tableNew, .packMarket, .stLoc 9,
   .immBorrowLoc 9, .objectIdMarket,
   .moveLoc 0, .moveLoc 1, .moveLoc 2, .moveLoc 3, .moveLoc 4,
   .packMarketCreated, .emitClosed,
   .moveLoc 9, .shareMarket, .ret]

def newMarketInit (mmr openFee maxLev maxSize funding now : UInt64) : M :=
  { pc := 0,
    locals := [.u64 mmr, .u64 openFee, .u64 maxLev, .u64 maxSize, .u64 funding, .clockRef, .ctxRef,
      .uninit, .uninit, .uninit],
    stack := [], obj := [], now := now }

set_option linter.unusedSimpArgs false in
theorem new_market_exec (mmr openFee maxLev maxSize funding now : UInt64) :
    match newMarketModel mmr openFee maxLev maxSize funding now with
    | .ok s' =>
        ∃ m, exec newMarketProgram 130 (newMarketInit mmr openFee maxLev maxSize funding now) = .ok m ∧
          m.pc = 98 ∧ m.stack = [] ∧ m.mkt = s'
    | .error e => exec newMarketProgram 130 (newMarketInit mmr openFee maxLev maxSize funding now) = .err e := by
  by_cases h1 : 1 ≤ maxLev
  · have h1T : decide (1 ≤ maxLev) = true := decide_eq_true h1
    by_cases h2 : 0 < maxSize
    · have h2T : decide (0 < maxSize) = true := decide_eq_true h2
      by_cases h3 : mmr < 10000
      · have h3T : decide (mmr < 10000) = true := decide_eq_true h3
        by_cases h4 : openFee ≤ 1000
        · have h4T : decide (openFee ≤ 1000) = true := decide_eq_true h4
          by_cases h5 : funding ≤ 10000
          · have h5T : decide (funding ≤ 10000) = true := decide_eq_true h5
            by_cases hmmr0 : mmr = 0
            · subst hmmr0
              have hzU : (U128.ofU64 (0 : UInt64) = 0) = True := eq_true U128.ofU64_zero
              have hprod0 : U128.mul (U128.ofU64 (0 : UInt64)) (U128.ofU64 maxLev) = 0 := by
                rw [U128.ofU64_zero]; exact U128.zero_mul _
              have h6T : decide (U128.mul (U128.ofU64 (0 : UInt64)) (U128.ofU64 maxLev) < U128.ofNat 10000) = true := by
                rw [hprod0]; decide
              have h0lt : decide ((0 : U128) < U128.ofNat 10000) = true := by decide
              have hmod : newMarketModel 0 openFee maxLev maxSize funding now =
                  .ok (newMarketState 0 openFee maxLev maxSize funding now) := by
                simp [newMarketModel, h1T, h2T, h3T, h4T, h5T, h6T]
              rw [hmod]
              have hrun : exec newMarketProgram 130 (newMarketInit 0 openFee maxLev maxSize funding now) =
                  .ok ({ pc := 98, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [], obj := [], mkt := newMarketState 0 openFee maxLev maxSize funding now, now := now } : M) := by
                simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
                  h1T, h2T, h3T, h4T, h5T, h6T, h0lt, hzU, newMarketState,
                  Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
              exact ⟨_, hrun, rfl, rfl, rfl⟩
            · have hmmrUF : (U128.ofU64 mmr = 0) = False := by
                rw [U128.ofU64_eq_zero_iff]; exact eq_false hmmr0
              have hmulcond : U128.div (U128.mul (U128.ofU64 mmr) (U128.ofU64 maxLev))
                  (U128.ofU64 mmr) = U128.ofU64 maxLev := U128.div_mul_ofU64_of_ne hmmr0
              by_cases h6 : U128.mul (U128.ofU64 mmr) (U128.ofU64 maxLev) < U128.ofNat 10000
              · have h6T : decide (U128.mul (U128.ofU64 mmr) (U128.ofU64 maxLev) < U128.ofNat 10000) = true :=
                  decide_eq_true h6
                have hmod : newMarketModel mmr openFee maxLev maxSize funding now =
                    .ok (newMarketState mmr openFee maxLev maxSize funding now) := by
                  simp [newMarketModel, h1T, h2T, h3T, h4T, h5T, h6T]
                rw [hmod]
                have hrun : exec newMarketProgram 130 (newMarketInit mmr openFee maxLev maxSize funding now) =
                    .ok ({ pc := 98, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [], obj := [], mkt := newMarketState mmr openFee maxLev maxSize funding now, now := now } : M) := by
                  simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
                    h1T, h2T, h3T, h4T, h5T, h6T, hmmrUF, hmulcond, newMarketState,
                    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
                exact ⟨_, hrun, rfl, rfl, rfl⟩
              · have h6F : decide (U128.mul (U128.ofU64 mmr) (U128.ofU64 maxLev) < U128.ofNat 10000) = false :=
                  decide_eq_false_iff_not.mpr h6
                have hmod : newMarketModel mmr openFee maxLev maxSize funding now = .error (.moveAbort 9) := by
                  simp [newMarketModel, h1T, h2T, h3T, h4T, h5T, h6F]
                rw [hmod]
                simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
                  h1T, h2T, h3T, h4T, h5T, h6F, hmmrUF, hmulcond,
                  Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
          · have h5F : decide (funding ≤ 10000) = false := decide_eq_false_iff_not.mpr h5
            have hmod : newMarketModel mmr openFee maxLev maxSize funding now = .error (.moveAbort 9) := by
              simp [newMarketModel, h1T, h2T, h3T, h4T, h5F]
            rw [hmod]
            simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
              List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
              h1T, h2T, h3T, h4T, h5F, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
              ite_false, Nat.reduceAdd]
        · have h4F : decide (openFee ≤ 1000) = false := decide_eq_false_iff_not.mpr h4
          have hmod : newMarketModel mmr openFee maxLev maxSize funding now = .error (.moveAbort 9) := by
            simp [newMarketModel, h1T, h2T, h3T, h4F]
          rw [hmod]
          simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            h1T, h2T, h3T, h4F, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
            ite_false, Nat.reduceAdd]
      · have h3F : decide (mmr < 10000) = false := decide_eq_false_iff_not.mpr h3
        have hmod : newMarketModel mmr openFee maxLev maxSize funding now = .error (.moveAbort 9) := by
          simp [newMarketModel, h1T, h2T, h3F]
        rw [hmod]
        simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          h1T, h2T, h3F, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
          ite_false, Nat.reduceAdd]
    · have h2F : decide (0 < maxSize) = false := decide_eq_false_iff_not.mpr h2
      have hmod : newMarketModel mmr openFee maxLev maxSize funding now = .error (.moveAbort 9) := by
        simp [newMarketModel, h1T, h2F]
      rw [hmod]
      simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        h1T, h2F, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
        ite_false, Nat.reduceAdd]
  · have h1F : decide (1 ≤ maxLev) = false := decide_eq_false_iff_not.mpr h1
    have hmod : newMarketModel mmr openFee maxLev maxSize funding now = .error (.moveAbort 9) := by
      simp [newMarketModel, h1F]
    rw [hmod]
    simp (config := { maxSteps := 600000 }) only [exec, newMarketProgram, newMarketInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      h1F, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
      ite_false, Nat.reduceAdd]

end Spec
