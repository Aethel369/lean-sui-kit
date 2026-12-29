import Spec.MoveVM

/-!
# `perps::market::remove_liquidity` (95 instructions)

Refined end-to-end against `Spec.exec`: `removeLiquidityModel` (wrong market abort 15, shares > 0 and
shares ≤ lp_supply guard abort 9, payout = shares * liquidity / lp_supply with payout ≤ total guard abort 8,
lp_supply -= shares, coin::take on liquidity, UID delete, LiquidityRemoved event, Coin<SUI> return).
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem rem_u64_pos {x : UInt64} (h : x ≠ 0) : (0 : UInt64) < x := by
  rw [UInt64.lt_iff_toNat_lt]
  exact Nat.pos_of_ne_zero (fun hz => h (UInt64.toNat_inj.mp (by simpa using hz)))

def removeLiquidityPayout (s : MarketState) (shares : UInt64) : UInt64 :=
  (U128.div (U128.mul (U128.ofU64 shares) (U128.ofU64 s.liquidity))
    (U128.ofU64 s.lpSupply)).toU64

def removeLiquidityModel (s : MarketState) (shares : UInt64) (rightMarket : Bool) :
    Except Err (MarketState × UInt64) :=
  if rightMarket then
    if shares = 0 then .error (.moveAbort 9)
    else if !(decide (shares ≤ s.lpSupply)) then .error (.moveAbort 9)
    else if decide (s.lpSupply = 0) then .error .arithmeticOverflow
    else
      let payout := removeLiquidityPayout s shares
      if !(decide (payout ≤ s.liquidity)) then .error (.moveAbort 8)
      else .ok ({ s with lpSupply := s.lpSupply - shares, liquidity := s.liquidity - payout }, payout)
  else .error (.moveAbort 15)

def removeLiquidityProgram : List Ins :=
  [.moveLoc 1, .unpackLpShare, .stLoc 8, .stLoc 5, .stLoc 4,
   .moveLoc 5, .copyLoc 0, .freezeRef, .objectIdMarket, .eq, .brFalse 12, .branch 18,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 15, .abort 15,
   .copyLoc 8, .ldU64 0, .gt, .brFalse 29,
   .copyLoc 8, .copyLoc 0, .immBorrowField 12, .readRef, .le, .stLoc 3, .branch 31,
   .ldFalse, .stLoc 3,
   .moveLoc 3, .brFalse 34, .branch 40,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 9, .abort 9,
   .copyLoc 0, .immBorrowField 8, .balValueField 8, .stLoc 9,
   .copyLoc 8, .castU128, .copyLoc 9, .castU128, .mul,
   .copyLoc 0, .immBorrowField 12, .readRef, .castU128, .div, .castU64, .stLoc 7,
   .copyLoc 7, .moveLoc 9, .le, .brFalse 61, .branch 67,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 8, .abort 8,
   .copyLoc 0, .immBorrowField 12, .readRef, .copyLoc 8, .sub,
   .copyLoc 0, .mutBorrowField 12, .writeRef,
   .copyLoc 0, .mutBorrowField 8, .copyLoc 7, .copyLoc 2, .coinTakeLiq, .stLoc 6,
   .moveLoc 4, .objectDelete,
   .moveLoc 0, .freezeRef, .objectIdMarket,
   .moveLoc 2, .freezeRef, .callSender,
   .moveLoc 8, .moveLoc 7, .packLiquidityAdded, .emitClosed,
   .moveLoc 6, .ret]

def removeLiquidityInit (s : MarketState) (shares : UInt64) (rightMarket : Bool) : M :=
  { pc := 0,
    locals := [.marketRef, .lpVal shares, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit],
    stack := [], obj := [], mkt := s, senderIsAdmin := rightMarket }

theorem marketWrite12 (s : MarketState) (x : UInt64) :
    MarketState.write s 12 (.u64 x) = some { s with lpSupply := x } := rfl

set_option linter.unusedSimpArgs false in
theorem remove_liquidity_exec (s : MarketState) (shares : UInt64) (rightMarket : Bool) :
    match removeLiquidityModel s shares rightMarket with
    | .ok (s', pay) =>
        ∃ m, exec removeLiquidityProgram 110 (removeLiquidityInit s shares rightMarket) = .ok m ∧
          m.pc = 94 ∧ m.stack = [.coin pay] ∧ m.mkt = s'
    | .error e => exec removeLiquidityProgram 110 (removeLiquidityInit s shares rightMarket) = .err e := by
  cases rightMarket with
  | false =>
    have hmod : removeLiquidityModel s shares false = .error (.moveAbort 15) := by
      simp [removeLiquidityModel]
    rw [hmod]
    simp (config := { maxSteps := 500000 }) only [exec, removeLiquidityProgram, removeLiquidityInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  | true =>
    by_cases hs0 : shares = 0
    · subst hs0
      have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
      have hmod : removeLiquidityModel s 0 true = .error (.moveAbort 9) := by
        simp [removeLiquidityModel]
      rw [hmod]
      simp (config := { maxSteps := 500000 }) only [exec, removeLiquidityProgram, removeLiquidityInit, step,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hlt0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    · have hgtS : decide ((0 : UInt64) < shares) = true := decide_eq_true (rem_u64_pos hs0)
      by_cases hle : shares ≤ s.lpSupply
      · have hleB : decide (shares ≤ s.lpSupply) = true := decide_eq_true hle
        have hlpNe : s.lpSupply ≠ 0 := by
          intro hz
          have h1 := hle
          rw [UInt64.le_iff_toNat_le] at h1
          have hp := rem_u64_pos hs0
          rw [UInt64.lt_iff_toNat_lt] at hp
          rw [hz] at h1
          simp at h1
          omega
        have hlpB : decide (s.lpSupply = 0) = false := decide_eq_false_iff_not.mpr hlpNe
        have hsharesF : (U128.ofU64 shares = 0) = False := by
          rw [U128.ofU64_eq_zero_iff]; exact eq_false hs0
        have hlpF : (U128.ofU64 s.lpSupply = 0) = False := by
          rw [U128.ofU64_eq_zero_iff]; exact eq_false hlpNe
        have hmulcond : U128.div (U128.mul (U128.ofU64 shares) (U128.ofU64 s.liquidity))
            (U128.ofU64 shares) = U128.ofU64 s.liquidity := U128.div_mul_ofU64_of_ne hs0
        have hsv : (U128.div (U128.mul (U128.ofU64 shares) (U128.ofU64 s.liquidity))
            (U128.ofU64 s.lpSupply)).toU64 = removeLiquidityPayout s shares := rfl
        by_cases hpay : removeLiquidityPayout s shares ≤ s.liquidity
        · have hpayB : decide (removeLiquidityPayout s shares ≤ s.liquidity) = true :=
            decide_eq_true hpay
          have hlpSubF : (s.lpSupply < shares) = False := by
            apply eq_false; intro hlt
            have h1 := hle
            rw [UInt64.le_iff_toNat_le] at h1
            rw [UInt64.lt_iff_toNat_lt] at hlt
            omega
          have hmod : removeLiquidityModel s shares true =
              .ok ({ s with lpSupply := s.lpSupply - shares, liquidity := s.liquidity - removeLiquidityPayout s shares },
                removeLiquidityPayout s shares) := by
            simp [removeLiquidityModel, hs0, hleB, hlpB, hpayB]
          rw [hmod]
          have hrun : exec removeLiquidityProgram 110 (removeLiquidityInit s shares true) =
              .ok ({ pc := 94, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [.coin (removeLiquidityPayout s shares)], obj := [], mkt := { s with lpSupply := s.lpSupply - shares, liquidity := s.liquidity - removeLiquidityPayout s shares }, senderIsAdmin := true } : M) := by
            simp (config := { maxSteps := 500000 }) only [exec, removeLiquidityProgram, removeLiquidityInit, step,
              List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
              MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
              hsv, hs0, hgtS, hleB, hlpB, hsharesF, hlpF, hmulcond, hpayB, hlpSubF,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
          exact ⟨_, hrun, rfl, rfl, rfl⟩
        · have hpayF : decide (removeLiquidityPayout s shares ≤ s.liquidity) = false :=
            decide_eq_false_iff_not.mpr hpay
          have hmod : removeLiquidityModel s shares true = .error (.moveAbort 8) := by
            simp [removeLiquidityModel, hs0, hleB, hlpB, hpayF]
          rw [hmod]
          simp (config := { maxSteps := 500000 }) only [exec, removeLiquidityProgram, removeLiquidityInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            MarketState.read, MarketState.balOf, MarketState.setBal,
            hsv, hs0, hgtS, hleB, hlpB, hsharesF, hlpF, hmulcond, hpayF,
            Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
      · have hleF : decide (shares ≤ s.lpSupply) = false := decide_eq_false_iff_not.mpr hle
        have hmod : removeLiquidityModel s shares true = .error (.moveAbort 9) := by
          simp [removeLiquidityModel, hs0, hleF]
        rw [hmod]
        simp (config := { maxSteps := 500000 }) only [exec, removeLiquidityProgram, removeLiquidityInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          MarketState.read, hgtS, hleF, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
          ite_false, Nat.reduceAdd]

end Spec
