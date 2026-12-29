import Spec.MoveVM

/-!
# `perps::market::add_liquidity` (84 instructions)

Refined end-to-end against `Spec.exec`: `addLiquidityModel` (amount > 0, shares = amount or
`amount * lp_supply / liquidity`, shares > 0, liquidity join, lp_supply add, LiquidityAdded event, LpShare return).
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem addliq_u64_pos {x : UInt64} (h : x ≠ 0) : (0 : UInt64) < x := by
  rw [UInt64.lt_iff_toNat_lt]
  exact Nat.pos_of_ne_zero (fun hz => h (UInt64.toNat_inj.mp (by simpa using hz)))

/-- The only market field `add_liquidity` writes is `lp_supply` (Spec field 12). -/
theorem marketWrite12 (s : MarketState) (x : UInt64) :
    MarketState.write s 12 (.u64 x) = some { s with lpSupply := x } := rfl

def addLiquidityShareValue (s : MarketState) (amount : UInt64) : UInt64 :=
  (U128.div (U128.mul (U128.ofU64 amount) (U128.ofU64 s.lpSupply))
    (U128.ofU64 s.liquidity)).toU64

def addLiquidityShares (s : MarketState) (amount : UInt64) : Except Err UInt64 :=
  if s.lpSupply = 0 then .ok amount
  else if s.liquidity = 0 then .error .arithmeticOverflow
  else .ok (addLiquidityShareValue s amount)

def addLiquidityModel (s : MarketState) (amount : UInt64) : Except Err (MarketState × UInt64) :=
  if amount = 0 then .error (.moveAbort 1)
  else
    match addLiquidityShares s amount with
    | .error e => .error e
    | .ok shares =>
      if shares = 0 then .error (.moveAbort 1)
      else if s.liquidity + amount < s.liquidity then .error .arithmeticOverflow
      else if s.lpSupply + shares < s.lpSupply then .error .arithmeticOverflow
      else .ok ({ s with liquidity := s.liquidity + amount, lpSupply := s.lpSupply + shares }, shares)

def addLiquidityProgram : List Ins :=
  [.immBorrowLoc 1, .coinValue, .stLoc 4,
   .copyLoc 4, .ldU64 0, .gt, .brFalse 8, .branch 14,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 1, .abort 1,
   .copyLoc 0, .immBorrowField 8, .balValueField 8, .stLoc 5,
   .copyLoc 0, .immBorrowField 12, .readRef, .ldU64 0, .eq, .brFalse 27,
   .copyLoc 4, .stLoc 3, .branch 39,
   .copyLoc 4, .castU128, .copyLoc 0, .immBorrowField 12, .readRef, .castU128, .mul,
   .moveLoc 5, .castU128, .div, .castU64, .stLoc 3,
   .moveLoc 3, .stLoc 6,
   .copyLoc 6, .ldU64 0, .gt, .brFalse 46, .branch 52,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 1, .abort 1,
   .copyLoc 0, .mutBorrowField 8, .moveLoc 1, .coinIntoBalance, .balJoinField 8, .pop,
   .copyLoc 0, .immBorrowField 12, .readRef, .copyLoc 6, .add,
   .copyLoc 0, .mutBorrowField 12, .writeRef,
   .copyLoc 0, .freezeRef, .objectIdMarket,
   .copyLoc 2, .freezeRef, .callSender,
   .moveLoc 4, .copyLoc 6, .packLiquidityAdded, .emitClosed,
   .moveLoc 2, .callObjectNew, .moveLoc 0, .freezeRef, .objectIdMarket,
   .moveLoc 6, .packLpShare, .ret]

def addLiquidityInit (s : MarketState) (amount : UInt64) : M :=
  { pc := 0, locals := [.marketRef, .coin amount, .ctxRef, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem add_liquidity_exec (s : MarketState) (amount : UInt64) :
    match addLiquidityModel s amount with
    | .ok (s', sh) =>
        ∃ m, exec addLiquidityProgram 110 (addLiquidityInit s amount) = .ok m ∧
          m.pc = 83 ∧ m.stack = [.lpVal sh] ∧ m.mkt = s'
    | .error e => exec addLiquidityProgram 110 (addLiquidityInit s amount) = .err e := by
  by_cases hamt : amount = 0
  · subst hamt
    have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
    have hmod : addLiquidityModel s 0 = .error (.moveAbort 1) := by
      simp [addLiquidityModel]
    rw [hmod]
    simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hlt0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  · have hgtA : decide ((0 : UInt64) < amount) = true :=
      decide_eq_true (addliq_u64_pos hamt)
    have hmulcond : U128.div (U128.mul (U128.ofU64 amount) (U128.ofU64 s.lpSupply))
        (U128.ofU64 amount) = U128.ofU64 s.lpSupply := U128.div_mul_ofU64_of_ne hamt
    have hneU : (U128.ofU64 amount == 0) = false := by
      simp [U128.ofU64_eq_zero_iff, hamt]
    have hsv : (U128.div (U128.mul (U128.ofU64 amount) (U128.ofU64 s.lpSupply))
        (U128.ofU64 s.liquidity)).toU64 = addLiquidityShareValue s amount := rfl
    by_cases hlp0 : s.lpSupply = 0
    · have hlpBE : (s.lpSupply == 0) = true := by simp [hlp0]
      have hshares : addLiquidityShares s amount = .ok amount := by
        simp [addLiquidityShares, hlp0]
      by_cases hV : s.liquidity + amount < s.liquidity
      · have hVT : (s.liquidity + amount < s.liquidity) = True := eq_true hV
        have hmod : addLiquidityModel s amount = .error .arithmeticOverflow := by
          simp [addLiquidityModel, hamt, hshares, hVT]
        rw [hmod]
        simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
          hamt, hgtA, hlpBE, hVT, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
          Nat.reduceAdd]
      · have hVF : (s.liquidity + amount < s.liquidity) = False := eq_false hV
        by_cases hL : s.lpSupply + amount < s.lpSupply
        · have hLT : (s.lpSupply + amount < s.lpSupply) = True := eq_true hL
          have hmod : addLiquidityModel s amount = .error .arithmeticOverflow := by
            simp [addLiquidityModel, hamt, hshares, hVF, hLT]
          rw [hmod]
          simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
            hamt, hgtA, hlpBE, hVF, hLT, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
            Nat.reduceAdd]
        · have hLF : (s.lpSupply + amount < s.lpSupply) = False := eq_false hL
          have hmod : addLiquidityModel s amount =
              .ok ({ s with liquidity := s.liquidity + amount, lpSupply := s.lpSupply + amount }, amount) := by
            simp [addLiquidityModel, hamt, hshares, hVF, hLF]
          rw [hmod]
          have hrun : exec addLiquidityProgram 110 (addLiquidityInit s amount) =
              .ok ({ pc := 83, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .u64 s.liquidity, .uninit], stack := [.lpVal amount], obj := [], mkt := { s with liquidity := s.liquidity + amount, lpSupply := s.lpSupply + amount } } : M) := by
            simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
              List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
              MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
              hamt, hgtA, hlpBE, hVF, hLF, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
              Nat.reduceAdd]
          exact ⟨_, hrun, rfl, rfl, rfl⟩
    · have hlpBE : (s.lpSupply == 0) = false := by simp [hlp0]
      by_cases hb0 : s.liquidity = 0
      · have hbT : (s.liquidity = 0) = True := eq_true hb0
        have hshares : addLiquidityShares s amount = .error .arithmeticOverflow := by
          simp [addLiquidityShares, hlp0, hbT]
        have hmod : addLiquidityModel s amount = .error .arithmeticOverflow := by
          simp [addLiquidityModel, hamt, hshares]
        rw [hmod]
        simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
          U128.ofU64_eq_zero_iff, hamt, hgtA, hlpBE, hbT, hmulcond, hneU, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
      · have hbF : (s.liquidity = 0) = False := eq_false hb0
        have hshares : addLiquidityShares s amount = .ok (addLiquidityShareValue s amount) := by
          simp [addLiquidityShares, hlp0, hbF]
        by_cases hs0 : addLiquidityShareValue s amount = 0
        · have hgtS : decide ((0 : UInt64) < addLiquidityShareValue s amount) = false := by
            simp [hs0]
          have hmod : addLiquidityModel s amount = .error (.moveAbort 1) := by
            simp [addLiquidityModel, hamt, hshares, hs0]
          rw [hmod]
          simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
            hsv, U128.ofU64_eq_zero_iff, hamt, hgtA, hlpBE, hbF, hmulcond, hneU, hgtS,
            Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
        · have hgtS : decide ((0 : UInt64) < addLiquidityShareValue s amount) = true :=
            decide_eq_true (addliq_u64_pos hs0)
          by_cases hV : s.liquidity + amount < s.liquidity
          · have hVT : (s.liquidity + amount < s.liquidity) = True := eq_true hV
            have hmod : addLiquidityModel s amount = .error .arithmeticOverflow := by
              simp [addLiquidityModel, hamt, hshares, hs0, hVT]
            rw [hmod]
            simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
              List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
              MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
              hsv, U128.ofU64_eq_zero_iff, hamt, hgtA, hlpBE, hbF, hmulcond, hneU, hgtS, hVT,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
          · have hVF : (s.liquidity + amount < s.liquidity) = False := eq_false hV
            by_cases hL : s.lpSupply + addLiquidityShareValue s amount < s.lpSupply
            · have hLT : (s.lpSupply + addLiquidityShareValue s amount < s.lpSupply) = True := eq_true hL
              have hmod : addLiquidityModel s amount = .error .arithmeticOverflow := by
                simp [addLiquidityModel, hamt, hshares, hs0, hVF, hLT]
              rw [hmod]
              simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
                List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
                MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
                hsv, U128.ofU64_eq_zero_iff, hamt, hgtA, hlpBE, hbF, hmulcond, hneU, hgtS, hVF, hLT,
                Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
            · have hLF : (s.lpSupply + addLiquidityShareValue s amount < s.lpSupply) = False := eq_false hL
              have hmod : addLiquidityModel s amount = .ok ({ s with liquidity := s.liquidity + amount, lpSupply := s.lpSupply + addLiquidityShareValue s amount }, addLiquidityShareValue s amount) := by
                simp [addLiquidityModel, hamt, hshares, hs0, hVF, hLF]
              rw [hmod]
              have hrun : exec addLiquidityProgram 110 (addLiquidityInit s amount) =
                  .ok ({ pc := 83, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [.lpVal (addLiquidityShareValue s amount)], obj := [], mkt := { s with liquidity := s.liquidity + amount, lpSupply := s.lpSupply + addLiquidityShareValue s amount } } : M) := by
                simp (config := { maxSteps := 500000 }) only [exec, addLiquidityProgram, addLiquidityInit, step,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
                  MarketState.read, MarketState.balOf, MarketState.setBal, marketWrite12,
                  hsv, U128.ofU64_eq_zero_iff, hamt, hgtA, hlpBE, hbF, hmulcond, hneU, hgtS,
                  hVF, hLF, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                  Nat.reduceAdd]
              exact ⟨_, hrun, rfl, rfl, rfl⟩

end Spec
