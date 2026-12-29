import Spec.MoveVM

/-!
# `perps::market::deposit` (61 instructions)

Refined end-to-end against `Spec.exec`: `depositModel` (amount 0 check, account create/update, vault join).
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem deposit_u64_pos {x : UInt64} (h : x ≠ 0) : (0 : UInt64) < x := by
  rw [UInt64.lt_iff_toNat_lt]
  exact Nat.pos_of_ne_zero (fun hz => h (UInt64.toNat_inj.mp (by simpa using hz)))

def depositAccount (a : AccountState) (present : Bool) (amount : UInt64) : Except Err AccountState :=
  if present then
    if a.collateral + amount < a.collateral then .error .arithmeticOverflow
    else .ok { a with collateral := a.collateral + amount }
  else
    .ok { size := 0, isLong := true, entryPrice := 0, collateral := amount, fundingEntry := 0 }

def depositModel (s : MarketState) (a : AccountState) (present : Bool) (amount : UInt64) :
    Except Err (MarketState × AccountState) :=
  if amount = 0 then .error (.moveAbort 1)
  else
    match depositAccount a present amount with
    | .error e => .error e
    | .ok a' =>
      if s.vault + amount < s.vault then .error .arithmeticOverflow
      else .ok ({ s with vault := s.vault + amount }, a')

def depositProgram : List Ins :=
  [.immBorrowLoc 1, .coinValue, .stLoc 4,
   .copyLoc 4, .ldU64 0, .gt, .brFalse 8, .branch 14,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 1, .abort 1,
   .moveLoc 2, .freezeRef, .callSender, .stLoc 5,
   .copyLoc 0, .immBorrowField 6, .copyLoc 5, .tableContains, .brFalse 37,
   .copyLoc 0, .mutBorrowField 6, .copyLoc 5, .tableBorrow, .stLoc 3,
   .copyLoc 3, .immBorrowField 4, .readRef, .copyLoc 4, .add,
   .moveLoc 3, .mutBorrowField 4, .writeRef, .branch 47,
   .copyLoc 0, .mutBorrowField 6, .copyLoc 5,
   .ldU64 0, .ldTrue, .ldU64 0, .copyLoc 4, .ldU128 0, .packAccount, .tableAdd,
   .copyLoc 0, .mutBorrowField 7, .moveLoc 1, .coinIntoBalance, .balJoinField 7, .pop,
   .moveLoc 0, .freezeRef, .objectIdMarket,
   .moveLoc 5, .moveLoc 4, .packWithdrawn, .emitClosed, .ret]

def depositInit (s : MarketState) (a : AccountState) (present : Bool) (amount : UInt64) : M :=
  { pc := 0, locals := [.marketRef, .coin amount, .ctxRef, .uninit, .uninit, .uninit],
    stack := [], obj := [], mkt := s, acct := a, acctPresent := present }

set_option linter.unusedSimpArgs false in
theorem deposit_exec (s : MarketState) (a : AccountState) (present : Bool) (amount : UInt64) :
    match depositModel s a present amount with
    | .ok (s', a') =>
        ∃ m, exec depositProgram 80 (depositInit s a present amount) = .ok m ∧
          m.pc = 60 ∧ m.stack = [] ∧ m.mkt = s' ∧ m.acct = a' ∧ m.acctPresent = true
    | .error e => exec depositProgram 80 (depositInit s a present amount) = .err e := by
  by_cases hamt : amount = 0
  · subst hamt
    have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
    have hmod : depositModel s a present 0 = .error (.moveAbort 1) := by
      simp [depositModel]
    rw [hmod]
    simp (config := { maxSteps := 5000000 }) only [exec, depositProgram, depositInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hlt0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  · have hgtA : decide ((0 : UInt64) < amount) = true :=
      decide_eq_true (deposit_u64_pos hamt)
    cases present with
    | true =>
      by_cases hA : a.collateral + amount < a.collateral
      · have hAT : (a.collateral + amount < a.collateral) = True := eq_true hA
        have hmod : depositModel s a true amount = .error .arithmeticOverflow := by
          simp [depositModel, depositAccount, hamt, hAT]
        rw [hmod]
        simp (config := { maxSteps := 6000000 }) only [exec, depositProgram, depositInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          AccountState.read, AccountState.write, MarketState.read, MarketState.write,
          MarketState.balOf, MarketState.setBal, hgtA, hAT, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
      · have hAF : (a.collateral + amount < a.collateral) = False := eq_false hA
        by_cases hV : s.vault + amount < s.vault
        · have hVT : (s.vault + amount < s.vault) = True := eq_true hV
          have hmod : depositModel s a true amount = .error .arithmeticOverflow := by
            simp [depositModel, depositAccount, hamt, hAF, hVT]
          rw [hmod]
          simp (config := { maxSteps := 6000000 }) only [exec, depositProgram, depositInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            AccountState.read, AccountState.write, MarketState.read, MarketState.write,
            MarketState.balOf, MarketState.setBal, hgtA, hAF, hVT, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
        · have hVF : (s.vault + amount < s.vault) = False := eq_false hV
          have hmod : depositModel s a true amount =
              .ok ({ s with vault := s.vault + amount }, { a with collateral := a.collateral + amount }) := by
            simp [depositModel, depositAccount, hamt, hAF, hVF]
          rw [hmod]
          have hrun : exec depositProgram 80 (depositInit s a true amount) =
              .ok ({ pc := 60, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [], obj := [], mkt := { s with vault := s.vault + amount }, acct := { a with collateral := a.collateral + amount }, acctPresent := true } : M) := by
            simp (config := { maxSteps := 6000000 }) only [exec, depositProgram, depositInit, step,
              List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
              AccountState.read, AccountState.write, MarketState.read, MarketState.write,
              MarketState.balOf, MarketState.setBal, hgtA, hAF, hVF, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
          exact ⟨_, hrun, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      by_cases hV : s.vault + amount < s.vault
      · have hVT : (s.vault + amount < s.vault) = True := eq_true hV
        have hmod : depositModel s a false amount = .error .arithmeticOverflow := by
          simp [depositModel, depositAccount, hamt, hVT]
        rw [hmod]
        simp (config := { maxSteps := 6000000 }) only [exec, depositProgram, depositInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          AccountState.read, AccountState.write, MarketState.read, MarketState.write,
          MarketState.balOf, MarketState.setBal, hgtA, hVT, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
      · have hVF : (s.vault + amount < s.vault) = False := eq_false hV
        have hmod : depositModel s a false amount =
            .ok ({ s with vault := s.vault + amount },
              { size := 0, isLong := true, entryPrice := 0, collateral := amount, fundingEntry := 0 }) := by
          simp [depositModel, depositAccount, hamt, hVF]
        rw [hmod]
        have hrun : exec depositProgram 80 (depositInit s a false amount) =
            .ok ({ pc := 60, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [], obj := [], mkt := { s with vault := s.vault + amount }, acct := { size := 0, isLong := true, entryPrice := 0, collateral := amount, fundingEntry := 0 }, acctPresent := true } : M) := by
          simp (config := { maxSteps := 6000000 }) only [exec, depositProgram, depositInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            AccountState.read, AccountState.write, MarketState.read, MarketState.write,
            MarketState.balOf, MarketState.setBal, hgtA, hVF, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
        exact ⟨_, hrun, rfl, rfl, rfl, rfl, rfl⟩

end Spec
