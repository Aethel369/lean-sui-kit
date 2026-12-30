import Spec.Perps

namespace Spec
open Kit

def settleCloseProgram : List Ins :=
  [
.copyLoc 0,
   .immBorrowField 6,
   .copyLoc 1,
   .tableContains,
   .brFalse 6,
   .branch 12,
   .moveLoc 0,
   .pop,
   .moveLoc 3,
   .pop,
   .ldU64 5,
   .abort 5,
   .copyLoc 0,
   .immBorrowField 6,
   .copyLoc 1,
   .tableBorrow,
   .readRef,
   .stLoc 18,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .ldU64 0,
   .gt,
   .brFalse 25,
   .branch 31,
   .moveLoc 0,
   .pop,
   .moveLoc 3,
   .pop,
   .ldU64 13,
   .abort 13,
   .immBorrowLoc 18,
   .immBorrowField 1,
   .readRef,
   .brFalse 40,
   .copyLoc 0,
   .immBorrowField 4,
   .readRef,
   .stLoc 4,
   .branch 44,
   .copyLoc 0,
   .immBorrowField 5,
   .readRef,
   .stLoc 4,
   .moveLoc 4,
   .stLoc 8,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .moveLoc 8,
   .immBorrowLoc 18,
   .immBorrowField 3,
   .readRef,
   .callFundingOwed,
   .stLoc 15,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .immBorrowLoc 18,
   .immBorrowField 2,
   .readRef,
   .copyLoc 2,
   .immBorrowLoc 18,
   .immBorrowField 1,
   .readRef,
   .callPnl,
   .stLoc 12,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .copyLoc 2,
   .immBorrowLoc 18,
   .immBorrowField 2,
   .readRef,
   .immBorrowLoc 18,
   .immBorrowField 1,
   .readRef,
   .callPnl,
   .stLoc 13,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .moveLoc 2,
   .callNotional,
   .copyLoc 0,
   .immBorrowField 9,
   .readRef,
   .castU128,
   .mul,
   .ldConst128 (U128.ofNat 10000),
   .div,
   .castU64,
   .stLoc 10,
   .copyLoc 0,
   .mutBorrowField 7,
   .immBorrowLoc 18,
   .immBorrowField 4,
   .readRef,
   .balSplitField 7,
   .stLoc 19,
   .copyLoc 12,
   .ldU64 0,
   .gt,
   .brFalse 124,
   .copyLoc 0,
   .immBorrowField 8,
   .balValueField 8,
   .copyLoc 12,
   .ge,
   .brFalse 111,
   .branch 117,
   .moveLoc 0,
   .pop,
   .moveLoc 3,
   .pop,
   .ldU64 8,
   .abort 8,
   .mutBorrowLoc 19,
   .copyLoc 0,
   .mutBorrowField 8,
   .copyLoc 12,
   .balSplitField 8,
   .balJoin,
   .pop,
   .moveLoc 13,
   .castU128,
   .moveLoc 15,
   .castU128,
   .add,
   .stLoc 9,
   .copyLoc 9,
   .immBorrowLoc 19,
   .balValue,
   .castU128,
   .gt,
   .brFalse 140,
   .immBorrowLoc 19,
   .balValue,
   .stLoc 5,
   .branch 143,
   .moveLoc 9,
   .castU64,
   .stLoc 5,
   .moveLoc 5,
   .stLoc 16,
   .copyLoc 16,
   .ldU64 0,
   .gt,
   .brFalse 156,
   .copyLoc 0,
   .mutBorrowField 8,
   .mutBorrowLoc 19,
   .moveLoc 16,
   .balSplit,
   .balJoinField 8,
   .pop,
   .copyLoc 10,
   .immBorrowLoc 19,
   .balValue,
   .gt,
   .brFalse 165,
   .immBorrowLoc 19,
   .balValue,
   .stLoc 6,
   .branch 167,
   .moveLoc 10,
   .stLoc 6,
   .moveLoc 6,
   .stLoc 11,
   .copyLoc 11,
   .ldU64 0,
   .gt,
   .brFalse 180,
   .copyLoc 0,
   .mutBorrowField 10,
   .mutBorrowLoc 19,
   .moveLoc 11,
   .balSplit,
   .balJoinField 10,
   .pop,
   .immBorrowLoc 18,
   .immBorrowField 1,
   .readRef,
   .brFalse 195,
   .copyLoc 0,
   .immBorrowField 0,
   .readRef,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .sub,
   .copyLoc 0,
   .mutBorrowField 0,
   .writeRef,
   .branch 205,
   .copyLoc 0,
   .immBorrowField 1,
   .readRef,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .sub,
   .copyLoc 0,
   .mutBorrowField 1,
   .writeRef,
   .copyLoc 0,
   .mutBorrowField 6,
   .copyLoc 1,
   .tableBorrow,
   .stLoc 7,
   .ldU64 0,
   .copyLoc 7,
   .mutBorrowField 0,
   .writeRef,
   .ldU64 0,
   .copyLoc 7,
   .mutBorrowField 2,
   .writeRef,
   .ldU64 0,
   .copyLoc 7,
   .mutBorrowField 4,
   .writeRef,
   .ldU128 0,
   .moveLoc 7,
   .mutBorrowField 3,
   .writeRef,
   .immBorrowLoc 19,
   .balValue,
   .stLoc 17,
   .moveLoc 19,
   .moveLoc 3,
   .coinFromBalance,
   .stLoc 14,
   .moveLoc 0,
   .freezeRef,
   .objectIdMarket,
   .moveLoc 1,
   .immBorrowLoc 18,
   .immBorrowField 0,
   .readRef,
   .moveLoc 12,
   .moveLoc 17,
   .packClosed,
   .emitClosed,
   .moveLoc 14,
   .ret]

def runN (c : List Ins) : Nat → M → Option M
  | 0, m => some m
  | k + 1, m =>
    match step c m with
    | .yield m' => runN c k m'
    | _ => none

theorem runN_add {c : List Ins} :
    ∀ (k1 k2 : Nat) (m m1 m2 : M), runN c k1 m = some m1 → runN c k2 m1 = some m2 →
      runN c (k1 + k2) m = some m2 := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 m m1 m2 h1 h2
    simp only [runN, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | succ k ih =>
    intro k2 m m1 m2 h1 h2
    simp only [runN] at h1
    cases hst : step c m with
    | yield m' =>
      rw [hst] at h1
      have h := ih k2 m' m1 m2 h1 h2
      rw [show k + 1 + k2 = (k + k2) + 1 by omega]
      simp only [runN, hst]
      exact h
    | done _ => rw [hst] at h1; simp at h1
    | err _ => rw [hst] at h1; simp at h1

theorem runN_exec_ok {c : List Ins} :
    ∀ (k : Nat) (m m' m'' : M), runN c k m = some m' → step c m' = .done m'' →
      ∀ F, k + 1 ≤ F → exec c F m = .ok m'' := by
  intro k
  induction k with
  | zero =>
    intro m m' m'' h hst F hF
    simp only [runN, Option.some.injEq] at h
    subst h
    cases F with
    | zero => omega
    | succ F' =>
      simp only [exec, hst]
  | succ k ih =>
    intro m m' m'' h hst F hF
    simp only [runN] at h
    cases hstep : step c m with
    | yield m1 =>
      rw [hstep] at h
      cases F with
      | zero => omega
      | succ F' =>
        simp only [exec, hstep]
        exact ih m1 m' m'' h hst F' (by omega)
    | done _ => rw [hstep] at h; simp at h
    | err _ => rw [hstep] at h; simp at h

theorem runN_exec_err {c : List Ins} :
    ∀ (k : Nat) (m m' : M) (e : Err), runN c k m = some m' → step c m' = .err e →
      ∀ F, k + 1 ≤ F → exec c F m = .err e := by
  intro k
  induction k with
  | zero =>
    intro m m' e h hst F hF
    simp only [runN, Option.some.injEq] at h
    subst h
    cases F with
    | zero => omega
    | succ F' =>
      simp only [exec, hst]
  | succ k ih =>
    intro m m' e h hst F hF
    simp only [runN] at h
    cases hstep : step c m with
    | yield m1 =>
      rw [hstep] at h
      cases F with
      | zero => omega
      | succ F' =>
        simp only [exec, hstep]
        exact ih m1 m' e h hst F' (by omega)
    | done _ => rw [hstep] at h; simp at h
    | err _ => rw [hstep] at h; simp at h


theorem if_not_eq_true_of_true {α : Type} {x : Bool} {a b : α} (h : x = true) :
    (if (!x) = true then a else b) = b := by simp [h]

theorem if_not_eq_true_of_false {α : Type} {x : Bool} {a b : α} (h : x = false) :
    (if (!x) = true then a else b) = a := by simp [h]

theorem ite_not_true {α : Type} (a b : α) : (if (!true) = true then a else b) = b := by simp

theorem ite_not_false {α : Type} (a b : α) : (if (!false) = true then a else b) = a := by simp

def scGain (a : AccountState) (price : UInt64) : UInt64 :=
  pnlResult a.size a.entryPrice price a.isLong

def scLoss (a : AccountState) (price : UInt64) : UInt64 :=
  pnlResult a.size price a.entryPrice a.isLong

def scOwed (s : MarketState) (a : AccountState) : UInt64 :=
  fundingOwedResult a.size (settleAccNow s a) a.fundingEntry

def scFee (s : MarketState) (a : AccountState) (price : UInt64) : UInt64 :=
  (U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
    (U128.ofNat 10000)).toU64

def scDebit (loss owed : UInt64) : U128 :=
  U128.add (U128.ofU64 loss) (U128.ofU64 owed)

def scPay (loss owed settle : UInt64) : UInt64 :=
  if U128.ofU64 settle < scDebit loss owed then settle else (scDebit loss owed).toU64

def scFeeEff (fee settle : UInt64) : UInt64 :=
  if settle < fee then settle else fee

def scInitLocals (price : UInt64) : List Operand :=
  [.marketRef, .addr, .u64 price, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit]

def scEntry (s : MarketState) (a : AccountState) (present : Bool) (price : UInt64) : M :=
  { pc := 0, locals := scInitLocals price, stack := [], obj := [], mkt := s, acctPresent := present, acct := a }

def scGuardLocals (price : UInt64) : List Operand :=
  [.marketRef, .addr, .u64 price, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .acctVal, .uninit]

def scState (pc : Nat) (mkt : MarketState) (a : AccountState) (locals : List Operand) : M :=
  { pc := pc, locals := locals, stack := [], obj := [], mkt := mkt, acctPresent := true, acct := a }

def scAfterGuard (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  scState 31 s a (scGuardLocals price)

def scCalcLocals (s : MarketState) (a : AccountState) (price : UInt64) : List Operand :=
  [.marketRef, .addr, .u64 price, .ctxRef, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .u64 (scGain a price), .u64 (scLoss a price), .uninit, .u64 (scOwed s a), .uninit, .uninit, .acctVal, .uninit]

def scAfterCalc (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  scState 79 s a (scCalcLocals s a price)

def scBase (a : AccountState) (price : UInt64)
    (l5 l6 l9 l10 l11 l13 l15 l16 l19 : Operand) : List Operand :=
  [.marketRef, .addr, .uninit, .ctxRef, .uninit, l5, l6, .uninit, .uninit, l9, l10, l11, .u64 (scGain a price), l13, .uninit, l15, l16, .uninit, .acctVal, l19]

def scFeeLocals (s : MarketState) (a : AccountState) (price : UInt64) : List Operand :=
  scBase a price .uninit .uninit .uninit (.u64 (scFee s a price)) .uninit
    (.u64 (scLoss a price)) (.u64 (scOwed s a)) .uninit (.bal a.collateral)

def scAfterFee (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  scState 100 { s with vault := s.vault - a.collateral } a (scFeeLocals s a price)

def scAfterGainZero (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  { scAfterFee s a price with pc := 124 }

def scGainPosLocals (s : MarketState) (a : AccountState) (price : UInt64) : List Operand :=
  scBase a price .uninit .uninit .uninit (.u64 (scFee s a price)) .uninit
    (.u64 (scLoss a price)) (.u64 (scOwed s a)) .uninit (.bal (a.collateral + scGain a price))

def scAfterGainPos (s : MarketState) (a : AccountState) (price : UInt64) : M :=
  scState 124 { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price } a
    (scGainPosLocals s a price)

def scPayEntry (mkt : MarketState) (s : MarketState) (a : AccountState) (price settleAmt : UInt64) : M :=
  scState 124 mkt a (scBase a price .uninit .uninit .uninit (.u64 (scFee s a price)) .uninit
    (.u64 (scLoss a price)) (.u64 (scOwed s a)) .uninit (.bal settleAmt))

def scAfterPay (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle : UInt64)
    (l9 : Operand) : M :=
  scState 143 mkt a (scBase a price (.u64 (scPay (scLoss a price) (scOwed s a) settle)) .uninit l9
    (.u64 (scFee s a price)) .uninit .uninit .uninit .uninit (.bal settle))

def scAfterJoinZero (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle : UInt64)
    (l9 : Operand) : M :=
  scState 156 mkt a (scBase a price .uninit .uninit l9 (.u64 (scFee s a price)) .uninit .uninit .uninit
    (.u64 0) (.bal settle))

def scAfterJoinPos (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle : UInt64)
    (l9 : Operand) : M :=
  scState 156 { mkt with liquidity := mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle } a
    (scBase a price .uninit .uninit l9 (.u64 (scFee s a price)) .uninit .uninit .uninit .uninit
      (.bal (settle - scPay (scLoss a price) (scOwed s a) settle)))

def scFeeEffEntry (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l16 : Operand) : M :=
  scState 156 mkt a (scBase a price .uninit .uninit l9 (.u64 (scFee s a price)) .uninit .uninit .uninit
    l16 (.bal settle1))

def scAfterFeeEffTrue (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l16 : Operand) : M :=
  scState 169 mkt a (scBase a price .uninit .uninit l9 (.u64 (scFee s a price))
    (.u64 (scFeeEff (scFee s a price) settle1)) .uninit .uninit l16 (.bal settle1))

def scAfterFeeEffFalse (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l16 : Operand) : M :=
  scState 169 mkt a (scBase a price .uninit .uninit l9 .uninit
    (.u64 (scFeeEff (scFee s a price) settle1)) .uninit .uninit l16 (.bal settle1))

def scCloseStepEntry (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64) : M :=
  scState 169 mkt a (scBase a price .uninit .uninit l9 l10 (.u64 feeEff) .uninit .uninit l16
    (.bal settle1))

def scAfterCloseStepPos (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64) : M :=
  scState 205 { mkt with
    insurance := mkt.insurance + feeEff,
    longSize := if a.isLong then mkt.longSize - a.size else mkt.longSize,
    shortSize := if a.isLong then mkt.shortSize else mkt.shortSize - a.size } a
    (scBase a price .uninit .uninit l9 l10 .uninit .uninit .uninit l16 (.bal (settle1 - feeEff)))

def scAfterCloseStepZero (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64) : M :=
  scState 205 { mkt with
    longSize := if a.isLong then mkt.longSize - a.size else mkt.longSize,
    shortSize := if a.isLong then mkt.shortSize else mkt.shortSize - a.size } a
    (scBase a price .uninit .uninit l9 l10 (.u64 feeEff) .uninit .uninit l16 (.bal settle1))

def scFinishLocals (l5 l6 l9 l10 l11 l13 l15 l16 : Operand) : List Operand :=
  [.uninit, .uninit, .uninit, .uninit, .uninit, l5, l6, .uninit, .uninit, l9,
   l10, l11, .uninit, l13, .uninit, l15, l16, .uninit, .acctVal, .uninit]

def scFinishOut (mkt : MarketState) (a : AccountState)
    (l5 l6 l9 l10 l11 l13 l15 l16 : Operand) (settle2 : UInt64) : M :=
  { pc := 245, locals := scFinishLocals l5 l6 l9 l10 l11 l13 l15 l16, stack := [.coin settle2],
    obj := [], mkt := mkt, acctPresent := true, acct := settleCloseAcct a }


set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem guard_ok (s : MarketState) (a : AccountState) (price : UInt64) (hpos : 0 < a.size) :
    runN settleCloseProgram 19 (scEntry s a true price) = some (scAfterGuard s a price) := by
  have hgb : decide ((0 : UInt64) < a.size) = true := decide_eq_true hpos
  rw [settleCloseProgram]
  simp (config := { maxSteps := 5000000 }) only [runN, step, scEntry, scAfterGuard, scInitLocals, scGuardLocals, scState,
    MarketState.read, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hgb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem calc_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hsafe : fundingOwedSafe a.size (settleAccNow s a) a.fundingEntry) :
    runN settleCloseProgram (if a.isLong then 44 else 43) (scAfterGuard s a price)
      = some (scAfterCalc s a price) := by
  unfold settleAccNow at hsafe
  cases ha : a.isLong
  · simp only [ha, Bool.false_eq_true, ite_false] at hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hsafe
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterGuard, scAfterCalc, scGuardLocals, scState,
      scCalcLocals, scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]
  · simp only [ha, ite_true] at hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hsafe
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterGuard, scAfterCalc, scGuardLocals, scState,
      scCalcLocals, scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem fee_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hcoll : a.collateral ≤ s.vault)
    (hmul : notionalResult a.size price ≠ 0 →
      U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) = U128.ofU64 s.openFeeBps) :
    runN settleCloseProgram 21 (scAfterCalc s a price) = some (scAfterFee s a price) := by
  have hT : (a.collateral ≤ s.vault) = True := eq_true hcoll
  have h10 : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  have h10F : (U128.ofNat 10000 = 0) = False := eq_false h10
  by_cases hN : notionalResult a.size price = 0
  · have hNF : (notionalResult a.size price = 0) = True := eq_true hN
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterCalc, scAfterFee, scCalcLocals, scState,
      scFeeLocals, scBase, scGain, scLoss, scOwed, scFee, settleAccNow,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hT, h10F, hNF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, U128.zero_mul, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]
    rw [hN, U128.zero_mul]
  · have hNf : (notionalResult a.size price = 0) = False := eq_false hN
    have hM : (U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) = U128.ofU64 s.openFeeBps) = True := eq_true (hmul hN)
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterCalc, scAfterFee, scCalcLocals, scState,
      scFeeLocals, scBase, scGain, scLoss, scOwed, scFee, settleAccNow,
      MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hT, h10F, hNf, hM, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem gain_zero_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hgain : scGain a price = 0) :
    runN settleCloseProgram 4 (scAfterFee s a price) = some (scAfterGainZero s a price) := by
  have hgb : decide ((0 : UInt64) < scGain a price) = false := by rw [hgain]; rfl
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterFee, scAfterGainZero, scFeeLocals, scBase, scState,
    MarketState.read, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hgb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem gain_pos_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hpos : 0 < scGain a price) (hle : scGain a price ≤ s.liquidity)
    (hno : ¬ (a.collateral + scGain a price < a.collateral)) :
    runN settleCloseProgram 18 (scAfterFee s a price) = some (scAfterGainPos s a price) := by
  have hgb : decide ((0 : UInt64) < scGain a price) = true := decide_eq_true hpos
  have hleb : decide (scGain a price ≤ s.liquidity) = true := decide_eq_true hle
  have hleT : (scGain a price ≤ s.liquidity) = True := eq_true hle
  have hnoF : (a.collateral + scGain a price < a.collateral) = False := eq_false hno
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterFee, scAfterGainPos, scFeeLocals, scState,
    scGainPosLocals, scBase, MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hgb, hleb, hleT, hnoF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem pay_settle_ok (mkt s : MarketState) (a : AccountState) (price settle : UInt64)
    (hd : decide (U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)) = true) :
    runN settleCloseProgram 16 (scPayEntry mkt s a price settle)
      = some (scAfterPay mkt s a price settle (.u128 (scDebit (scLoss a price) (scOwed s a)))) := by
  rw [scDebit] at hd
  have hT : (U128.ofU64 settle < (U128.ofU64 (scLoss a price)).add (U128.ofU64 (scOwed s a))) = True :=
    eq_true (of_decide_eq_true hd)
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scPayEntry, scAfterPay, scBase, scState,
    scDebit, scPay, settleAccNow, MarketState.read, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hd, hT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, U128.addOverflow_ofU64, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem pay_debit_ok (mkt s : MarketState) (a : AccountState) (price settle : UInt64)
    (hd : decide (U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)) = false) :
    runN settleCloseProgram 15 (scPayEntry mkt s a price settle)
      = some (scAfterPay mkt s a price settle .uninit) := by
  rw [scDebit] at hd
  have hT : (U128.ofU64 settle < (U128.ofU64 (scLoss a price)).add (U128.ofU64 (scOwed s a))) = False :=
    eq_false (of_decide_eq_false hd)
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scPayEntry, scAfterPay, scBase, scState,
    scDebit, scPay, settleAccNow, MarketState.read, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hd, hT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, U128.addOverflow_ofU64, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem join_zero_ok (mkt s : MarketState) (a : AccountState) (price settle : UInt64) (l9 : Operand)
    (hd : decide ((0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle) = false) :
    runN settleCloseProgram 6 (scAfterPay mkt s a price settle l9)
      = some (scAfterJoinZero mkt s a price settle l9) := by
  have h00 : decide ((0 : UInt64) < 0) = false := by decide
  have hpay : scPay (scLoss a price) (scOwed s a) settle = 0 := by
    have h : ¬ ((0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle) := of_decide_eq_false hd
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_zero]
    omega
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterPay, scAfterJoinZero, scBase, scState,
    MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpay, hd, h00, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem join_pos_ok (mkt s : MarketState) (a : AccountState) (price settle : UInt64) (l9 : Operand)
    (hd : decide ((0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle) = true)
    (hle : scPay (scLoss a price) (scOwed s a) settle ≤ settle)
    (hno : ¬ (mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle < mkt.liquidity)) :
    runN settleCloseProgram 13 (scAfterPay mkt s a price settle l9)
      = some (scAfterJoinPos mkt s a price settle l9) := by
  have hleT : (scPay (scLoss a price) (scOwed s a) settle ≤ settle) = True := eq_true hle
  have hnoF : (mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle < mkt.liquidity) = False :=
    eq_false hno
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scAfterPay, scAfterJoinPos, scBase, scState,
    MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hleT, hnoF, hd, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem feeEff_low_ok (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l16 : Operand) (hd : decide (settle1 < scFee s a price) = true) :
    runN settleCloseProgram 11 (scFeeEffEntry mkt s a price settle1 l9 l16)
      = some (scAfterFeeEffTrue mkt s a price settle1 l9 l16) := by
  have hle : settle1 < scFee s a price := of_decide_eq_true hd
  have hT : (settle1 < scFee s a price) = True := eq_true hle
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scFeeEffEntry, scAfterFeeEffTrue, scBase, scState,
    scFeeEff, MarketState.read, AccountState.read, AccountState.write, MarketState.balOf,
    MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hd, hT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem feeEff_high_ok (mkt : MarketState) (s : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l16 : Operand) (hd : decide (settle1 < scFee s a price) = false) :
    runN settleCloseProgram 9 (scFeeEffEntry mkt s a price settle1 l9 l16)
      = some (scAfterFeeEffFalse mkt s a price settle1 l9 l16) := by
  have hgt : ¬ (settle1 < scFee s a price) := of_decide_eq_false hd
  have hT : (settle1 < scFee s a price) = False := eq_false hgt
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scFeeEffEntry, scAfterFeeEffFalse, scBase, scState,
    scFeeEff, MarketState.read, AccountState.read, AccountState.write, MarketState.balOf,
    MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hd, hT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_pos_ok (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = true)
    (hle : feeEff ≤ settle1)
    (hno : ¬ (mkt.insurance + feeEff < mkt.insurance))
    (hsz : if a.isLong then ¬ (mkt.longSize < a.size) else ¬ (mkt.shortSize < a.size)) :
    runN settleCloseProgram (if a.isLong then 26 else 25)
        (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      = some (scAfterCloseStepPos mkt a price settle1 l9 l10 l16 feeEff) := by
  have hleT : (feeEff ≤ settle1) = True := eq_true hle
  have hnoF : (mkt.insurance + feeEff < mkt.insurance) = False := eq_false hno
  cases ha : a.isLong with
  | true =>
    have hsz' : ¬ (mkt.longSize < a.size) := by simpa [ha] using hsz
    have hszF : (mkt.longSize < a.size) = False := eq_false hsz' 
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scCloseStepEntry, scAfterCloseStepPos,
      scBase, scState, MarketState.read, MarketState.write, AccountState.read, AccountState.write, MarketState.balOf,
      MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, ha, hfee, hleT, hnoF, hszF, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]
  | false =>
    have hsz' : ¬ (mkt.shortSize < a.size) := by simpa [ha] using hsz
    have hszF : (mkt.shortSize < a.size) = False := eq_false hsz' 
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scCloseStepEntry, scAfterCloseStepPos,
      scBase, scState, MarketState.read, MarketState.write, AccountState.read, AccountState.write, MarketState.balOf,
      MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, ha, hfee, hleT, hnoF, hszF, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_zero_ok (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = false)
    (hsz : if a.isLong then ¬ (mkt.longSize < a.size) else ¬ (mkt.shortSize < a.size)) :
    runN settleCloseProgram (if a.isLong then 19 else 18)
        (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      = some (scAfterCloseStepZero mkt a price settle1 l9 l10 l16 feeEff) := by
  cases ha : a.isLong with
  | true =>
    have hsz' : ¬ (mkt.longSize < a.size) := by simpa [ha] using hsz
    have hszF : (mkt.longSize < a.size) = False := eq_false hsz' 
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scCloseStepEntry, scAfterCloseStepZero,
      scBase, scState, MarketState.read, MarketState.write, AccountState.read, AccountState.write, MarketState.balOf,
      MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, ha, hfee, hszF, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]
  | false =>
    have hsz' : ¬ (mkt.shortSize < a.size) := by simpa [ha] using hsz
    have hszF : (mkt.shortSize < a.size) = False := eq_false hsz' 
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [runN, step, scCloseStepEntry, scAfterCloseStepZero,
      scBase, scState, MarketState.read, MarketState.write, AccountState.read, AccountState.write, MarketState.balOf,
      MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, ha, hfee, hszF, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem finish_ok (mkt : MarketState) (a : AccountState) (price settle2 : UInt64)
    (l5 l6 l9 l10 l11 l13 l15 l16 : Operand) :
    runN settleCloseProgram 40 (scState 205 mkt a (scBase a price l5 l6 l9 l10 l11 l13 l15 l16 (.bal settle2)))
      = some (scFinishOut mkt a l5 l6 l9 l10 l11 l13 l15 l16 settle2) := by
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, scState, scBase, scFinishOut, scFinishLocals,
    settleCloseAcct, MarketState.read, MarketState.write, AccountState.read, AccountState.write,
    MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

def reachesErr (c : List Ins) (k : Nat) (m : M) (e : Err) : Prop :=
  match runN c k m with
  | some m' => step c m' = .err e
  | none => False

theorem reachesErr_exec {c : List Ins} {k : Nat} {m : M} {e : Err}
    (h : reachesErr c k m e) :
    ∀ F, k + 1 ≤ F → exec c F m = .err e := by
  unfold reachesErr at h
  cases hrun : runN c k m with
  | none => simp [hrun] at h
  | some m' =>
    simp only [hrun] at h
    exact runN_exec_err k m m' e hrun h

theorem reachesErr_runN_add {c : List Ins} {k1 k2 : Nat} {m m1 : M} {e : Err}
    (h1 : runN c k1 m = some m1) (h2 : reachesErr c k2 m1 e) :
    reachesErr c (k1 + k2) m e := by
  unfold reachesErr at h2 ⊢
  cases hrun : runN c k2 m1 with
  | none => simp [hrun] at h2
  | some m' =>
    simp only [hrun] at h2
    have hadd := runN_add k1 k2 m m1 m' h1 hrun
    simp only [hadd, h2]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem calc_overflow (s : MarketState) (a : AccountState) (price : UInt64)
    (hnot : ¬ fundingOwedSafe a.size (settleAccNow s a) a.fundingEntry) :
    reachesErr settleCloseProgram (if a.isLong then 18 else 17) (scAfterGuard s a price)
      .arithmeticOverflow := by
  unfold settleAccNow at hnot
  cases ha : a.isLong
  · simp only [ha, Bool.false_eq_true, ite_false] at hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnot
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterGuard, scGuardLocals, scState,
      scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]
  · simp only [ha, ite_true] at hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnot
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterGuard, scGuardLocals, scState,
      scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

theorem scp_245 : settleCloseProgram[245]? = some .ret := by decide

theorem scPay_le_settle (loss owed settle : UInt64) : scPay loss owed settle ≤ settle := by
  unfold scPay
  by_cases h : U128.ofU64 settle < scDebit loss owed
  · simp only [h, ite_true]
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_refl settle.toNat
  · simp only [h, ite_false]
    have hv : (scDebit loss owed).val ≤ settle.toNat := by
      have h1 : ¬ (U128.ofU64 settle).val < (scDebit loss owed).val := by
        intro hlt
        exact h (Fin.lt_def.mpr hlt)
      have h2 : (scDebit loss owed).val ≤ (U128.ofU64 settle).val := Nat.le_of_not_lt h1
      simpa [U128.ofU64_val] using h2
    rw [U128.toU64, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']
    have hlt : settle.toNat < 2 ^ 64 := UInt64.toNat_lt settle
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hv hlt)]
    exact hv

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem guard_abort5_ok (s : MarketState) (a : AccountState) (price : UInt64) :
    reachesErr settleCloseProgram 10 (scEntry s a false price) (.moveAbort 5) := by
  rw [settleCloseProgram]
  simp (config := { maxSteps := 5000000 }) only [reachesErr, runN, step, scEntry, scInitLocals,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem guard_abort13_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hzero : a.size = 0) :
    reachesErr settleCloseProgram 23 (scEntry s a true price) (.moveAbort 13) := by
  have hgb : decide ((0 : UInt64) < a.size) = false := by rw [hzero]; rfl
  rw [settleCloseProgram]
  simp (config := { maxSteps := 5000000 }) only [reachesErr, runN, step, scEntry, scInitLocals,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd, hgb,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem fee_mul_err_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hn : notionalResult a.size price ≠ 0)
    (hbad : U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
      (notionalResult a.size price) ≠ U128.ofU64 s.openFeeBps) :
    reachesErr settleCloseProgram 9 (scAfterCalc s a price) .arithmeticOverflow := by
  have hnF : (notionalResult a.size price = 0) = False := eq_false hn
  have hbadF : (U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
      (notionalResult a.size price) = U128.ofU64 s.openFeeBps) = False := eq_false hbad
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterCalc, scCalcLocals,
    scState, scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hnF, hbadF, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem fee_vault_err_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hlt : s.vault < a.collateral)
    (hmul : notionalResult a.size price ≠ 0 →
      U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) = U128.ofU64 s.openFeeBps) :
    reachesErr settleCloseProgram 19 (scAfterCalc s a price) (.moveAbort 0x2000b) := by
  have hle : ¬ (a.collateral ≤ s.vault) := by
    intro h
    have h1 := UInt64.le_iff_toNat_le.mp h
    have h2 := UInt64.lt_iff_toNat_lt.mp hlt
    omega
  have hleF : (a.collateral ≤ s.vault) = False := eq_false hle
  have h10 : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  have h10F : (U128.ofNat 10000 = 0) = False := eq_false h10
  by_cases hN : notionalResult a.size price = 0
  · have hNF : (notionalResult a.size price = 0) = True := eq_true hN
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterCalc, scCalcLocals,
      scState, scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read, MarketState.balOf,
      MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hNF, hleF, h10F, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, U128.zero_mul, Nat.reduceAdd,
      ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]
  · have hNf : (notionalResult a.size price = 0) = False := eq_false hN
    have hM : (U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) = U128.ofU64 s.openFeeBps) = True := eq_true (hmul hN)
    rw [settleCloseProgram]
    simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterCalc, scCalcLocals,
      scState, scGain, scLoss, scOwed, settleAccNow, MarketState.read, AccountState.read, MarketState.balOf,
      MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hNf, hM, hleF, h10F, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
      if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem gain_abort8_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hpos : 0 < scGain a price) (hgt : s.liquidity < scGain a price) :
    reachesErr settleCloseProgram 15 (scAfterFee s a price) (.moveAbort 8) := by
  have hgb : decide ((0 : UInt64) < scGain a price) = true := decide_eq_true hpos
  have hnle : ¬ (scGain a price ≤ s.liquidity) := by
    intro h
    have h1 := UInt64.le_iff_toNat_le.mp h
    have h2 := UInt64.lt_iff_toNat_lt.mp hgt
    omega
  have hleb : decide (scGain a price ≤ s.liquidity) = false := decide_eq_false_iff_not.mpr hnle
  have hleF : (scGain a price ≤ s.liquidity) = False := eq_false hnle
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterFee, scFeeLocals, scBase,
    scState, MarketState.read, AccountState.read, MarketState.balOf, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hgb, hleb, hleF, decide_true, decide_false, ite_true,
    ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem gain_overflow_err_ok (s : MarketState) (a : AccountState) (price : UInt64)
    (hpos : 0 < scGain a price) (hle : scGain a price ≤ s.liquidity)
    (hov : a.collateral + scGain a price < a.collateral) :
    reachesErr settleCloseProgram 16 (scAfterFee s a price) .arithmeticOverflow := by
  have hgb : decide ((0 : UInt64) < scGain a price) = true := decide_eq_true hpos
  have hleb : decide (scGain a price ≤ s.liquidity) = true := decide_eq_true hle
  have hleT : (scGain a price ≤ s.liquidity) = True := eq_true hle
  have hovT : (a.collateral + scGain a price < a.collateral) = True := eq_true hov
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterFee, scFeeLocals, scBase,
    scState, MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hgb, hleb, hleT, hovT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem join_overflow_err_ok (mkt s : MarketState) (a : AccountState) (price settle : UInt64)
    (l9 : Operand)
    (hd : decide ((0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle) = true)
    (hle : scPay (scLoss a price) (scOwed s a) settle ≤ settle)
    (hov : mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle < mkt.liquidity) :
    reachesErr settleCloseProgram 11 (scAfterPay mkt s a price settle l9) .arithmeticOverflow := by
  have hleT : (scPay (scLoss a price) (scOwed s a) settle ≤ settle) = True := eq_true hle
  have hovT : (mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle < mkt.liquidity) = True :=
    eq_true hov
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scAfterPay, scBase, scState,
    MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hd, hleT, hovT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_ins_err_ok (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = true)
    (hle : feeEff ≤ settle1)
    (hov : mkt.insurance + feeEff < mkt.insurance) :
    reachesErr settleCloseProgram 9 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      .arithmeticOverflow := by
  have hleT : (feeEff ≤ settle1) = True := eq_true hle
  have hovT : (mkt.insurance + feeEff < mkt.insurance) = True := eq_true hov
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scCloseStepEntry, scBase, scState,
    MarketState.read, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hfee, hleT, hovT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_sub_long_pos_err (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = true) (hle : feeEff ≤ settle1)
    (hnins : ¬ (mkt.insurance + feeEff < mkt.insurance))
    (ha : a.isLong = true) (hlt : mkt.longSize < a.size) :
    reachesErr settleCloseProgram 21 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      .arithmeticOverflow := by
  have hleT : (feeEff ≤ settle1) = True := eq_true hle
  have hninsF : (mkt.insurance + feeEff < mkt.insurance) = False := eq_false hnins
  have hltT : (mkt.longSize < a.size) = True := eq_true hlt
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scCloseStepEntry, scBase, scState,
    MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hfee, hleT, hninsF, ha, hltT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_sub_short_pos_err (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = true) (hle : feeEff ≤ settle1)
    (hnins : ¬ (mkt.insurance + feeEff < mkt.insurance))
    (ha : a.isLong = false) (hlt : mkt.shortSize < a.size) :
    reachesErr settleCloseProgram 21 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      .arithmeticOverflow := by
  have hleT : (feeEff ≤ settle1) = True := eq_true hle
  have hninsF : (mkt.insurance + feeEff < mkt.insurance) = False := eq_false hnins
  have hltT : (mkt.shortSize < a.size) = True := eq_true hlt
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scCloseStepEntry, scBase, scState,
    MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hfee, hleT, hninsF, ha, hltT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_sub_long_zero_err (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = false)
    (ha : a.isLong = true) (hlt : mkt.longSize < a.size) :
    reachesErr settleCloseProgram 14 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      .arithmeticOverflow := by
  have hltT : (mkt.longSize < a.size) = True := eq_true hlt
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scCloseStepEntry, scBase, scState,
    MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hfee, ha, hltT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem closeStep_sub_short_zero_err (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64)
    (hfee : decide ((0 : UInt64) < feeEff) = false)
    (ha : a.isLong = false) (hlt : mkt.shortSize < a.size) :
    reachesErr settleCloseProgram 14 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      .arithmeticOverflow := by
  have hltT : (mkt.shortSize < a.size) = True := eq_true hlt
  rw [settleCloseProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, scCloseStepEntry, scBase, scState,
    MarketState.read, MarketState.write, AccountState.read, MarketState.balOf, MarketState.setBal,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hfee, ha, hltT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

def RunOutcome (a : AccountState) (B : Nat) (m : M) (res : Except Err (MarketState × UInt64)) : Prop :=
  match res with
  | .ok (mkt', pay) =>
      ∃ (k : Nat) (m' : M), k ≤ B ∧ runN settleCloseProgram k m = some m' ∧
        m'.pc = 245 ∧ m'.stack = [.coin pay] ∧ m'.mkt = mkt' ∧ m'.acct = settleCloseAcct a
  | .error e => ∃ k : Nat, k ≤ B ∧ reachesErr settleCloseProgram k m e

def ExecOutcome (a : AccountState) (m : M) (res : Except Err (MarketState × UInt64)) : Prop :=
  match res with
  | .ok (mkt', pay) =>
      ∃ m', exec settleCloseProgram 246 m = .ok m' ∧
        m'.pc = 245 ∧ m'.stack = [.coin pay] ∧ m'.mkt = mkt' ∧ m'.acct = settleCloseAcct a
  | .error e => exec settleCloseProgram 246 m = .err e

set_option linter.unusedSimpArgs false in
theorem exec_ok_246 (k : Nat) (m m' : M)
    (h : runN settleCloseProgram k m = some m') (hk : k + 1 ≤ 246) (hpc : m'.pc = 245) :
    exec settleCloseProgram 246 m = .ok m' := by
  have hins : settleCloseProgram[m'.pc]? = some .ret := by rw [hpc]; exact scp_245
  have hdone : step settleCloseProgram m' = .done m' := by simp only [step, hins]
  exact runN_exec_ok k m m' m' h hdone 246 hk

set_option linter.unusedSimpArgs false in
theorem tail_finish_run (k : Nat) (m0 : M) (mkt : MarketState) (a : AccountState)
    (price settle2 : UInt64) (l9 l10 l11 l16 : Operand)
    (hstep : runN settleCloseProgram k m0 = some (scState 205 mkt a
      (scBase a price .uninit .uninit l9 l10 l11 .uninit .uninit l16 (.bal settle2)))) :
    ∃ m', runN settleCloseProgram (k + 40) m0 = some m' ∧ m'.pc = 245 ∧
      m'.stack = [.coin settle2] ∧ m'.mkt = mkt ∧ m'.acct = settleCloseAcct a := by
  have hfin := finish_ok mkt a price settle2 .uninit .uninit l9 l10 l11 .uninit .uninit l16
  have hrun := runN_add k 40 m0 _ _ hstep hfin
  refine ⟨scFinishOut mkt a .uninit .uninit l9 l10 l11 .uninit .uninit l16 settle2, hrun, rfl, ?_, rfl, rfl⟩
  simp [scFinishOut]

set_option linter.unusedSimpArgs false in
theorem lift_prefix (a : AccountState) (res : Except Err (MarketState × UInt64))
    (k1 B Bout : Nat) (m m1 : M) (hB : B + k1 ≤ Bout)
    (h1 : runN settleCloseProgram k1 m = some m1)
    (h2 : RunOutcome a B m1 res) :
    RunOutcome a Bout m res := by
  cases res with
  | ok p =>
    rcases p with ⟨mkt', pay⟩
    simp only [RunOutcome] at h2 ⊢
    rcases h2 with ⟨k, m', hk, hrun, hpc, hst, hmkt, hacct⟩
    refine ⟨k1 + k, m', by omega, ?_, hpc, hst, hmkt, hacct⟩
    exact runN_add k1 k m m1 m' h1 hrun
  | error e =>
    simp only [RunOutcome] at h2 ⊢
    rcases h2 with ⟨k, hk, herr⟩
    exact ⟨k1 + k, by omega, reachesErr_runN_add h1 herr⟩

set_option linter.unusedSimpArgs false in
theorem runN_bound_to_exec (a : AccountState) (res : Except Err (MarketState × UInt64))
    (Bout : Nat) (m : M) (hB : Bout ≤ 245) (h : RunOutcome a Bout m res) :
    ExecOutcome a m res := by
  cases res with
  | ok p =>
    rcases p with ⟨mkt', pay⟩
    simp only [RunOutcome, ExecOutcome] at h ⊢
    rcases h with ⟨k, m', hk, hrun, hpc, hst, hmkt, hacct⟩
    exact ⟨m', exec_ok_246 k m m' hrun (by omega) hpc, hpc, hst, hmkt, hacct⟩
  | error e =>
    simp only [RunOutcome, ExecOutcome] at h ⊢
    rcases h with ⟨k, hk, herr⟩
    exact reachesErr_exec herr 246 (by omega)

set_option linter.unusedSimpArgs false in
theorem scFeeEff_le_settle (fee settle : UInt64) : scFeeEff fee settle ≤ settle := by
  unfold scFeeEff
  by_cases h : settle < fee
  · simp only [h, ite_true]
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_refl settle.toNat
  · simp only [h, ite_false]
    rw [UInt64.le_iff_toNat_le]
    have h1 := h
    rw [UInt64.lt_iff_toNat_lt] at h1
    omega

set_option linter.unusedSimpArgs false in
theorem tail_run (mkt : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l10 l16 : Operand) (feeEff : UInt64) (hle : feeEff ≤ settle1) :
    RunOutcome a 70 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
      (settleCloseModelTail mkt a feeEff settle1) := by
  have hleT : (feeEff ≤ settle1) = True := eq_true hle
  by_cases hzero : feeEff = 0
  · have hinsF : (mkt.insurance + feeEff < mkt.insurance) = False := by rw [hzero]; simp
    have hfeeD : decide ((0 : UInt64) < feeEff) = false := by rw [hzero]; rfl
    have hsub : settle1 - feeEff = settle1 := by rw [hzero]; simp
    cases ha : a.isLong
    · by_cases hlt : mkt.shortSize < a.size
      · have hmod : settleCloseModelTail mkt a feeEff settle1 = .error .arithmeticOverflow := by
          simp [settleCloseModelTail, hzero, hinsF, ha, hlt, hsub]
        rw [hmod]; simp only [RunOutcome]
        exact ⟨14, by omega, closeStep_sub_short_zero_err mkt a price settle1 l9 l10 l16 feeEff hfeeD ha hlt⟩
      · have hsz : (if a.isLong then ¬ (mkt.longSize < a.size) else ¬ (mkt.shortSize < a.size)) := by
          simp [ha, hlt]
        have hstep0 := closeStep_zero_ok mkt a price settle1 l9 l10 l16 feeEff hfeeD hsz
        have hstep : runN settleCloseProgram 18 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
            = some (scState 205 { mkt with shortSize := mkt.shortSize - a.size } a
              (scBase a price .uninit .uninit l9 l10 (.u64 feeEff) .uninit .uninit l16 (.bal settle1))) := by
          simpa [scAfterCloseStepZero, scState, ha] using hstep0
        have ht := tail_finish_run 18 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
          { mkt with shortSize := mkt.shortSize - a.size } a price settle1 l9 l10 (.u64 feeEff) l16 hstep
        have hmod : settleCloseModelTail mkt a feeEff settle1 = .ok ({ mkt with shortSize := mkt.shortSize - a.size }, settle1) := by
          simp [settleCloseModelTail, hzero, hinsF, ha, hlt, hsub]
        rw [hmod]; simp only [RunOutcome]
        rcases ht with ⟨m', hrun, hpc, hst, hmkt, hacct⟩
        exact ⟨18 + 40, m', by omega, hrun, hpc, hst, hmkt, hacct⟩
    · by_cases hlt : mkt.longSize < a.size
      · have hmod : settleCloseModelTail mkt a feeEff settle1 = .error .arithmeticOverflow := by
          simp [settleCloseModelTail, hzero, hinsF, ha, hlt, hsub]
        rw [hmod]; simp only [RunOutcome]
        exact ⟨14, by omega, closeStep_sub_long_zero_err mkt a price settle1 l9 l10 l16 feeEff hfeeD ha hlt⟩
      · have hsz : (if a.isLong then ¬ (mkt.longSize < a.size) else ¬ (mkt.shortSize < a.size)) := by
          simp [ha, hlt]
        have hstep0 := closeStep_zero_ok mkt a price settle1 l9 l10 l16 feeEff hfeeD hsz
        have hstep : runN settleCloseProgram 19 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
            = some (scState 205 { mkt with longSize := mkt.longSize - a.size } a
              (scBase a price .uninit .uninit l9 l10 (.u64 feeEff) .uninit .uninit l16 (.bal settle1))) := by
          simpa [scAfterCloseStepZero, scState, ha] using hstep0
        have ht := tail_finish_run 19 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
          { mkt with longSize := mkt.longSize - a.size } a price settle1 l9 l10 (.u64 feeEff) l16 hstep
        have hmod : settleCloseModelTail mkt a feeEff settle1 = .ok ({ mkt with longSize := mkt.longSize - a.size }, settle1) := by
          simp [settleCloseModelTail, hzero, hinsF, ha, hlt, hsub]
        rw [hmod]; simp only [RunOutcome]
        rcases ht with ⟨m', hrun, hpc, hst, hmkt, hacct⟩
        exact ⟨19 + 40, m', by omega, hrun, hpc, hst, hmkt, hacct⟩
  · have hposFee : (0 : UInt64) < feeEff := u64_pos_of_ne_zero hzero
    have hfeeT : decide ((0 : UInt64) < feeEff) = true := decide_eq_true hposFee
    by_cases hins : mkt.insurance + feeEff < mkt.insurance
    · have hmod : settleCloseModelTail mkt a feeEff settle1 = .error .arithmeticOverflow := by
        simp [settleCloseModelTail, hins]
      rw [hmod]; simp only [RunOutcome]
      exact ⟨9, by omega, closeStep_ins_err_ok mkt a price settle1 l9 l10 l16 feeEff hfeeT hle hins⟩
    · have hinsF : (mkt.insurance + feeEff < mkt.insurance) = False := eq_false hins
      cases ha : a.isLong
      · by_cases hlt : mkt.shortSize < a.size
        · have hmod : settleCloseModelTail mkt a feeEff settle1 = .error .arithmeticOverflow := by
            simp [settleCloseModelTail, hinsF, ha, hlt, hzero]
          rw [hmod]; simp only [RunOutcome]
          exact ⟨21, by omega, closeStep_sub_short_pos_err mkt a price settle1 l9 l10 l16 feeEff hfeeT hle hins ha hlt⟩
        · have hsz : (if a.isLong then ¬ (mkt.longSize < a.size) else ¬ (mkt.shortSize < a.size)) := by
            simp [ha, hlt]
          have hstep0 := closeStep_pos_ok mkt a price settle1 l9 l10 l16 feeEff hfeeT hle hins hsz
          have hstep : runN settleCloseProgram 25 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
              = some (scState 205 { mkt with insurance := mkt.insurance + feeEff, shortSize := mkt.shortSize - a.size } a
                (scBase a price .uninit .uninit l9 l10 .uninit .uninit .uninit l16 (.bal (settle1 - feeEff)))) := by
            simpa [scAfterCloseStepPos, scState, ha] using hstep0
          have ht := tail_finish_run 25 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
            { mkt with insurance := mkt.insurance + feeEff, shortSize := mkt.shortSize - a.size }
            a price (settle1 - feeEff) l9 l10 .uninit l16 hstep
          have hmod : settleCloseModelTail mkt a feeEff settle1 =
              .ok ({ mkt with insurance := mkt.insurance + feeEff, shortSize := mkt.shortSize - a.size }, settle1 - feeEff) := by
            simp [settleCloseModelTail, hinsF, ha, hlt, hzero]
          rw [hmod]; simp only [RunOutcome]
          rcases ht with ⟨m', hrun, hpc, hst, hmkt, hacct⟩
          exact ⟨25 + 40, m', by omega, hrun, hpc, hst, hmkt, hacct⟩
      · by_cases hlt : mkt.longSize < a.size
        · have hmod : settleCloseModelTail mkt a feeEff settle1 = .error .arithmeticOverflow := by
            simp [settleCloseModelTail, hinsF, ha, hlt, hzero]
          rw [hmod]; simp only [RunOutcome]
          exact ⟨21, by omega, closeStep_sub_long_pos_err mkt a price settle1 l9 l10 l16 feeEff hfeeT hle hins ha hlt⟩
        · have hsz : (if a.isLong then ¬ (mkt.longSize < a.size) else ¬ (mkt.shortSize < a.size)) := by
            simp [ha, hlt]
          have hstep0 := closeStep_pos_ok mkt a price settle1 l9 l10 l16 feeEff hfeeT hle hins hsz
          have hstep : runN settleCloseProgram 26 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
              = some (scState 205 { mkt with insurance := mkt.insurance + feeEff, longSize := mkt.longSize - a.size } a
                (scBase a price .uninit .uninit l9 l10 .uninit .uninit .uninit l16 (.bal (settle1 - feeEff)))) := by
            simpa [scAfterCloseStepPos, scState, ha] using hstep0
          have ht := tail_finish_run 26 (scCloseStepEntry mkt a price settle1 l9 l10 l16 feeEff)
            { mkt with insurance := mkt.insurance + feeEff, longSize := mkt.longSize - a.size }
            a price (settle1 - feeEff) l9 l10 .uninit l16 hstep
          have hmod : settleCloseModelTail mkt a feeEff settle1 =
              .ok ({ mkt with insurance := mkt.insurance + feeEff, longSize := mkt.longSize - a.size }, settle1 - feeEff) := by
            simp [settleCloseModelTail, hinsF, ha, hlt, hzero]
          rw [hmod]; simp only [RunOutcome]
          rcases ht with ⟨m', hrun, hpc, hst, hmkt, hacct⟩
          exact ⟨26 + 40, m', by omega, hrun, hpc, hst, hmkt, hacct⟩

set_option linter.unusedSimpArgs false in
theorem feeEff_tail_run (mktJoin s : MarketState) (a : AccountState) (price settle1 : UInt64)
    (l9 l16 : Operand) :
    RunOutcome a 85 (scFeeEffEntry mktJoin s a price settle1 l9 l16)
      (settleCloseModelTail mktJoin a (scFeeEff (scFee s a price) settle1) settle1) := by
  have hle : scFeeEff (scFee s a price) settle1 ≤ settle1 := scFeeEff_le_settle _ _
  by_cases hfe : settle1 < scFee s a price
  · have hdT : decide (settle1 < scFee s a price) = true := decide_eq_true hfe
    have hstep1 := feeEff_low_ok mktJoin s a price settle1 l9 l16 hdT
    have hstep2 : runN settleCloseProgram 11 (scFeeEffEntry mktJoin s a price settle1 l9 l16)
        = some (scCloseStepEntry mktJoin a price settle1 l9 (.u64 (scFee s a price)) l16
          (scFeeEff (scFee s a price) settle1)) := by
      simpa [scAfterFeeEffTrue, scCloseStepEntry, scBase, scState] using hstep1
    have htail := tail_run mktJoin a price settle1 l9 (.u64 (scFee s a price)) l16
      (scFeeEff (scFee s a price) settle1) hle
    exact lift_prefix a (settleCloseModelTail mktJoin a (scFeeEff (scFee s a price) settle1) settle1)
      11 70 85 (scFeeEffEntry mktJoin s a price settle1 l9 l16)
      (scCloseStepEntry mktJoin a price settle1 l9 (.u64 (scFee s a price)) l16
        (scFeeEff (scFee s a price) settle1)) (by omega) hstep2 htail
  · have hdF : decide (settle1 < scFee s a price) = false := decide_eq_false_iff_not.mpr hfe
    have hstep1 := feeEff_high_ok mktJoin s a price settle1 l9 l16 hdF
    have hstep2 : runN settleCloseProgram 9 (scFeeEffEntry mktJoin s a price settle1 l9 l16)
        = some (scCloseStepEntry mktJoin a price settle1 l9 .uninit l16
          (scFeeEff (scFee s a price) settle1)) := by
      simpa [scAfterFeeEffFalse, scCloseStepEntry, scBase, scState] using hstep1
    have htail := tail_run mktJoin a price settle1 l9 .uninit l16
      (scFeeEff (scFee s a price) settle1) hle
    exact lift_prefix a (settleCloseModelTail mktJoin a (scFeeEff (scFee s a price) settle1) settle1)
      9 70 85 (scFeeEffEntry mktJoin s a price settle1 l9 l16)
      (scCloseStepEntry mktJoin a price settle1 l9 .uninit l16
        (scFeeEff (scFee s a price) settle1)) (by omega) hstep2 htail

set_option linter.unusedSimpArgs false in
theorem afterPay_run (mkt s : MarketState) (a : AccountState) (price settle : UInt64) (l9 : Operand) :
    RunOutcome a 100 (scAfterPay mkt s a price settle l9)
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle)) := by
  by_cases hzeroP : scPay (scLoss a price) (scOwed s a) settle = 0
  · have hd0 : decide ((0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle) = false := by
      rw [hzeroP]; rfl
    have hjoin := join_zero_ok mkt s a price settle l9 hd0
    have hstep : runN settleCloseProgram 6 (scAfterPay mkt s a price settle l9)
        = some (scFeeEffEntry mkt s a price settle l9 (.u64 0)) := by
      simpa [scAfterJoinZero, scFeeEffEntry, scBase, scState] using hjoin
    have htail := feeEff_tail_run mkt s a price settle l9 (.u64 0)
    have hl := lift_prefix a (settleCloseModelTail mkt a (scFeeEff (scFee s a price) settle) settle)
      6 85 100 (scAfterPay mkt s a price settle l9) (scFeeEffEntry mkt s a price settle l9 (.u64 0))
      (by omega) hstep htail
    have hmod : settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle) =
        settleCloseModelTail mkt a (scFeeEff (scFee s a price) settle) settle := by
      simp [settleCloseModelAfterPay, hzeroP, scFeeEff]
    rw [hmod]
    exact hl
  · have hposP : (0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle := u64_pos_of_ne_zero hzeroP
    have hdT : decide ((0 : UInt64) < scPay (scLoss a price) (scOwed s a) settle) = true := decide_eq_true hposP
    have hleP := scPay_le_settle (scLoss a price) (scOwed s a) settle
    by_cases hov : mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle < mkt.liquidity
    · have herr := join_overflow_err_ok mkt s a price settle l9 hdT hleP hov
      have hmod : settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
          (scPay (scLoss a price) (scOwed s a) settle) = .error .arithmeticOverflow := by
        simp [settleCloseModelAfterPay, hov]
      rw [hmod]
      simp only [RunOutcome]
      exact ⟨11, by omega, herr⟩
    · have hovF : (mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle < mkt.liquidity) = False :=
        eq_false hov
      have hjoin := join_pos_ok mkt s a price settle l9 hdT hleP hov
      have hstep : runN settleCloseProgram 13 (scAfterPay mkt s a price settle l9)
          = some (scFeeEffEntry { mkt with liquidity := mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle }
              s a price (settle - scPay (scLoss a price) (scOwed s a) settle) l9 .uninit) := by
        simpa [scAfterJoinPos, scFeeEffEntry, scBase, scState] using hjoin
      have htail := feeEff_tail_run
        { mkt with liquidity := mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle }
        s a price (settle - scPay (scLoss a price) (scOwed s a) settle) l9 .uninit
      have hl := lift_prefix a
        (settleCloseModelTail
          { mkt with liquidity := mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle }
          a (scFeeEff (scFee s a price) (settle - scPay (scLoss a price) (scOwed s a) settle))
          (settle - scPay (scLoss a price) (scOwed s a) settle))
        13 85 100 (scAfterPay mkt s a price settle l9)
        (scFeeEffEntry { mkt with liquidity := mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle }
          s a price (settle - scPay (scLoss a price) (scOwed s a) settle) l9 .uninit)
        (by omega) hstep htail
      have hmod : settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
          (scPay (scLoss a price) (scOwed s a) settle) =
          settleCloseModelTail
            { mkt with liquidity := mkt.liquidity + scPay (scLoss a price) (scOwed s a) settle }
            a (scFeeEff (scFee s a price) (settle - scPay (scLoss a price) (scOwed s a) settle))
            (settle - scPay (scLoss a price) (scOwed s a) settle) := by
        simp [settleCloseModelAfterPay, hzeroP, hovF, scFeeEff]
      rw [hmod]
      exact hl

set_option linter.unusedSimpArgs false in
theorem settleCloseModelMid_exec (mkt s : MarketState) (a : AccountState) (price settle : UInt64) :
    ExecOutcome a (scPayEntry mkt s a price settle)
      (settleCloseModelMid mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle) := by
  by_cases hlt : U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)
  · have hdT : decide (U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)) = true :=
      decide_eq_true hlt
    have hpay := pay_settle_ok mkt s a price settle hdT
    have hres := afterPay_run mkt s a price settle (.u128 (scDebit (scLoss a price) (scOwed s a)))
    have hl := lift_prefix a
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle))
      16 100 116 (scPayEntry mkt s a price settle)
      (scAfterPay mkt s a price settle (.u128 (scDebit (scLoss a price) (scOwed s a))))
      (by omega) hpay hres
    have hmod : settleCloseModelMid mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle =
        settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
          (scPay (scLoss a price) (scOwed s a) settle) := by
      simp only [settleCloseModelMid, scPay, scDebit]
      try rfl
    rw [hmod]
    exact runN_bound_to_exec a
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle))
      116 (scPayEntry mkt s a price settle) (by omega) hl
  · have hdF : decide (U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)) = false :=
      decide_eq_false_iff_not.mpr hlt
    have hpay := pay_debit_ok mkt s a price settle hdF
    have hres := afterPay_run mkt s a price settle .uninit
    have hl := lift_prefix a
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle))
      15 100 115 (scPayEntry mkt s a price settle)
      (scAfterPay mkt s a price settle .uninit)
      (by omega) hpay hres
    have hmod : settleCloseModelMid mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle =
        settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
          (scPay (scLoss a price) (scOwed s a) settle) := by
      simp only [settleCloseModelMid, scPay, scDebit]
      try rfl
    rw [hmod]
    exact runN_bound_to_exec a
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle))
      115 (scPayEntry mkt s a price settle) (by omega) hl

set_option linter.unusedSimpArgs false in
theorem settleCloseModelMid_run (mkt s : MarketState) (a : AccountState) (price settle : UInt64) :
    RunOutcome a 116 (scPayEntry mkt s a price settle)
      (settleCloseModelMid mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle) := by
  by_cases hlt : U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)
  · have hdT : decide (U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)) = true :=
      decide_eq_true hlt
    have hpay := pay_settle_ok mkt s a price settle hdT
    have hres := afterPay_run mkt s a price settle (.u128 (scDebit (scLoss a price) (scOwed s a)))
    have hl := lift_prefix a
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle))
      16 100 116 (scPayEntry mkt s a price settle)
      (scAfterPay mkt s a price settle (.u128 (scDebit (scLoss a price) (scOwed s a))))
      (by omega) hpay hres
    have hmod : settleCloseModelMid mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle =
        settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
          (scPay (scLoss a price) (scOwed s a) settle) := by
      simp only [settleCloseModelMid, scPay, scDebit]
      try rfl
    rw [hmod]
    exact hl
  · have hdF : decide (U128.ofU64 settle < scDebit (scLoss a price) (scOwed s a)) = false :=
      decide_eq_false_iff_not.mpr hlt
    have hpay := pay_debit_ok mkt s a price settle hdF
    have hres := afterPay_run mkt s a price settle .uninit
    have hl := lift_prefix a
      (settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
        (scPay (scLoss a price) (scOwed s a) settle))
      15 100 116 (scPayEntry mkt s a price settle)
      (scAfterPay mkt s a price settle .uninit)
      (by omega) hpay hres
    have hmod : settleCloseModelMid mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle =
        settleCloseModelAfterPay mkt a (scOwed s a) (scLoss a price) (scFee s a price) settle
          (scPay (scLoss a price) (scOwed s a) settle) := by
      simp only [settleCloseModelMid, scPay, scDebit]
      try rfl
    rw [hmod]
    exact hl

set_option linter.unusedSimpArgs false in
theorem afterCalc_run (s : MarketState) (a : AccountState) (price : UInt64) :
    RunOutcome a 165 (scAfterCalc s a price) (settleCloseModelAfterSize s a price) := by
  by_cases hbad : notionalResult a.size price ≠ 0 ∧
      U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
        (notionalResult a.size price) ≠ U128.ofU64 s.openFeeBps
  · have hmod : settleCloseModelAfterSize s a price = .error .arithmeticOverflow := by
      simp [settleCloseModelAfterSize, hbad]
    rw [hmod]; simp only [RunOutcome]
    exact ⟨9, by omega, fee_mul_err_ok s a price hbad.1 hbad.2⟩
  · have hmul : notionalResult a.size price ≠ 0 →
        U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
          (notionalResult a.size price) = U128.ofU64 s.openFeeBps := by
      intro hn
      by_cases hd : U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
          (notionalResult a.size price) = U128.ofU64 s.openFeeBps
      · exact hd
      · exact absurd ⟨hn, hd⟩ hbad
    by_cases hcoll : s.vault < a.collateral
    · have hmod : settleCloseModelAfterSize s a price = .error (.moveAbort 0x2000b) := by
          simp [settleCloseModelAfterSize, hbad, hcoll]
      rw [hmod]; simp only [RunOutcome]
      exact ⟨19, by omega, fee_vault_err_ok s a price hcoll hmul⟩
    · have hcoll' : a.collateral ≤ s.vault := by
        rw [UInt64.le_iff_toNat_le]
        have h := hcoll
        rw [UInt64.lt_iff_toNat_lt] at h
        omega
      have hfee := fee_ok s a price hcoll' hmul
      by_cases hg0 : scGain a price = 0
      · have hgain := gain_zero_ok s a price hg0
        have hgain' : runN settleCloseProgram 4 (scAfterFee s a price)
            = some (scPayEntry { s with vault := s.vault - a.collateral } s a price a.collateral) := by
          simpa [scAfterGainZero, scPayEntry, scAfterFee, scFeeLocals, scBase, scState] using hgain
        have hmid := settleCloseModelMid_run { s with vault := s.vault - a.collateral } s a price a.collateral
        have hgm := lift_prefix a
          (settleCloseModelMid { s with vault := s.vault - a.collateral } a (scOwed s a) (scLoss a price) (scFee s a price) a.collateral)
          4 116 140 (scAfterFee s a price)
          (scPayEntry { s with vault := s.vault - a.collateral } s a price a.collateral)
          (by omega) hgain' hmid
        have htot := lift_prefix a
          (settleCloseModelMid { s with vault := s.vault - a.collateral } a (scOwed s a) (scLoss a price) (scFee s a price) a.collateral)
          21 140 165 (scAfterCalc s a price) (scAfterFee s a price) (by omega) hfee hgm
        have hbadF : (notionalResult a.size price ≠ 0 ∧
            U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
              (notionalResult a.size price) ≠ U128.ofU64 s.openFeeBps) = False := eq_false hbad
        have hcollF : (s.vault < a.collateral) = False := eq_false hcoll
        have hg0' : pnlResult a.size a.entryPrice price a.isLong = 0 := by simpa [scGain] using hg0
        have hmod : settleCloseModelAfterSize s a price =
            settleCloseModelMid { s with vault := s.vault - a.collateral } a (scOwed s a) (scLoss a price)
              (scFee s a price) a.collateral := by
          simp [settleCloseModelAfterSize, hbadF, hcollF, hg0', scGain, scOwed, scLoss, scFee]
        rw [hmod]
        exact htot
      · have hposG : (0 : UInt64) < scGain a price := u64_pos_of_ne_zero hg0
        by_cases hliq : s.liquidity < scGain a price
        · have herr := gain_abort8_ok s a price hposG hliq
          have herrR : RunOutcome a 15 (scAfterFee s a price) (.error (.moveAbort 8)) := by
            simp only [RunOutcome]
            exact ⟨15, by omega, herr⟩
          have htot := lift_prefix a (.error (.moveAbort 8)) 21 15 165
            (scAfterCalc s a price) (scAfterFee s a price) (by omega) hfee herrR
          have hbadF : (notionalResult a.size price ≠ 0 ∧
              U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
                (notionalResult a.size price) ≠ U128.ofU64 s.openFeeBps) = False := eq_false hbad
          have hcollF : (s.vault < a.collateral) = False := eq_false hcoll
          have hg0F : (pnlResult a.size a.entryPrice price a.isLong = 0) = False :=
            eq_false (by simpa [scGain] using hg0)
          have hliqT : (s.liquidity < pnlResult a.size a.entryPrice price a.isLong) = True :=
            eq_true (by simpa [scGain] using hliq)
          have hmod : settleCloseModelAfterSize s a price = .error (.moveAbort 8) := by
            simp [settleCloseModelAfterSize, hbadF, hcollF, hg0F, hliqT, scGain]
          rw [hmod]
          exact htot
        · have hleG : scGain a price ≤ s.liquidity := by
            rw [UInt64.le_iff_toNat_le]
            have h := hliq
            rw [UInt64.lt_iff_toNat_lt] at h
            omega
          by_cases hov : a.collateral + scGain a price < a.collateral
          · have herr := gain_overflow_err_ok s a price hposG hleG hov
            have herrR : RunOutcome a 16 (scAfterFee s a price) (.error .arithmeticOverflow) := by
              simp only [RunOutcome]
              exact ⟨16, by omega, herr⟩
            have htot := lift_prefix a (.error .arithmeticOverflow) 21 16 165
              (scAfterCalc s a price) (scAfterFee s a price) (by omega) hfee herrR
            have hbadF : (notionalResult a.size price ≠ 0 ∧
                U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
                  (notionalResult a.size price) ≠ U128.ofU64 s.openFeeBps) = False := eq_false hbad
            have hcollF : (s.vault < a.collateral) = False := eq_false hcoll
            have hg0F : (pnlResult a.size a.entryPrice price a.isLong = 0) = False :=
              eq_false (by simpa [scGain] using hg0)
            have hliqF : (s.liquidity < pnlResult a.size a.entryPrice price a.isLong) = False :=
              eq_false (by simpa [scGain] using hliq)
            have hovT : (a.collateral + pnlResult a.size a.entryPrice price a.isLong < a.collateral) = True :=
              eq_true (by simpa [scGain] using hov)
            have hmod : settleCloseModelAfterSize s a price = .error .arithmeticOverflow := by
              simp [settleCloseModelAfterSize, hbadF, hcollF, hg0F, hliqF, hovT, scGain]
            rw [hmod]
            exact htot
          · have hgain := gain_pos_ok s a price hposG hleG hov
            have hgain' : runN settleCloseProgram 18 (scAfterFee s a price)
                = some (scPayEntry
                    { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price }
                    s a price (a.collateral + scGain a price)) := by
              simpa [scAfterGainPos, scPayEntry, scAfterFee, scGainPosLocals, scFeeLocals, scBase, scState] using hgain
            have hmid := settleCloseModelMid_run
              { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price }
              s a price (a.collateral + scGain a price)
            have hgm := lift_prefix a
              (settleCloseModelMid
                { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price }
                a (scOwed s a) (scLoss a price) (scFee s a price) (a.collateral + scGain a price))
              18 116 140 (scAfterFee s a price)
              (scPayEntry
                { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price }
                s a price (a.collateral + scGain a price))
              (by omega) hgain' hmid
            have htot := lift_prefix a
              (settleCloseModelMid
                { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price }
                a (scOwed s a) (scLoss a price) (scFee s a price) (a.collateral + scGain a price))
              21 140 165 (scAfterCalc s a price) (scAfterFee s a price) (by omega) hfee hgm
            have hbadF : (notionalResult a.size price ≠ 0 ∧
                U128.div (U128.mul (notionalResult a.size price) (U128.ofU64 s.openFeeBps))
                  (notionalResult a.size price) ≠ U128.ofU64 s.openFeeBps) = False := eq_false hbad
            have hcollF : (s.vault < a.collateral) = False := eq_false hcoll
            have hg0F : (pnlResult a.size a.entryPrice price a.isLong = 0) = False :=
              eq_false (by simpa [scGain] using hg0)
            have hliqF : (s.liquidity < pnlResult a.size a.entryPrice price a.isLong) = False :=
              eq_false (by simpa [scGain] using hliq)
            have hovF : (a.collateral + pnlResult a.size a.entryPrice price a.isLong < a.collateral) = False :=
              eq_false (by simpa [scGain] using hov)
            have hmod : settleCloseModelAfterSize s a price =
                settleCloseModelMid
                  { s with vault := s.vault - a.collateral, liquidity := s.liquidity - scGain a price }
                  a (scOwed s a) (scLoss a price) (scFee s a price) (a.collateral + scGain a price) := by
              simp [settleCloseModelAfterSize, hbadF, hcollF, hg0F, hliqF, hovF, scGain, scOwed, scLoss, scFee]
            rw [hmod]
            exact htot

set_option linter.unusedSimpArgs false in
theorem settleClose_absent (s : MarketState) (a : AccountState) (price : UInt64) :
    ExecOutcome a (scEntry s a false price) (.error (.moveAbort 5)) := by
  simp only [ExecOutcome]
  exact reachesErr_exec (guard_abort5_ok s a price) 246 (by omega)

set_option linter.unusedSimpArgs false in
theorem settleClose_exec (s : MarketState) (a : AccountState) (price : UInt64) :
    ExecOutcome a (scEntry s a true price) (settleCloseModel s a price) := by
  by_cases hsz0 : a.size = 0
  · have hmod : settleCloseModel s a price = .error (.moveAbort 13) := by simp [settleCloseModel, hsz0]
    rw [hmod]; simp only [ExecOutcome]
    exact reachesErr_exec (guard_abort13_ok s a price hsz0) 246 (by omega)
  · have hguard := guard_ok s a price (u64_pos_of_ne_zero hsz0)
    by_cases hsafe : fundingOwedSafe a.size (settleAccNow s a) a.fundingEntry
    · have hcalc := calc_ok s a price hsafe
      have hprefix : ∃ k : Nat, k ≤ 63 ∧
          runN settleCloseProgram k (scEntry s a true price) = some (scAfterCalc s a price) := by
        refine ⟨19 + (if a.isLong then 44 else 43), ?_, ?_⟩
        · cases a.isLong <;> simp <;> omega
        · exact runN_add 19 (if a.isLong then 44 else 43) (scEntry s a true price)
            (scAfterGuard s a price) (scAfterCalc s a price) hguard hcalc
      rcases hprefix with ⟨kpre, hkpre, hrunpre⟩
      have hafter := afterCalc_run s a price
      have hl := lift_prefix a (settleCloseModelAfterSize s a price) kpre 165 228
        (scEntry s a true price) (scAfterCalc s a price) (by omega) hrunpre hafter
      have hmod : settleCloseModel s a price = settleCloseModelAfterSize s a price := by
        simp [settleCloseModel, hsz0, hsafe]
      rw [hmod]
      exact runN_bound_to_exec a (settleCloseModelAfterSize s a price) 228 (scEntry s a true price) (by omega) hl
    · have hmod : settleCloseModel s a price = .error .arithmeticOverflow := by
        simp [settleCloseModel, hsz0, hsafe]
      rw [hmod]; simp only [ExecOutcome]
      have hover := calc_overflow s a price hsafe
      have herr : reachesErr settleCloseProgram (19 + (if a.isLong then 18 else 17))
          (scEntry s a true price) .arithmeticOverflow :=
        reachesErr_runN_add (k1 := 19) (k2 := if a.isLong then 18 else 17)
          (m := scEntry s a true price) (m1 := scAfterGuard s a price) hguard hover
      have hk : (19 + (if a.isLong then 18 else 17)) + 1 ≤ 246 := by
        cases a.isLong <;> simp <;> omega
      exact reachesErr_exec herr 246 hk

end Spec
