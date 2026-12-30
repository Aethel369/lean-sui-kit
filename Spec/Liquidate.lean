import Spec.SettleClose

/-!
# `perps::market::liquidate` (290 instructions)

Refinement in progress: program literal + initial state.
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def liquidateProgram : List Ins :=
  [.moveLoc 1,
   .copyLoc 3,
   .callPriceChecked,
   .stLoc 19,
   .copyLoc 0,
   .copyLoc 19,
   .moveLoc 3,
   .callTsMs,
   .callAccrue,
   .copyLoc 0,
   .immBorrowField 6,
   .copyLoc 2,
   .tableContains,
   .brFalse 15,
   .branch 21,
   .moveLoc 0,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 5,
   .abort 5,
   .copyLoc 0,
   .immBorrowField 6,
   .copyLoc 2,
   .tableBorrow,
   .readRef,
   .stLoc 21,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .ldU64 0,
   .gt,
   .brFalse 34,
   .branch 40,
   .moveLoc 0,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 13,
   .abort 13,
   .immBorrowLoc 21,
   .immBorrowField 1,
   .readRef,
   .brFalse 49,
   .copyLoc 0,
   .immBorrowField 4,
   .readRef,
   .stLoc 5,
   .branch 53,
   .copyLoc 0,
   .immBorrowField 5,
   .readRef,
   .stLoc 5,
   .moveLoc 5,
   .stLoc 9,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .moveLoc 9,
   .immBorrowLoc 21,
   .immBorrowField 3,
   .readRef,
   .callFundingOwed,
   .stLoc 17,
   .immBorrowLoc 21,
   .immBorrowField 4,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 2,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 1,
   .readRef,
   .copyLoc 19,
   .copyLoc 17,
   .callEquity,
   .stLoc 12,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .copyLoc 19,
   .callNotional,
   .stLoc 15,
   .copyLoc 12,
   .castU128,
   .ldConst128 (U128.ofNat 10000),
   .mul,
   .copyLoc 15,
   .copyLoc 0,
   .immBorrowField 13,
   .readRef,
   .castU128,
   .mul,
   .lt,
   .brFalse 99,
   .branch 105,
   .moveLoc 0,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 10,
   .abort 10,
   .moveLoc 15,
   .ldU64 100,
   .castU128,
   .mul,
   .ldConst128 (U128.ofNat 10000),
   .div,
   .castU64,
   .stLoc 20,
   .copyLoc 20,
   .copyLoc 12,
   .gt,
   .brFalse 120,
   .copyLoc 12,
   .stLoc 6,
   .branch 122,
   .moveLoc 20,
   .stLoc 6,
   .moveLoc 6,
   .stLoc 10,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 2,
   .readRef,
   .copyLoc 19,
   .immBorrowLoc 21,
   .immBorrowField 1,
   .readRef,
   .callPnl,
   .stLoc 13,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .moveLoc 19,
   .immBorrowLoc 21,
   .immBorrowField 2,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 1,
   .readRef,
   .callPnl,
   .stLoc 14,
   .copyLoc 0,
   .mutBorrowField 7,
   .immBorrowLoc 21,
   .immBorrowField 4,
   .readRef,
   .balSplitField 7,
   .stLoc 23,
   .copyLoc 13,
   .ldU64 0,
   .gt,
   .brFalse 179,
   .copyLoc 0,
   .immBorrowField 8,
   .balValueField 8,
   .copyLoc 13,
   .ge,
   .brFalse 166,
   .branch 172,
   .moveLoc 0,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 8,
   .abort 8,
   .mutBorrowLoc 23,
   .copyLoc 0,
   .mutBorrowField 8,
   .moveLoc 13,
   .balSplitField 8,
   .balJoin,
   .pop,
   .moveLoc 14,
   .castU128,
   .moveLoc 17,
   .castU128,
   .add,
   .stLoc 11,
   .copyLoc 11,
   .immBorrowLoc 23,
   .balValue,
   .castU128,
   .gt,
   .brFalse 195,
   .immBorrowLoc 23,
   .balValue,
   .stLoc 7,
   .branch 198,
   .moveLoc 11,
   .castU64,
   .stLoc 7,
   .moveLoc 7,
   .stLoc 18,
   .copyLoc 18,
   .ldU64 0,
   .gt,
   .brFalse 211,
   .copyLoc 0,
   .mutBorrowField 8,
   .mutBorrowLoc 23,
   .moveLoc 18,
   .balSplit,
   .balJoinField 8,
   .pop,
   .immBorrowLoc 23,
   .balValue,
   .copyLoc 10,
   .sub,
   .stLoc 22,
   .copyLoc 22,
   .ldU64 0,
   .gt,
   .brFalse 227,
   .copyLoc 0,
   .mutBorrowField 10,
   .mutBorrowLoc 23,
   .moveLoc 22,
   .balSplit,
   .balJoinField 10,
   .pop,
   .immBorrowLoc 21,
   .immBorrowField 1,
   .readRef,
   .brFalse 242,
   .copyLoc 0,
   .immBorrowField 0,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .sub,
   .copyLoc 0,
   .mutBorrowField 0,
   .writeRef,
   .branch 252,
   .copyLoc 0,
   .immBorrowField 1,
   .readRef,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .sub,
   .copyLoc 0,
   .mutBorrowField 1,
   .writeRef,
   .copyLoc 0,
   .mutBorrowField 6,
   .copyLoc 2,
   .tableBorrow,
   .stLoc 8,
   .ldU64 0,
   .copyLoc 8,
   .mutBorrowField 0,
   .writeRef,
   .ldU64 0,
   .copyLoc 8,
   .mutBorrowField 2,
   .writeRef,
   .ldU64 0,
   .copyLoc 8,
   .mutBorrowField 4,
   .writeRef,
   .ldU128 0,
   .moveLoc 8,
   .mutBorrowField 3,
   .writeRef,
   .moveLoc 23,
   .moveLoc 4,
   .coinFromBalance,
   .stLoc 16,
   .moveLoc 0,
   .freezeRef,
   .objectIdMarket,
   .moveLoc 2,
   .immBorrowLoc 21,
   .immBorrowField 0,
   .readRef,
   .moveLoc 12,
   .moveLoc 10,
   .packClosed,
   .emitClosed,
   .moveLoc 16,
   .ret]

def liquidateInit (s : MarketState) (a : AccountState) (present : Bool) (p ts ma now : UInt64) : M :=
  { pc := 0,
    locals := [.marketRef, .feedRef, .addr, .clockRef, .ctxRef, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [], mkt := s, acct := a, acctPresent := present, feed := [p, ts, ma], now := now }

def liqRaw (notional : U128) : UInt64 :=
  (U128.div (U128.mul notional (U128.ofU64 100)) (U128.ofNat 10000)).toU64

def liqBounty (equity : UInt64) (notional : U128) : UInt64 :=
  if decide (equity < liqRaw notional) then equity else liqRaw notional

def liqDebit (owed loss : UInt64) : U128 := U128.add (U128.ofU64 loss) (U128.ofU64 owed)

set_option linter.unusedSimpArgs false in
/-- `liquidate`: the model of the 290 instructions (decomposed into the stages the tramos prove). -/
def liqFinal (s : MarketState) (a : AccountState) (bounty : UInt64) :
    Except Err (MarketState × AccountState × UInt64) :=
  let fin : MarketState :=
    if a.isLong then
      if s.longSize < a.size then s else { s with longSize := s.longSize - a.size }
    else
      if s.shortSize < a.size then s else { s with shortSize := s.shortSize - a.size }
  if a.isLong ∧ s.longSize < a.size then .error .arithmeticOverflow
  else if ¬ a.isLong ∧ s.shortSize < a.size then .error .arithmeticOverflow
  else .ok (fin, settleCloseAcct a, bounty)

def liqRestStage (s : MarketState) (a : AccountState) (bounty settle2 : UInt64) :
    Except Err (MarketState × AccountState × UInt64) :=
  let rest : UInt64 := settle2 - bounty
  if settle2 < bounty then .error .arithmeticOverflow
  else
    let s4 : MarketState :=
      if 0 < rest then
        if s.insurance + rest < s.insurance then s
        else { s with insurance := s.insurance + rest }
      else s
    if 0 < rest ∧ s.insurance + rest < s.insurance then .error .arithmeticOverflow
    else liqFinal s4 a bounty

def liqJoinModel (s : MarketState) (a : AccountState) (bounty settle pay : UInt64) :
    Except Err (MarketState × AccountState × UInt64) :=
  let s3 : MarketState :=
    if 0 < pay then
      if s.liquidity + pay < s.liquidity then s
      else { s with liquidity := s.liquidity + pay }
    else s
  if 0 < pay ∧ s.liquidity + pay < s.liquidity then .error .arithmeticOverflow
  else
    let settle2 : UInt64 := if 0 < pay then settle - pay else settle
    liqRestStage s3 a bounty settle2

def liqPayStage (s : MarketState) (a : AccountState) (owed loss bounty settle1 : UInt64) :
    Except Err (MarketState × AccountState × UInt64) :=
  let debit : U128 := liqDebit owed loss
  let pay : UInt64 :=
    if decide (U128.ofU64 settle1 < debit) then settle1 else UInt64.ofNat debit.val
  liqJoinModel s a bounty settle1 pay

def liqGainStage (s : MarketState) (a : AccountState) (owed loss bounty gain : UInt64) :
    Except Err (MarketState × AccountState × UInt64) :=
  if 0 < gain then
    if s.liquidity < gain then .error (.moveAbort 8)
    else if a.collateral + gain < a.collateral then .error .arithmeticOverflow
    else liqPayStage { s with liquidity := s.liquidity - gain } a owed loss bounty
      (a.collateral + gain)
  else liqPayStage s a owed loss bounty a.collateral

/-- No-wrap condition of the VM's checked `u128` `Mul` arm on `a * b`: either
the left factor is zero (the arm yields zero without a division check), or
dividing the product back by `a` recovers `b`. -/
def liqMulSafe (a b : U128) : Prop :=
  a = 0 ∨ U128.div (U128.mul a b) a = b

instance liqMulSafeDecidable (a b : U128) : Decidable (liqMulSafe a b) := by
  unfold liqMulSafe; infer_instance

/-- No-wrap condition of the inline `notional * mmr_bps` multiplication at
pc 95. -/
def liqMmrSafe (notional : U128) (mmrBps : UInt64) : Prop :=
  liqMulSafe notional (U128.ofU64 mmrBps)

instance liqMmrSafeDecidable (notional : U128) (mmrBps : UInt64) :
    Decidable (liqMmrSafe notional mmrBps) := by
  unfold liqMmrSafe; infer_instance

/-- No-wrap condition of the inline `notional * 100` multiplication at pc 108. -/
def liqMul100Safe (notional : U128) : Prop :=
  liqMulSafe notional (U128.ofU64 100)

instance liqMul100SafeDecidable (notional : U128) : Decidable (liqMul100Safe notional) := by
  unfold liqMul100Safe; infer_instance

def liqAfterCalc (s1 : MarketState) (a : AccountState) (p owed equity : UInt64) (notional : U128) :
    Except Err (MarketState × AccountState × UInt64) :=
  if liqMmrSafe notional s1.mmrBps then
    if !(decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
        U128.mul notional (U128.ofU64 s1.mmrBps))) then .error (.moveAbort 10)
    else if liqMul100Safe notional then
      if a.collateral > s1.vault then .error (.moveAbort 0x2000b)
      else
        let bounty : UInt64 := liqBounty equity notional
        let gain : UInt64 := pnlResult a.size a.entryPrice p a.isLong
        let loss : UInt64 := pnlResult a.size p a.entryPrice a.isLong
        let sV : MarketState := { s1 with vault := s1.vault - a.collateral }
        liqGainStage sV a owed loss bounty gain
    else .error .arithmeticOverflow
  else .error .arithmeticOverflow

def liqAfterAcc (s1 : MarketState) (a : AccountState) (p : UInt64) :
    Except Err (MarketState × AccountState × UInt64) :=
  let accNow : U128 := if a.isLong then s1.fundingLong else s1.fundingShort
  let owed : UInt64 := fundingOwedResult a.size accNow a.fundingEntry
  let equity : UInt64 := equityModel a.collateral a.size a.entryPrice p owed a.isLong
  let notional : U128 := notionalResult a.size p
  if fundingOwedSafe a.size accNow a.fundingEntry then
    liqAfterCalc s1 a p owed equity notional
  else .error .arithmeticOverflow

def liquidateModel (s : MarketState) (a : AccountState) (present : Bool) (p ts ma now : UInt64) : Except Err (MarketState × AccountState × UInt64) :=
  if decide (p = 0) then .error (.moveAbort 3)
  else if decide (ts ≤ now ∧ now - ts ≤ ma) then
    match accrueModel s p now with
    | .error e => .error e
    | .ok s1 =>
      if !present then .error (.moveAbort 5)
      else if a.size = 0 then .error (.moveAbort 13)
      else liqAfterAcc s1 a p
  else .error (.moveAbort 2)

/-! ## Leading error branches of `liquidate_exec` -/

set_option linter.unusedSimpArgs false in
theorem liquidate_abort3 (s : MarketState) (a : AccountState) (present : Bool)
    (ts ma now : UInt64) :
    exec liquidateProgram 130 (liquidateInit s a present 0 ts ma now) = .err (.moveAbort 3) := by
  simp (config := { maxSteps := 200000 }) only [exec, liquidateProgram, liquidateInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, eq_self_iff_true, decide_true, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem liquidate_abort2 (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64) (hp : p ≠ 0) (hfr : ¬ (ts ≤ now ∧ now - ts ≤ ma)) :
    exec liquidateProgram 130 (liquidateInit s a present p ts ma now) = .err (.moveAbort 2) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hfr
  simp (config := { maxSteps := 200000 }) only [exec, liquidateProgram, liquidateInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, eq_self_iff_true, List.getD_cons_succ, hpF, hfrF, decide_true, decide_false, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem liquidate_accrue_err (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64) (e : Err) (hp : p ≠ 0)
    (hfr : ts ≤ now ∧ now - ts ≤ ma) (hacc : accrueModel s p now = .error e) :
    exec liquidateProgram 130 (liquidateInit s a present p ts ma now) = .err e := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  simp (config := { maxSteps := 200000 }) only [exec, liquidateProgram, liquidateInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, eq_self_iff_true, List.getD_cons_succ, hpF, hfrT, hacc, decide_true, decide_false, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem liquidate_absent_abort5 (s s1 : MarketState) (a : AccountState)
    (p ts ma now : UInt64) (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) :
    exec liquidateProgram 130 (liquidateInit s a false p ts ma now) = .err (.moveAbort 5) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  simp (config := { maxSteps := 300000 }) only [exec, liquidateProgram, liquidateInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, eq_self_iff_true, List.getD_cons_succ, hpF, hfrT, hacc, decide_true, decide_false, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]



set_option linter.unusedSimpArgs false in
theorem liquidate_size0_abort13 (s s1 : MarketState) (a : AccountState)
    (p ts ma now : UInt64) (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) (hsize : a.size = 0) :
    exec liquidateProgram 130 (liquidateInit s a true p ts ma now) = .err (.moveAbort 13) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
  simp (config := { maxSteps := 500000 }) only [exec, liquidateProgram, liquidateInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, eq_self_iff_true, hpF, hfrT, hacc, hsize,
    AccountState.read, hlt0, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

/-! ## Tramo composition -/

/-- Locals 0–4 of `liquidate` (`market`, `feed` and `clock` already consumed). -/
def lic (l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 : Operand) :
    List Operand :=
  [.marketRef, .uninit, .addr, .uninit, .ctxRef,
   l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23]

def lc1 (p : UInt64) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit
    .uninit .uninit .uninit (.u64 p) .uninit .uninit .uninit .uninit

set_option linter.unusedSimpArgs false in
theorem liq_guard (s s1 : MarketState) (a : AccountState) (p ts ma now : UInt64)
    (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma) (hacc : accrueModel s p now = .ok s1) :
    runN liquidateProgram 15 (liquidateInit s a true p ts ma now) =
      some { liquidateInit s a true p ts ma now with pc := 21, locals := lc1 p, stack := [], mkt := s1 } := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, liquidateInit, lc1, lic,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpF, hfrT, hacc,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]


def lc2 (p : UInt64) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit
    .uninit .uninit .uninit (.u64 p) .uninit .acctVal .uninit .uninit

set_option linter.unusedSimpArgs false in
theorem liq_borrow (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (hpc : m.pc = 21) (hst : m.stack = []) (hloc : m.locals = lc1 p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsize : a.size ≠ 0) :
    runN liquidateProgram 13 m = some { m with pc := 40, locals := lc2 p } := by
  have hgt : decide ((0 : UInt64) < a.size) = true := decide_eq_true (u64_pos_of_ne_zero hsize)
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc1, lc2, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hgt, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_borrow_size0 (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (hpc : m.pc = 21) (hst : m.stack = []) (hloc : m.locals = lc1 p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsize : a.size = 0) :
    reachesErr liquidateProgram 17 m (.moveAbort 13) := by
  have hgt : decide ((0 : UInt64) < a.size) = false := by rw [hsize]; rfl
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc1, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hgt, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]


def lc3 (p : UInt64) (acc : U128) : List Operand :=
  lic (.u128 acc) .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit
    .uninit .uninit .uninit (.u64 p) .uninit .acctVal .uninit .uninit

set_option linter.unusedSimpArgs false in
theorem liq_accNow_long (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (hpc : m.pc = 40) (hst : m.stack = []) (hloc : m.locals = lc2 p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlong : a.isLong = true) :
    runN liquidateProgram 9 m = some { m with pc := 53, locals := lc3 p s1.fundingLong } := by
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc2, lc3, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlong, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_accNow_short (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (hpc : m.pc = 40) (hst : m.stack = []) (hloc : m.locals = lc2 p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlong : a.isLong = false) :
    runN liquidateProgram 8 m = some { m with pc := 53, locals := lc3 p s1.fundingShort } := by
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc2, lc3, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlong, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]


theorem u128_ofNat_10000 : U128.ofNat 10000 = U128.ofU64 (10000 : UInt64) := by
  apply Fin.ext; simp [U128.ofNat, U128.ofU64]

theorem liq_eq_mul_ok (e : UInt64) :
    U128.ofU64 e = 0 ∨ U128.div (U128.mul (U128.ofU64 e) (U128.ofNat 10000)) (U128.ofU64 e)
      = U128.ofNat 10000 := by
  by_cases hz : U128.ofU64 e = 0
  · exact Or.inl hz
  · right
    rw [u128_ofNat_10000]
    exact U128.div_mul_ofU64_of_ne (a := e) (b := 10000)
      (fun he => hz (by rw [he]; exact U128.ofU64_zero))


def lc4 (p owed equity : UInt64) (notional : U128) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit .uninit .uninit (.u64 equity) .uninit .uninit
    (.u128 notional) .uninit (.u64 owed) .uninit (.u64 p) .uninit .acctVal .uninit .uninit

def liqOwed (a : AccountState) (accNow : U128) : UInt64 :=
  fundingOwedResult a.size accNow a.fundingEntry

def liqEquity (a : AccountState) (p : UInt64) (owed : UInt64) : UInt64 :=
  equityModel a.collateral a.size a.entryPrice p owed a.isLong

def liqNotional (a : AccountState) (p : UInt64) : U128 :=
  notionalResult a.size p

set_option linter.unusedSimpArgs false in
theorem liq_calc_prefix (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState) (accNow : U128)
    (hpc : m.pc = 53) (hst : m.stack = []) (hloc : m.locals = lc3 p accNow)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsafe : fundingOwedSafe a.size accNow a.fundingEntry) :
    runN liquidateProgram 33 m = some { m with pc := 86, locals := lc4 p (liqOwed a accNow) (liqEquity a p (liqOwed a accNow)) (liqNotional a p) } := by
  have hstep := fundingOwedStep_eq_ok_of_safe hsafe
  simp only [liqOwed, liqEquity, liqNotional]
  rw [liquidateProgram]
  simp (config := { maxSteps := 8000000 }) only [runN, step, lc3, lc4, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hstep,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_calc_overflow (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState) (accNow : U128)
    (hpc : m.pc = 53) (hst : m.stack = []) (hloc : m.locals = lc3 p accNow)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hnot : ¬ fundingOwedSafe a.size accNow a.fundingEntry) :
    reachesErr liquidateProgram 9 m .arithmeticOverflow := by
  have hstep := fundingOwedStep_eq_err_of_not_safe hnot
  rw [liquidateProgram]
  simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, lc3, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hstep,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_mmr_ok (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 86) (hst : m.stack = []) (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hmul : notional = 0 ∨ U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
      = U128.ofU64 s1.mmrBps)
    (hlt : U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
      U128.mul notional (U128.ofU64 s1.mmrBps)) :
    runN liquidateProgram 13 m = some { m with pc := 105 } := by
  have hNnz : notional ≠ 0 := by
    intro h0
    rw [h0] at hlt
    simp [U128.mul_zero] at hlt
  have hND : U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
      = U128.ofU64 s1.mmrBps := by
    rcases hmul with h | h
    · exact absurd h hNnz
    · exact h
  have hEqK := liq_eq_mul_ok equity
  by_cases hEq0 : U128.ofU64 equity = 0
  · have hmul0 : U128.mul (U128.ofU64 equity) (U128.ofNat 10000) = 0 := by
      rw [hEq0]; exact U128.zero_mul _
    have hltT : decide ((0 : U128) < U128.mul notional (U128.ofU64 s1.mmrBps)) = true := by
      have h' := hlt
      rw [hmul0] at h'
      exact decide_eq_true h'
    rw [liquidateProgram]
    simp (config := { maxSteps := 4000000 }) only [runN, step, lc4, lic, MarketState.read,
      AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hEq0, ite_eq_left hEq0, hND,
      ite_eq_right hNnz, ite_eq_left hND, hltT, U128.zero_mul,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
      if_not_eq_true_of_false]
  · have hED : U128.div (U128.mul (U128.ofU64 equity) (U128.ofNat 10000)) (U128.ofU64 equity)
        = U128.ofNat 10000 := by
      rcases hEqK with h | h
      · exact absurd h hEq0
      · exact h
    have hltT : decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
        U128.mul notional (U128.ofU64 s1.mmrBps)) = true := decide_eq_true hlt
    rw [liquidateProgram]
    simp (config := { maxSteps := 4000000 }) only [runN, step, lc4, lic, MarketState.read,
      AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hEq0, ite_eq_right hEq0,
      ite_eq_left hED, hND, ite_eq_right hNnz, ite_eq_left hND, hltT,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
      if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_mmr_abort10 (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 86) (hst : m.stack = []) (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hmul : notional = 0 ∨ U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
      = U128.ofU64 s1.mmrBps)
    (hge : ¬ (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
      U128.mul notional (U128.ofU64 s1.mmrBps))) :
    reachesErr liquidateProgram 17 m (.moveAbort 10) := by
  have hEqK := liq_eq_mul_ok equity
  by_cases hEq0 : U128.ofU64 equity = 0
  · have hmul0 : U128.mul (U128.ofU64 equity) (U128.ofNat 10000) = 0 := by
      rw [hEq0]; exact U128.zero_mul _
    by_cases hN0 : notional = 0
    · have hltF : decide ((0 : U128) < (0 : U128)) = false := by decide
      rw [liquidateProgram]
      simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic, MarketState.read,
        AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
        List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hEq0, ite_eq_left hEq0, hN0,
        ite_eq_left hN0, hltF, U128.zero_mul, U128.mul_zero,
        decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
        if_not_eq_true_of_false]
    · have hND : U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
          = U128.ofU64 s1.mmrBps := by
        rcases hmul with h | h
        · exact absurd h hN0
        · exact h
      have hltF : decide ((0 : U128) < U128.mul notional (U128.ofU64 s1.mmrBps)) = false := by
        have h' := hge
        rw [hmul0] at h'
        exact decide_eq_false_iff_not.mpr h'
      rw [liquidateProgram]
      simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic, MarketState.read,
        AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
        List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hEq0, ite_eq_left hEq0, hN0,
        ite_eq_right hN0, ite_eq_right hN0, ite_eq_left hND, hltF, U128.zero_mul,
        decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
        if_not_eq_true_of_false]
  · have hED : U128.div (U128.mul (U128.ofU64 equity) (U128.ofNat 10000)) (U128.ofU64 equity)
        = U128.ofNat 10000 := by
      rcases hEqK with h | h
      · exact absurd h hEq0
      · exact h
    by_cases hN0 : notional = 0
    · have hge0 : ¬ (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) < (0 : U128)) := by
        simp
      have hltF : decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) < (0 : U128)) = false :=
        decide_eq_false_iff_not.mpr hge0
      rw [liquidateProgram]
      simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic, MarketState.read,
        AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
        List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hEq0, ite_eq_right hEq0,
        ite_eq_left hED, hN0, ite_eq_left hN0, hltF, U128.mul_zero,
        decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
        if_not_eq_true_of_false]
    · have hND : U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
          = U128.ofU64 s1.mmrBps := by
        rcases hmul with h | h
        · exact absurd h hN0
        · exact h
      have hltF : decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
          U128.mul notional (U128.ofU64 s1.mmrBps)) = false := decide_eq_false_iff_not.mpr hge
      rw [liquidateProgram]
      simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic, MarketState.read,
        AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
        List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hEq0, ite_eq_right hEq0,
        ite_eq_left hED, hN0, ite_eq_right hN0, ite_eq_left hND, hltF,
        decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
        if_not_eq_true_of_false]


set_option linter.unusedSimpArgs false in
theorem liq_mmr_overflow (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 86) (hst : m.stack = [])
    (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hbad : ¬ liqMmrSafe notional s1.mmrBps) :
    reachesErr liquidateProgram 9 m .arithmeticOverflow := by
  have hN0 : notional ≠ 0 := fun hz => hbad (Or.inl hz)
  have hND : U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
      ≠ U128.ofU64 s1.mmrBps := fun hd => hbad (Or.inr hd)
  have hEqK := liq_eq_mul_ok equity
  by_cases hEq0 : U128.ofU64 equity = 0
  · rw [liquidateProgram]
    simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic,
      MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres,
      hEq0, ite_eq_left hEq0, hN0, ite_eq_right hN0, hND, ite_eq_right hND, U128.zero_mul,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
      if_not_eq_true_of_true, if_not_eq_true_of_false]
  · have hED : U128.div (U128.mul (U128.ofU64 equity) (U128.ofNat 10000))
        (U128.ofU64 equity) = U128.ofNat 10000 := by
      rcases hEqK with h | h
      · exact absurd h hEq0
      · exact h
    rw [liquidateProgram]
    simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic,
      MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres,
      hEq0, ite_eq_right hEq0, ite_eq_left hED, hN0, ite_eq_right hN0, hND, ite_eq_right hND,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
      if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_mul100_overflow (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 105) (hst : m.stack = [])
    (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hbad : ¬ liqMul100Safe notional) :
    reachesErr liquidateProgram 3 m .arithmeticOverflow := by
  have hN0 : notional ≠ 0 := fun hz => hbad (Or.inl hz)
  have hND : U128.div (U128.mul notional (U128.ofU64 100)) notional
      ≠ U128.ofU64 100 := fun hd => hbad (Or.inr hd)
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc4, lic,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres,
    hN0, ite_eq_right hN0, hND, ite_eq_right hND,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]


theorem liqRaw_zero : liqRaw 0 = 0 := by
  unfold liqRaw
  apply UInt64.toNat_inj.mp
  simp [U128.div, U128.toU64, U128.ofNat, U128.mul]

def lc5 (p owed equity bounty : UInt64) (l20 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) .uninit (.u64 equity) .uninit .uninit
    .uninit .uninit (.u64 owed) .uninit (.u64 p) l20 .acctVal .uninit .uninit



theorem u128_div_zero (b : U128) : U128.div 0 b = 0 := by
  apply Fin.ext
  simp [U128.div, U128.ofNat]

theorem u128_toU64_zero : U128.toU64 0 = 0 := rfl

set_option linter.unusedSimpArgs false in
theorem liq_bounty_high (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 105) (hst : m.stack = []) (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hmul100 : notional = 0 ∨ U128.div (U128.mul notional (U128.ofU64 100)) notional
      = U128.ofU64 100)
    (hhi : equity < liqRaw notional) :
    runN liquidateProgram 17 m = some { m with pc := 124, locals := lc5 p owed equity equity (.u64 (liqRaw notional)) } := by
  have hNnz : notional ≠ 0 := by
    intro h0
    have hz : liqRaw notional = 0 := by rw [h0]; exact liqRaw_zero
    rw [hz] at hhi
    simp at hhi
  have hND : U128.div (U128.mul notional (U128.ofU64 100)) notional = U128.ofU64 100 := by
    rcases hmul100 with h | h
    · exact absurd h hNnz
    · exact h
  have hhiT : decide (equity < liqRaw notional) = true := decide_eq_true hhi
  have h10ne : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  simp only [liqRaw] at hhiT ⊢
  have hrew : (if (!decide (equity < ((notional.mul (U128.ofU64 100)).div (U128.ofNat 10000)).toU64)) = true then 120 else 117) = 117 :=
    if_not_eq_true_of_true hhiT
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc4, lc5, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hNnz, ite_eq_right hNnz,
    ite_eq_left hND, ite_eq_right h10ne, hhiT, hrew,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_bounty_low (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 105) (hst : m.stack = []) (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hmul100 : notional = 0 ∨ U128.div (U128.mul notional (U128.ofU64 100)) notional
      = U128.ofU64 100)
    (hlo : ¬ (equity < liqRaw notional)) :
    runN liquidateProgram 16 m = some { m with pc := 124, locals := lc5 p owed equity (liqRaw notional) .uninit } := by
  have h10ne : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  by_cases hN0 : notional = 0
  · have hraw0 : liqRaw notional = 0 := by rw [hN0]; exact liqRaw_zero
    have hlo0 : ¬ (equity < (0 : UInt64)) := by rwa [hraw0] at hlo
    have hloT : decide (equity < (0 : UInt64)) = false := decide_eq_false_iff_not.mpr hlo0
    simp only [liqRaw] at hraw0 ⊢
    rw [liquidateProgram]
    simp (config := { maxSteps := 4000000 }) only [runN, step, lc4, lc5, lic, MarketState.read,
      AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hN0, ite_eq_left hN0,
      ite_eq_right h10ne, hraw0, hloT, if_not_eq_true_of_false hloT, U128.zero_mul, u128_div_zero,
      u128_toU64_zero, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true]
  · have hND : U128.div (U128.mul notional (U128.ofU64 100)) notional = U128.ofU64 100 := by
      rcases hmul100 with h | h
      · exact absurd h hN0
      · exact h
    have hloT : decide (equity < liqRaw notional) = false := decide_eq_false_iff_not.mpr hlo
    simp only [liqRaw] at hloT ⊢
    have hrew : (if (!decide (equity < ((notional.mul (U128.ofU64 100)).div (U128.ofNat 10000)).toU64)) = true then 120 else 117) = 120 :=
      if_not_eq_true_of_false hloT
    rw [liquidateProgram]
    simp (config := { maxSteps := 4000000 }) only [runN, step, lc4, lc5, lic, MarketState.read,
      AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hN0, ite_eq_right hN0,
      ite_eq_left hND, ite_eq_right h10ne, hloT, hrew,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
      if_not_eq_true_of_false]


def lc6 (owed equity bounty gain loss : UInt64) (l20 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) .uninit (.u64 equity) (.u64 gain)
    (.u64 loss) .uninit .uninit (.u64 owed) .uninit .uninit l20 .acctVal .uninit .uninit

set_option linter.unusedSimpArgs false in
theorem liq_pnl (m : M) (p : UInt64) (s1 : MarketState) (a : AccountState)
    (owed equity bounty : UInt64) (l20 : Operand)
    (hpc : m.pc = 124) (hst : m.stack = []) (hloc : m.locals = lc5 p owed equity bounty l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    runN liquidateProgram 24 m = some { m with pc := 148, locals := lc6 owed equity bounty (pnlResult a.size a.entryPrice p a.isLong) (pnlResult a.size p a.entryPrice a.isLong) l20 } := by
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc5, lc6, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]


def lc7 (owed equity bounty gain loss settle : UInt64) (l20 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) .uninit (.u64 equity) (.u64 gain)
    (.u64 loss) .uninit .uninit (.u64 owed) .uninit .uninit l20 .acctVal .uninit (.bal settle)

set_option linter.unusedSimpArgs false in
theorem liq_splitVault (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty gain loss : UInt64) (l20 : Operand)
    (hpc : m.pc = 148) (hst : m.stack = [])
    (hloc : m.locals = lc6 owed equity bounty gain loss l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : a.collateral ≤ s1.vault) :
    runN liquidateProgram 7 m = some { m with pc := 155, locals := lc7 owed equity bounty gain loss a.collateral l20, mkt := { s1 with vault := s1.vault - a.collateral } } := by
  have hleT : (a.collateral ≤ s1.vault) = True := eq_true hle
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc6, lc7, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hleT, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_splitVault_abort (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty gain loss : UInt64) (l20 : Operand)
    (hpc : m.pc = 148) (hst : m.stack = [])
    (hloc : m.locals = lc6 owed equity bounty gain loss l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hgt : s1.vault < a.collateral) :
    reachesErr liquidateProgram 5 m (.moveAbort 0x2000b) := by
  have hle : ¬ (a.collateral ≤ s1.vault) := by
    intro h
    have h1 := UInt64.le_iff_toNat_le.mp h
    have h2 := UInt64.lt_iff_toNat_lt.mp hgt
    omega
  have hleF : (a.collateral ≤ s1.vault) = False := eq_false hle
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc6, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hleF, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]


def lc8 (owed equity bounty loss settle : UInt64) (l20 l13 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) .uninit (.u64 equity) l13
    (.u64 loss) .uninit .uninit (.u64 owed) .uninit .uninit l20 .acctVal .uninit (.bal settle)

set_option linter.unusedSimpArgs false in
theorem liq_gain_zero (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty loss settle : UInt64) (l20 : Operand)
    (hpc : m.pc = 155) (hst : m.stack = [])
    (hloc : m.locals = lc7 owed equity bounty 0 loss settle l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    runN liquidateProgram 4 m = some { m with pc := 179, locals := lc8 owed equity bounty loss settle l20 (.u64 0) } := by
  have hposF : decide ((0 : UInt64) < 0) = false := by decide
  have hrew : (if (!decide ((0 : UInt64) < 0)) = true then 179 else 159) = 179 :=
    if_not_eq_true_of_false hposF
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc7, lc8, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hposF, hrew,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_gain_abort8 (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty loss settle gain : UInt64) (l20 : Operand)
    (hpc : m.pc = 155) (hst : m.stack = [])
    (hloc : m.locals = lc7 owed equity bounty gain loss settle l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : 0 < gain) (hgt : s1.liquidity < gain) :
    reachesErr liquidateProgram 15 m (.moveAbort 8) := by
  have hposT : decide ((0 : UInt64) < gain) = true := decide_eq_true hpos
  have hrew0 : (if (!decide ((0 : UInt64) < gain)) = true then 179 else 159) = 159 :=
    if_not_eq_true_of_true hposT
  have hle : ¬ (gain ≤ s1.liquidity) := by
    intro h
    have h1 := UInt64.le_iff_toNat_le.mp h
    have h2 := UInt64.lt_iff_toNat_lt.mp hgt
    omega
  have hleF : decide (gain ≤ s1.liquidity) = false := decide_eq_false_iff_not.mpr hle
  have hrew1 : (if (!decide (gain ≤ s1.liquidity)) = true then 166 else 165) = 166 :=
    if_not_eq_true_of_false hleF
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc7, lic, MarketState.read,
    AccountState.read, MarketState.balOf, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hposT,
    hrew0, hleF, hrew1, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_gain_overflow (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty loss settle gain : UInt64) (l20 : Operand)
    (hpc : m.pc = 155) (hst : m.stack = [])
    (hloc : m.locals = lc7 owed equity bounty gain loss settle l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : 0 < gain) (hle : gain ≤ s1.liquidity) (hov : settle + gain < settle) :
    reachesErr liquidateProgram 16 m .arithmeticOverflow := by
  have hposT : decide ((0 : UInt64) < gain) = true := decide_eq_true hpos
  have hrew0 : (if (!decide ((0 : UInt64) < gain)) = true then 179 else 159) = 159 :=
    if_not_eq_true_of_true hposT
  have hleT : decide (gain ≤ s1.liquidity) = true := decide_eq_true hle
  have hrew1 : (if (!decide (gain ≤ s1.liquidity)) = true then 166 else 165) = 165 :=
    if_not_eq_true_of_true hleT
  have hleP : (gain ≤ s1.liquidity) = True := eq_true hle
  have hovT : (settle + gain < settle) = True := eq_true hov
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc7, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hposT, hrew0, hleT, hrew1, hleP, hovT, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_gain_pos (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty loss settle gain : UInt64) (l20 : Operand)
    (hpc : m.pc = 155) (hst : m.stack = [])
    (hloc : m.locals = lc7 owed equity bounty gain loss settle l20)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : 0 < gain) (hle : gain ≤ s1.liquidity) (hnov : ¬ (settle + gain < settle)) :
    runN liquidateProgram 18 m = some { m with pc := 179, locals := lc8 owed equity bounty loss (settle + gain) l20 .uninit, mkt := { s1 with liquidity := s1.liquidity - gain } } := by
  have hposT : decide ((0 : UInt64) < gain) = true := decide_eq_true hpos
  have hrew0 : (if (!decide ((0 : UInt64) < gain)) = true then 179 else 159) = 159 :=
    if_not_eq_true_of_true hposT
  have hleT : decide (gain ≤ s1.liquidity) = true := decide_eq_true hle
  have hrew1 : (if (!decide (gain ≤ s1.liquidity)) = true then 166 else 165) = 165 :=
    if_not_eq_true_of_true hleT
  have hleP : (gain ≤ s1.liquidity) = True := eq_true hle
  have hnovF : (settle + gain < settle) = False := eq_false hnov
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc7, lc8, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hposT, hrew0, hleT, hrew1, hleP, hnovF, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]


def lc9 (equity bounty settle pay : UInt64) (l20 l13 l11 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) l11 (.u64 equity) l13 .uninit
    .uninit .uninit .uninit (.u64 pay) .uninit l20 .acctVal .uninit (.bal settle)

set_option linter.unusedSimpArgs false in
theorem liq_pay_settle (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty loss settle : UInt64) (l20 l13 : Operand)
    (hpc : m.pc = 179) (hst : m.stack = [])
    (hloc : m.locals = lc8 owed equity bounty loss settle l20 l13)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlt : U128.ofU64 settle < liqDebit owed loss) :
    runN liquidateProgram 18 m = some { m with pc := 200, locals := lc9 equity bounty settle settle l20 l13 (.u128 (liqDebit owed loss)) } := by
  have hno : U128.addOverflow (U128.ofU64 loss) (U128.ofU64 owed) = false :=
    U128.addOverflow_ofU64 loss owed
  simp only [liqDebit] at hlt
  have hd : decide (U128.ofU64 settle < (U128.ofU64 loss).add (U128.ofU64 owed)) = true :=
    decide_eq_true hlt
  have hT : (U128.ofU64 settle < (U128.ofU64 loss).add (U128.ofU64 owed)) = True :=
    eq_true (of_decide_eq_true hd)
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc8, lc9, lic, liqDebit,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hno, hd, hT,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_pay_debit (m : M) (s1 : MarketState) (a : AccountState)
    (owed equity bounty loss settle : UInt64) (l20 l13 : Operand)
    (hpc : m.pc = 179) (hst : m.stack = [])
    (hloc : m.locals = lc8 owed equity bounty loss settle l20 l13)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hge : ¬ (U128.ofU64 settle < liqDebit owed loss)) :
    runN liquidateProgram 17 m = some { m with pc := 200, locals := lc9 equity bounty settle (U128.toU64 (liqDebit owed loss)) l20 l13 .uninit } := by
  have hno : U128.addOverflow (U128.ofU64 loss) (U128.ofU64 owed) = false :=
    U128.addOverflow_ofU64 loss owed
  simp only [liqDebit] at hge
  have hd : decide (U128.ofU64 settle < (U128.ofU64 loss).add (U128.ofU64 owed)) = false :=
    decide_eq_false_iff_not.mpr hge
  have hT : (U128.ofU64 settle < (U128.ofU64 loss).add (U128.ofU64 owed)) = False :=
    eq_false (of_decide_eq_false hd)
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc8, lc9, lic, liqDebit,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hno, hd, hT,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]


def lc10 (equity bounty settle : UInt64) (l20 l13 l11 l18 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) l11 (.u64 equity) l13 .uninit
    .uninit .uninit .uninit l18 .uninit l20 .acctVal .uninit (.bal settle)

set_option linter.unusedSimpArgs false in
theorem liq_pay_join_zero (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle : UInt64) (l20 l13 l11 : Operand)
    (hpc : m.pc = 200) (hst : m.stack = [])
    (hloc : m.locals = lc9 equity bounty settle 0 l20 l13 l11)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    runN liquidateProgram 4 m = some { m with pc := 211, locals := lc10 equity bounty settle l20 l13 l11 (.u64 0) } := by
  have hd0 : decide ((0 : UInt64) < 0) = false := by decide
  have hT0 : ((0 : UInt64) < 0) = False := eq_false (of_decide_eq_false hd0)
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc9, lc10, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hd0, hT0,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_pay_join_overflow (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle pay : UInt64) (l20 l13 l11 : Operand)
    (hpc : m.pc = 200) (hst : m.stack = [])
    (hloc : m.locals = lc9 equity bounty settle pay l20 l13 l11)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : 0 < pay) (hle : pay ≤ settle)
    (hov : s1.liquidity + pay < s1.liquidity) :
    reachesErr liquidateProgram 9 m .arithmeticOverflow := by
  have hdT : decide ((0 : UInt64) < pay) = true := decide_eq_true hpos
  have hT : ((0 : UInt64) < pay) = True := eq_true (of_decide_eq_true hdT)
  have hleT : (pay ≤ settle) = True := eq_true hle
  have hovT : (s1.liquidity + pay < s1.liquidity) = True := eq_true hov
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc9, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hdT, hT, hleT, hovT, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true,
    ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_pay_join_pos (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle pay : UInt64) (l20 l13 l11 : Operand)
    (hpc : m.pc = 200) (hst : m.stack = [])
    (hloc : m.locals = lc9 equity bounty settle pay l20 l13 l11)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : 0 < pay) (hle : pay ≤ settle)
    (hnov : ¬ (s1.liquidity + pay < s1.liquidity)) :
    runN liquidateProgram 11 m = some { m with pc := 211, locals := lc10 equity bounty (settle - pay) l20 l13 l11 .uninit, mkt := { s1 with liquidity := s1.liquidity + pay } } := by
  have hdT : decide ((0 : UInt64) < pay) = true := decide_eq_true hpos
  have hT : ((0 : UInt64) < pay) = True := eq_true (of_decide_eq_true hdT)
  have hleT : (pay ≤ settle) = True := eq_true hle
  have hnovF : (s1.liquidity + pay < s1.liquidity) = False := eq_false hnov
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc9, lc10, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hdT, hT, hleT, hnovF, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true,
    ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]


theorem u64_sub_sub_of_le {a b : UInt64} (h : b ≤ a) : a - (a - b) = b := by
  apply UInt64.toNat_inj.mp
  have hle : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp h
  have h2 : (a - b) ≤ a := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le a b h]
    exact Nat.sub_le _ _
  rw [UInt64.toNat_sub_of_le a (a - b) h2, UInt64.toNat_sub_of_le a b h]
  omega

def lc11 (bounty equity balAmt : UInt64) (l20 l13 l11 l18 l22 : Operand) : List Operand :=
  lic .uninit .uninit .uninit .uninit .uninit (.u64 bounty) l11 (.u64 equity) l13 .uninit
    .uninit .uninit .uninit l18 .uninit l20 .acctVal l22 (.bal balAmt)

set_option linter.unusedSimpArgs false in
theorem liq_rest_overflow (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle : UInt64) (l20 l13 l11 l18 : Operand)
    (hpc : m.pc = 211) (hst : m.stack = [])
    (hloc : m.locals = lc10 equity bounty settle l20 l13 l11 l18)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlt : settle < bounty) :
    reachesErr liquidateProgram 3 m .arithmeticOverflow := by
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc10, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlt, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_rest_zero (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle : UInt64) (l20 l13 l11 l18 : Operand)
    (hpc : m.pc = 211) (hst : m.stack = [])
    (hloc : m.locals = lc10 equity bounty settle l20 l13 l11 l18)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : bounty ≤ settle) (hsub0 : settle - bounty = 0) :
    runN liquidateProgram 9 m = some { m with pc := 227, locals := lc11 bounty equity settle l20 l13 l11 l18 (.u64 (settle - bounty)) } := by
  have hnotlt : ¬ (settle < bounty) := by
    intro h
    have h1 := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hle
    omega
  have hnotltF : (settle < bounty) = False := eq_false hnotlt
  have hgtF : decide ((0 : UInt64) < settle - bounty) = false := by rw [hsub0]; rfl
  have hrew : (if (!decide ((0 : UInt64) < settle - bounty)) = true then 227 else 220) = 227 :=
    if_not_eq_true_of_false hgtF
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc10, lc11, lic, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hnotltF, hrew,
    decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_rest_pos (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle : UInt64) (l20 l13 l11 l18 : Operand)
    (hpc : m.pc = 211) (hst : m.stack = [])
    (hloc : m.locals = lc10 equity bounty settle l20 l13 l11 l18)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : bounty ≤ settle) (hpos : 0 < settle - bounty)
    (hrestle : settle - bounty ≤ settle)
    (hnov : ¬ (s1.insurance + (settle - bounty) < s1.insurance)) :
    runN liquidateProgram 16 m = some { m with pc := 227, locals := lc11 bounty equity bounty l20 l13 l11 l18 .uninit, mkt := { s1 with insurance := s1.insurance + (settle - bounty) } } := by
  have hnotlt : ¬ (settle < bounty) := by
    intro h
    have h1 := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hle
    omega
  have hnotltF : (settle < bounty) = False := eq_false hnotlt
  have hdT : decide ((0 : UInt64) < settle - bounty) = true := decide_eq_true hpos
  have hT : ((0 : UInt64) < settle - bounty) = True := eq_true (of_decide_eq_true hdT)
  have hrestleT : (settle - bounty ≤ settle) = True := eq_true hrestle
  have hnovF : (s1.insurance + (settle - bounty) < s1.insurance) = False := eq_false hnov
  have hback : settle - (settle - bounty) = bounty := u64_sub_sub_of_le hle
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc10, lc11, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hnotltF, hdT, hT, hrestleT, hnovF, hback, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_rest_join_overflow (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle : UInt64) (l20 l13 l11 l18 : Operand)
    (hpc : m.pc = 211) (hst : m.stack = [])
    (hloc : m.locals = lc10 equity bounty settle l20 l13 l11 l18)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : bounty ≤ settle) (hpos : 0 < settle - bounty)
    (hrestle : settle - bounty ≤ settle)
    (hov : s1.insurance + (settle - bounty) < s1.insurance) :
    reachesErr liquidateProgram 14 m .arithmeticOverflow := by
  have hnotlt : ¬ (settle < bounty) := by
    intro h
    have h1 := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hle
    omega
  have hnotltF : (settle < bounty) = False := eq_false hnotlt
  have hdT : decide ((0 : UInt64) < settle - bounty) = true := decide_eq_true hpos
  have hT : ((0 : UInt64) < settle - bounty) = True := eq_true (of_decide_eq_true hdT)
  have hrestleT : (settle - bounty ≤ settle) = True := eq_true hrestle
  have hovT : (s1.insurance + (settle - bounty) < s1.insurance) = True := eq_true hov
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc10, lic, MarketState.read,
    AccountState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hnotltF, hdT, hT, hrestleT, hovT, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true,
    ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]


set_option linter.unusedSimpArgs false in
theorem liq_size_long (m : M) (s1 : MarketState) (a : AccountState)
    (bounty equity balAmt : UInt64) (l20 l13 l11 l18 l22 : Operand)
    (hpc : m.pc = 227) (hst : m.stack = [])
    (hloc : m.locals = lc11 bounty equity balAmt l20 l13 l11 l18 l22)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlong : a.isLong = true) (hle : a.size ≤ s1.longSize) :
    runN liquidateProgram 15 m = some { m with pc := 252, mkt := { s1 with longSize := s1.longSize - a.size } } := by
  have hnotlt : ¬ (s1.longSize < a.size) := by
    intro h
    have h1 := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hle
    omega
  have hnotltF : (s1.longSize < a.size) = False := eq_false hnotlt
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc11, lic, MarketState.read,
    MarketState.write, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlong, hnotltF,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_size_short (m : M) (s1 : MarketState) (a : AccountState)
    (bounty equity balAmt : UInt64) (l20 l13 l11 l18 l22 : Operand)
    (hpc : m.pc = 227) (hst : m.stack = [])
    (hloc : m.locals = lc11 bounty equity balAmt l20 l13 l11 l18 l22)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlong : a.isLong = false) (hle : a.size ≤ s1.shortSize) :
    runN liquidateProgram 14 m = some { m with pc := 252, mkt := { s1 with shortSize := s1.shortSize - a.size } } := by
  have hnotlt : ¬ (s1.shortSize < a.size) := by
    intro h
    have h1 := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hle
    omega
  have hnotltF : (s1.shortSize < a.size) = False := eq_false hnotlt
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [runN, step, lc11, lic, MarketState.read,
    MarketState.write, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlong, hnotltF,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_size_long_overflow (m : M) (s1 : MarketState) (a : AccountState)
    (bounty equity balAmt : UInt64) (l20 l13 l11 l18 l22 : Operand)
    (hpc : m.pc = 227) (hst : m.stack = [])
    (hloc : m.locals = lc11 bounty equity balAmt l20 l13 l11 l18 l22)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlong : a.isLong = true) (hlt : s1.longSize < a.size) :
    reachesErr liquidateProgram 10 m .arithmeticOverflow := by
  have hltT : (s1.longSize < a.size) = True := eq_true hlt
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc11, lic, MarketState.read,
    MarketState.write, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlong, hltT,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_size_short_overflow (m : M) (s1 : MarketState) (a : AccountState)
    (bounty equity balAmt : UInt64) (l20 l13 l11 l18 l22 : Operand)
    (hpc : m.pc = 227) (hst : m.stack = [])
    (hloc : m.locals = lc11 bounty equity balAmt l20 l13 l11 l18 l22)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlong : a.isLong = false) (hlt : s1.shortSize < a.size) :
    reachesErr liquidateProgram 10 m .arithmeticOverflow := by
  have hltT : (s1.shortSize < a.size) = True := eq_true hlt
  rw [liquidateProgram]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, lc11, lic, MarketState.read,
    MarketState.write, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hlong, hltT,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false, if_not_eq_true_of_true,
    if_not_eq_true_of_false]

def lc13 (l20 l13 l11 l18 l22 : Operand) : List Operand :=
  [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
   .uninit, l11, .uninit, l13, .uninit, .uninit, .uninit, .uninit, l18, .uninit, l20, .acctVal,
   l22, .uninit]

set_option linter.unusedSimpArgs false in
theorem liq_finish (m : M) (s1 : MarketState) (a : AccountState)
    (bounty equity balAmt : UInt64) (l20 l13v l11 l18 l22 : Operand)
    (hpc : m.pc = 252) (hst : m.stack = [])
    (hloc : m.locals = lc11 bounty equity balAmt l20 l13v l11 l18 l22)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    runN liquidateProgram 37 m = some { m with pc := 289, locals := lc13 l20 l13v l11 l18 l22, stack := [.coin balAmt], acct := settleCloseAcct a } := by
  rw [liquidateProgram]
  simp (config := { maxSteps := 6000000 }) only [runN, step, lc11, lc13, lic, MarketState.read,
    AccountState.read, AccountState.write, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres,
    settleCloseAcct, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true, ite_not_false,
    if_not_eq_true_of_true, if_not_eq_true_of_false]

theorem liq_ret289 : liquidateProgram[289]? = some .ret := by decide


def LiqRun (B : Nat) (m : M) (res : Except Err (MarketState × AccountState × UInt64)) : Prop :=
  match res with
  | .ok p =>
      let (mkt', a', pay) := p
      ∃ (k : Nat) (m' : M), k ≤ B ∧ runN liquidateProgram k m = some m' ∧
        m'.pc = 289 ∧ m'.stack = [.coin pay] ∧ m'.mkt = mkt' ∧ m'.acct = a' ∧
        m'.acctPresent = true
  | .error e => ∃ k : Nat, k ≤ B ∧ reachesErr liquidateProgram k m e

def LiqExec (m : M) (res : Except Err (MarketState × AccountState × UInt64)) : Prop :=
  match res with
  | .ok p =>
      let (mkt', a', pay) := p
      ∃ m', exec liquidateProgram 290 m = .ok m' ∧
        m'.pc = 289 ∧ m'.stack = [.coin pay] ∧ m'.mkt = mkt' ∧ m'.acct = a'
  | .error e => exec liquidateProgram 290 m = .err e

set_option linter.unusedSimpArgs false in
theorem liq_exec_ok_290 (k : Nat) (m m' : M)
    (h : runN liquidateProgram k m = some m') (hk : k + 1 ≤ 290) (hpc : m'.pc = 289) :
    exec liquidateProgram 290 m = .ok m' := by
  have hins : liquidateProgram[m'.pc]? = some .ret := by rw [hpc]; exact liq_ret289
  have hdone : step liquidateProgram m' = .done m' := by simp only [step, hins]
  exact runN_exec_ok k m m' m' h hdone 290 hk

theorem liq_lift (res : Except Err (MarketState × AccountState × UInt64))
    (k1 B Bout : Nat) (m m1 : M) (hB : B + k1 ≤ Bout)
    (h1 : runN liquidateProgram k1 m = some m1) (h2 : LiqRun B m1 res) : LiqRun Bout m res := by
  cases res with
  | ok p =>
    rcases p with ⟨mkt', a', pay⟩
    simp only [LiqRun] at h2 ⊢
    rcases h2 with ⟨k, m', hk, hrun, hpc, hst, hmkt, hacct, hpres⟩
    refine ⟨k1 + k, m', by omega, ?_, hpc, hst, hmkt, hacct, hpres⟩
    exact runN_add k1 k m m1 m' h1 hrun
  | error e =>
    simp only [LiqRun] at h2 ⊢
    rcases h2 with ⟨k, hk, herr⟩
    exact ⟨k1 + k, by omega, reachesErr_runN_add h1 herr⟩

set_option linter.unusedSimpArgs false in
theorem liq_run_to_exec (res : Except Err (MarketState × AccountState × UInt64))
    (B : Nat) (m : M) (hB : B ≤ 289) (h : LiqRun B m res) : LiqExec m res := by
  cases res with
  | ok p =>
    rcases p with ⟨mkt', a', pay⟩
    simp only [LiqRun, LiqExec] at h ⊢
    rcases h with ⟨k, m', hk, hrun, hpc, hst, hmkt, hacct, hpres⟩
    exact ⟨m', liq_exec_ok_290 k m m' hrun (by omega) hpc, hpc, hst, hmkt, hacct⟩
  | error e =>
    simp only [LiqRun, LiqExec] at h ⊢
    rcases h with ⟨k, hk, herr⟩
    exact reachesErr_exec herr 290 (by omega)

theorem u64_eq_of_sub_eq_zero {a b : UInt64} (h : b ≤ a) (h0 : a - b = 0) : a = b := by
  apply UInt64.toNat_inj.mp
  have hle := UInt64.le_iff_toNat_le.mp h
  have hsub := congrArg UInt64.toNat h0
  rw [UInt64.toNat_sub_of_le a b h] at hsub
  simp at hsub
  exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub) hle

set_option linter.unusedSimpArgs false in
theorem liqFinal_run (m : M) (s1 : MarketState) (a : AccountState)
    (bounty equity balAmt : UInt64) (l20 l13 l11 l18 l22 : Operand)
    (hpc : m.pc = 227) (hst : m.stack = [])
    (hloc : m.locals = lc11 bounty equity balAmt l20 l13 l11 l18 l22)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hbal : balAmt = bounty) :
    LiqRun 52 m (liqFinal s1 a bounty) := by
  cases ha : a.isLong
  · by_cases hlt : s1.shortSize < a.size
    · have hmod : liqFinal s1 a bounty = .error .arithmeticOverflow := by
        simp [liqFinal, ha, hlt]
      rw [hmod]; simp only [LiqRun]
      exact ⟨10, by omega, liq_size_short_overflow m s1 a bounty equity balAmt l20 l13 l11 l18 l22
        hpc hst hloc hmkt hacct hpres ha hlt⟩
    · have hle : a.size ≤ s1.shortSize := by
        rw [UInt64.le_iff_toNat_le]
        have h' := hlt
        rw [UInt64.lt_iff_toNat_lt] at h'
        omega
      have hsz := liq_size_short m s1 a bounty equity balAmt l20 l13 l11 l18 l22
        hpc hst hloc hmkt hacct hpres ha hle
      let fin : MarketState := { s1 with shortSize := s1.shortSize - a.size }
      have hfin := liq_finish (m := { m with pc := 252, mkt := fin }) fin a bounty equity balAmt
        l20 l13 l11 l18 l22 rfl hst (by simpa using hloc) rfl (by simpa using hacct) hpres
      have hrun := runN_add 14 37 m { m with pc := 252, mkt := fin }
        { { m with pc := 252, mkt := fin } with pc := 289, locals := lc13 l20 l13 l11 l18 l22, stack := [.coin balAmt], acct := settleCloseAcct a }
        (by simpa [fin] using hsz) hfin
      have hmod : liqFinal s1 a bounty = .ok (fin, settleCloseAcct a, bounty) := by
        simp [liqFinal, ha, hlt, fin]
      rw [hmod]; simp only [LiqRun]
      refine ⟨51, _, by omega, by simpa using hrun, rfl, ?_, rfl, rfl, by simpa using hpres⟩
      simp [hbal]
  · by_cases hlt : s1.longSize < a.size
    · have hmod : liqFinal s1 a bounty = .error .arithmeticOverflow := by
        simp [liqFinal, ha, hlt]
      rw [hmod]; simp only [LiqRun]
      exact ⟨10, by omega, liq_size_long_overflow m s1 a bounty equity balAmt l20 l13 l11 l18 l22
        hpc hst hloc hmkt hacct hpres ha hlt⟩
    · have hle : a.size ≤ s1.longSize := by
        rw [UInt64.le_iff_toNat_le]
        have h' := hlt
        rw [UInt64.lt_iff_toNat_lt] at h'
        omega
      have hsz := liq_size_long m s1 a bounty equity balAmt l20 l13 l11 l18 l22
        hpc hst hloc hmkt hacct hpres ha hle
      let fin : MarketState := { s1 with longSize := s1.longSize - a.size }
      have hfin := liq_finish (m := { m with pc := 252, mkt := fin }) fin a bounty equity balAmt
        l20 l13 l11 l18 l22 rfl hst (by simpa using hloc) rfl (by simpa using hacct) hpres
      have hrun := runN_add 15 37 m { m with pc := 252, mkt := fin }
        { { m with pc := 252, mkt := fin } with pc := 289, locals := lc13 l20 l13 l11 l18 l22, stack := [.coin balAmt], acct := settleCloseAcct a }
        (by simpa [fin] using hsz) hfin
      have hmod : liqFinal s1 a bounty = .ok (fin, settleCloseAcct a, bounty) := by
        simp [liqFinal, ha, hlt, fin]
      rw [hmod]; simp only [LiqRun]
      refine ⟨52, _, by omega, by simpa using hrun, rfl, ?_, rfl, rfl, by simpa using hpres⟩
      simp [hbal]


theorem u64_sub_le_of_le {a b : UInt64} (h : b ≤ a) : a - b ≤ a := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le a b h]
  exact Nat.sub_le _ _

set_option linter.unusedSimpArgs false in
theorem liqRestStage_run (m : M) (s1 : MarketState) (a : AccountState)
    (equity bounty settle : UInt64) (l20 l13 l11 l18 : Operand)
    (hpc : m.pc = 211) (hst : m.stack = [])
    (hloc : m.locals = lc10 equity bounty settle l20 l13 l11 l18)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    LiqRun 68 m (liqRestStage s1 a bounty settle) := by
  by_cases hlt : settle < bounty
  · have hmod : liqRestStage s1 a bounty settle = .error .arithmeticOverflow := by
      simp [liqRestStage, hlt]
    rw [hmod]; simp only [LiqRun]
    exact ⟨3, by omega, liq_rest_overflow m s1 a equity bounty settle l20 l13 l11 l18
      hpc hst hloc hmkt hacct hpres hlt⟩
  · have hle : bounty ≤ settle := by
      rw [UInt64.le_iff_toNat_le]
      have h' := hlt
      rw [UInt64.lt_iff_toNat_lt] at h'
      omega
    have hnotlt : ¬ (settle < bounty) := hlt
    have hrestle : settle - bounty ≤ settle := u64_sub_le_of_le hle
    by_cases hpos : 0 < settle - bounty
    · by_cases hov : s1.insurance + (settle - bounty) < s1.insurance
      · have hmod : liqRestStage s1 a bounty settle = .error .arithmeticOverflow := by
          simp [liqRestStage, hnotlt, hpos, hov]
        rw [hmod]; simp only [LiqRun]
        exact ⟨14, by omega, liq_rest_join_overflow m s1 a equity bounty settle l20 l13 l11 l18
          hpc hst hloc hmkt hacct hpres hle hpos hrestle hov⟩
      · have hstep := liq_rest_pos m s1 a equity bounty settle l20 l13 l11 l18
          hpc hst hloc hmkt hacct hpres hle hpos hrestle hov
        let s4 : MarketState := { s1 with insurance := s1.insurance + (settle - bounty) }
        let m1 : M := { m with pc := 227, locals := lc11 bounty equity bounty l20 l13 l11 l18 .uninit, mkt := s4 }
        have hf := liqFinal_run m1 s4 a bounty equity bounty l20 l13 l11 l18 .uninit
          rfl (by simpa [m1] using hst) (by simp [m1, lc11]) rfl
          (by simpa [m1] using hacct) (by simpa [m1] using hpres) rfl
        have hlift := liq_lift (liqFinal s4 a bounty) 16 52 68 m m1 (by omega)
          (by simpa [m1, s4] using hstep) hf
        have hmod : liqRestStage s1 a bounty settle = liqFinal s4 a bounty := by
          simp [liqRestStage, hnotlt, hpos, hov, s4]
        rw [hmod]; exact hlift
    · have hsub0 : settle - bounty = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le settle bounty hle]
        change settle.toNat - bounty.toNat = 0
        have h': ¬ (0 : Nat) < settle.toNat - bounty.toNat := by
          have h'' := hpos
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le settle bounty hle] at h''
          simpa using h''
        omega
      have hseq : settle = bounty := u64_eq_of_sub_eq_zero hle hsub0
      have hstep := liq_rest_zero m s1 a equity bounty settle l20 l13 l11 l18
        hpc hst hloc hmkt hacct hpres hle hsub0
      let m1 : M := { m with pc := 227, locals := lc11 bounty equity settle l20 l13 l11 l18 (.u64 (settle - bounty)) }
      have hf := liqFinal_run m1 s1 a bounty equity settle l20 l13 l11 l18 (.u64 (settle - bounty))
        rfl (by simpa [m1] using hst) (by simp [m1, lc11]) (by simpa [m1] using hmkt)
        (by simpa [m1] using hacct) (by simpa [m1] using hpres) hseq
      have hlift := liq_lift (liqFinal s1 a bounty) 9 52 68 m m1 (by omega)
        (by simpa [m1] using hstep) hf
      have hmod : liqRestStage s1 a bounty settle = liqFinal s1 a bounty := by
        simp [liqRestStage, hnotlt, hpos]
      rw [hmod]
      exact hlift


theorem u64_eq_zero_of_not_pos {x : UInt64} (h : ¬ (0 : UInt64) < x) : x = 0 := by
  apply UInt64.toNat_inj.mp
  change x.toNat = 0
  have h' := h
  rw [UInt64.lt_iff_toNat_lt] at h'
  simp at h'
  omega

theorem u128_toU64_le_of_not_lt {d : U128} {s : UInt64} (h : ¬ U128.ofU64 s < d) :
    U128.toU64 d ≤ s := by
  rw [UInt64.le_iff_toNat_le, U128.toU64]
  have hv : d.val ≤ s.toNat := by
    have h1 : ¬ (U128.ofU64 s).val < d.val := fun hlt => h (Fin.lt_def.mpr hlt)
    have h2 : d.val ≤ (U128.ofU64 s).val := Nat.le_of_not_lt h1
    simpa [U128.ofU64_val] using h2
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hv (UInt64.toNat_lt s))]
  exact hv

set_option linter.unusedSimpArgs false in
theorem liqJoin_run (m : M) (s2 : MarketState) (a : AccountState)
    (equity bounty settle pay : UInt64) (l20 l13 l11 : Operand)
    (hpc : m.pc = 200) (hst : m.stack = [])
    (hloc : m.locals = lc9 equity bounty settle pay l20 l13 l11)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : pay ≤ settle) :
    LiqRun 79 m (liqJoinModel s2 a bounty settle pay) := by
  by_cases hpos : (0 : UInt64) < pay
  · by_cases hov : s2.liquidity + pay < s2.liquidity
    · have hmod : liqJoinModel s2 a bounty settle pay = .error .arithmeticOverflow := by
        simp [liqJoinModel, hpos, hov]
      rw [hmod]; simp only [LiqRun]
      exact ⟨9, by omega, liq_pay_join_overflow m s2 a equity bounty settle pay l20 l13 l11
        hpc hst hloc hmkt hacct hpres hpos hle hov⟩
    · have hstep := liq_pay_join_pos m s2 a equity bounty settle pay l20 l13 l11
        hpc hst hloc hmkt hacct hpres hpos hle hov
      let s3 : MarketState := { s2 with liquidity := s2.liquidity + pay }
      let m1 : M := { m with pc := 211, locals := lc10 equity bounty (settle - pay) l20 l13 l11 .uninit, mkt := s3 }
      have hrest := liqRestStage_run m1 s3 a equity bounty (settle - pay) l20 l13 l11 .uninit
        rfl (by simpa [m1] using hst) (by simp [m1, lc10]) rfl
        (by simpa [m1] using hacct) (by simpa [m1] using hpres)
      have hlift := liq_lift (liqRestStage s3 a bounty (settle - pay)) 11 68 79 m m1 (by omega)
        (by simpa [m1, s3] using hstep) hrest
      have hmod : liqJoinModel s2 a bounty settle pay = liqRestStage s3 a bounty (settle - pay) := by
        simp [liqJoinModel, hpos, hov, s3]
      rw [hmod]; exact hlift
  · have hpay0 : pay = 0 := u64_eq_zero_of_not_pos hpos
    have hloc' := hloc
    rw [hpay0] at hloc'
    have hstep := liq_pay_join_zero m s2 a equity bounty settle l20 l13 l11
      hpc hst hloc' hmkt hacct hpres
    let m1 : M := { m with pc := 211, locals := lc10 equity bounty settle l20 l13 l11 (.u64 0) }
    have hrest := liqRestStage_run m1 s2 a equity bounty settle l20 l13 l11 (.u64 0)
      rfl (by simpa [m1] using hst) (by simp [m1, lc10]) (by simpa [m1] using hmkt)
      (by simpa [m1] using hacct) (by simpa [m1] using hpres)
    have hlift := liq_lift (liqRestStage s2 a bounty settle) 4 68 79 m m1 (by omega)
      (by simpa [m1] using hstep) hrest
    have hmod : liqJoinModel s2 a bounty settle pay = liqRestStage s2 a bounty settle := by
      simp [liqJoinModel, hpos, hpay0]
    rw [hmod]; exact hlift


set_option linter.unusedSimpArgs false in
theorem liqPayCompute_run (m : M) (s2 : MarketState) (a : AccountState)
    (owed loss equity bounty settle : UInt64) (l20 l13 : Operand)
    (hpc : m.pc = 179) (hst : m.stack = [])
    (hloc : m.locals = lc8 owed equity bounty loss settle l20 l13)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    ∃ (pay : UInt64) (l11 : Operand) (k : Nat), k ≤ 18 ∧
      pay = (if decide (U128.ofU64 settle < liqDebit owed loss) then settle
        else UInt64.ofNat (liqDebit owed loss).val) ∧
      runN liquidateProgram k m = some { m with pc := 200, locals := lc9 equity bounty settle pay l20 l13 l11 } := by
  by_cases hlt : U128.ofU64 settle < liqDebit owed loss
  · have hpayEq : settle = (if decide (U128.ofU64 settle < liqDebit owed loss) then settle
        else UInt64.ofNat (liqDebit owed loss).val) := by simp [decide_eq_true hlt]
    refine ⟨settle, .u128 (liqDebit owed loss), 18, by omega, hpayEq, ?_⟩
    exact liq_pay_settle m s2 a owed equity bounty loss settle l20 l13
      hpc hst hloc hmkt hacct hpres hlt
  · have hpayEq : UInt64.ofNat (liqDebit owed loss).val =
        (if decide (U128.ofU64 settle < liqDebit owed loss) then settle
          else UInt64.ofNat (liqDebit owed loss).val) := by
      simp [decide_eq_false_iff_not.mpr hlt]
    refine ⟨UInt64.ofNat (liqDebit owed loss).val, .uninit, 17, by omega, hpayEq, ?_⟩
    exact liq_pay_debit m s2 a owed equity bounty loss settle l20 l13
      hpc hst hloc hmkt hacct hpres hlt

set_option linter.unusedSimpArgs false in
theorem liqPayStage_run (m : M) (s2 : MarketState) (a : AccountState)
    (owed loss equity bounty settle : UInt64) (l20 l13 : Operand)
    (hpc : m.pc = 179) (hst : m.stack = [])
    (hloc : m.locals = lc8 owed equity bounty loss settle l20 l13)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    LiqRun 97 m (liqPayStage s2 a owed loss bounty settle) := by
  obtain ⟨pay, l11, k, hk, hpayEq, hrun⟩ := liqPayCompute_run m s2 a owed loss equity bounty settle
    l20 l13 hpc hst hloc hmkt hacct hpres
  let m1 : M := { m with pc := 200, locals := lc9 equity bounty settle pay l20 l13 l11 }
  have hle : pay ≤ settle := by
    rw [hpayEq]
    by_cases hlt : U128.ofU64 settle < liqDebit owed loss
    · simp [decide_eq_true hlt]
    · simp [decide_eq_false_iff_not.mpr hlt]
      exact u128_toU64_le_of_not_lt hlt
  have hj := liqJoin_run m1 s2 a equity bounty settle pay l20 l13 l11 rfl
    (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
    (by simpa [m1] using hpres) hle
  have hlift := liq_lift (liqJoinModel s2 a bounty settle pay) k 79 97 m m1 (by omega)
    (by simpa [m1] using hrun) hj
  have hmodel : liqPayStage s2 a owed loss bounty settle = liqJoinModel s2 a bounty settle pay := by
    unfold liqPayStage
    rw [hpayEq]
  rw [hmodel]; exact hlift


set_option linter.unusedSimpArgs false in
theorem liqGainStage_run (m : M) (sV : MarketState) (a : AccountState)
    (owed loss equity bounty gain settle : UInt64) (l20 : Operand)
    (hpc : m.pc = 155) (hst : m.stack = [])
    (hloc : m.locals = lc7 owed equity bounty gain loss settle l20)
    (hmkt : m.mkt = sV) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsettle : settle = a.collateral) :
    LiqRun 115 m (liqGainStage sV a owed loss bounty gain) := by
  by_cases hpos : (0 : UInt64) < gain
  · by_cases hliq : sV.liquidity < gain
    · have hmod : liqGainStage sV a owed loss bounty gain = .error (.moveAbort 8) := by
        simp [liqGainStage, hpos, hliq]
      rw [hmod]; simp only [LiqRun]
      exact ⟨15, by omega, liq_gain_abort8 m sV a owed equity bounty loss settle gain l20
        hpc hst hloc hmkt hacct hpres hpos hliq⟩
    · have hle : gain ≤ sV.liquidity := by
        rw [UInt64.le_iff_toNat_le]
        have h' := hliq
        rw [UInt64.lt_iff_toNat_lt] at h'
        omega
      by_cases hov : a.collateral + gain < a.collateral
      · have hov' : settle + gain < settle := by rw [hsettle]; exact hov
        have hmod : liqGainStage sV a owed loss bounty gain = .error .arithmeticOverflow := by
          simp [liqGainStage, hpos, hliq, hov]
        rw [hmod]; simp only [LiqRun]
        exact ⟨16, by omega, liq_gain_overflow m sV a owed equity bounty loss settle gain l20
          hpc hst hloc hmkt hacct hpres hpos hle hov'⟩
      · have hnov' : ¬ (settle + gain < settle) := by rw [hsettle]; exact hov
        have hstep := liq_gain_pos m sV a owed equity bounty loss settle gain l20
          hpc hst hloc hmkt hacct hpres hpos hle hnov'
        let s2 : MarketState := { sV with liquidity := sV.liquidity - gain }
        let m1 : M := { m with pc := 179, locals := lc8 owed equity bounty loss (settle + gain) l20 .uninit, mkt := s2 }
        have hsettle' : settle + gain = a.collateral + gain := by rw [hsettle]
        have hpay := liqPayStage_run m1 s2 a owed loss equity bounty (settle + gain) l20 .uninit
          rfl (by simpa [m1] using hst) (by simp [m1, lc8]) rfl
          (by simpa [m1] using hacct) (by simpa [m1] using hpres)
        have hlift := liq_lift (liqPayStage s2 a owed loss bounty (settle + gain)) 18 97 115 m m1
          (by omega) (by simpa [m1, s2] using hstep) hpay
        have hmod : liqGainStage sV a owed loss bounty gain =
            liqPayStage s2 a owed loss bounty (a.collateral + gain) := by
          simp [liqGainStage, hpos, hliq, hov, s2]
        rw [hmod, ← hsettle']
        exact hlift
  · have hg0 : gain = 0 := u64_eq_zero_of_not_pos hpos
    have hloc' := hloc
    rw [hg0] at hloc'
    have hstep := liq_gain_zero m sV a owed equity bounty loss settle l20
      hpc hst hloc' hmkt hacct hpres
    let m1 : M := { m with pc := 179, locals := lc8 owed equity bounty loss settle l20 (.u64 0) }
    have hpay := liqPayStage_run m1 sV a owed loss equity bounty settle l20 (.u64 0)
      rfl (by simpa [m1] using hst) (by simp [m1, lc8]) (by simpa [m1] using hmkt)
      (by simpa [m1] using hacct) (by simpa [m1] using hpres)
    have hlift := liq_lift (liqPayStage sV a owed loss bounty settle) 4 97 115 m m1 (by omega)
      (by simpa [m1] using hstep) hpay
    have hmod : liqGainStage sV a owed loss bounty gain =
        liqPayStage sV a owed loss bounty a.collateral := by
      simp [liqGainStage, hpos, hg0]
    rw [hmod, ← hsettle]
    exact hlift


set_option linter.unusedSimpArgs false in
theorem liqAfterMmr_safe_run (m : M) (s1 : MarketState) (a : AccountState)
    (p owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 105) (hst : m.stack = [])
    (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hmmr : liqMmrSafe notional s1.mmrBps)
    (h100 : liqMul100Safe notional)
    (hmul100 : notional = 0 ∨ U128.div (U128.mul notional (U128.ofU64 100)) notional
      = U128.ofU64 100)
    (hlt : U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
      U128.mul notional (U128.ofU64 s1.mmrBps)) :
    LiqRun 163 m (liqAfterCalc s1 a p owed equity notional) := by
  have hdT : decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
      U128.mul notional (U128.ofU64 s1.mmrBps)) = true := decide_eq_true hlt
  have hmmrT : liqMmrSafe notional s1.mmrBps = True := eq_true hmmr
  have h100T : liqMul100Safe notional = True := eq_true h100
  have hbStep : ∃ (l20 : Operand) (bounty : UInt64),
      bounty = liqBounty equity notional ∧
      ∃ k : Nat, k ≤ 17 ∧ runN liquidateProgram k m =
        some { m with pc := 124, locals := lc5 p owed equity bounty l20 } := by
    by_cases hb : equity < liqRaw notional
    · have hd : decide (equity < liqRaw notional) = true := decide_eq_true hb
      refine ⟨.u64 (liqRaw notional), equity, ?_, 17, by omega, ?_⟩
      · simp [liqBounty, hd]
      · exact liq_bounty_high m p s1 a owed equity notional hpc hst hloc hmkt hacct hpres
          hmul100 hb
    · have hd : decide (equity < liqRaw notional) = false := decide_eq_false_iff_not.mpr hb
      refine ⟨.uninit, liqRaw notional, ?_, 16, by omega, ?_⟩
      · simp [liqBounty, hd]
      · exact liq_bounty_low m p s1 a owed equity notional hpc hst hloc hmkt hacct hpres
          hmul100 hb
  rcases hbStep with ⟨l20, bounty, hbounty, k1, hk1, hrun1⟩
  have hpnl := liq_pnl (m := { m with pc := 124, locals := lc5 p owed equity bounty l20 })
    p s1 a owed equity bounty l20 rfl (by simpa using hst) rfl (by simpa using hmkt)
    (by simpa using hacct) (by simpa using hpres)
  let gain1 : UInt64 := pnlResult a.size a.entryPrice p a.isLong
  let loss1 : UInt64 := pnlResult a.size p a.entryPrice a.isLong
  let m2 : M := { m with pc := 148, locals := lc6 owed equity bounty gain1 loss1 l20 }
  have hrun2 : runN liquidateProgram (k1 + 24) m = some m2 := by
    have h1 := runN_add k1 24 m { m with pc := 124, locals := lc5 p owed equity bounty l20 } m2
      hrun1 (by simpa [m2] using hpnl)
    simpa using h1
  by_cases hcol : a.collateral > s1.vault
  · have hstep := liq_splitVault_abort m2 s1 a owed equity bounty
      (pnlResult a.size a.entryPrice p a.isLong)
      (pnlResult a.size p a.entryPrice a.isLong) l20 rfl (by simpa [m2] using hst) rfl
      (by simpa [m2] using hmkt) (by simpa [m2] using hacct) (by simpa [m2] using hpres) hcol
    have herr := reachesErr_runN_add hrun2 hstep
    have hmod : liqAfterCalc s1 a p owed equity notional = .error (.moveAbort 0x2000b) := by
      simp [liqAfterCalc, hmmrT, hdT, h100T, hcol]
    rw [hmod]; simp only [LiqRun]
    exact ⟨k1 + 24 + 5, by omega, herr⟩
  · have hleVault : a.collateral ≤ s1.vault := by
      rw [UInt64.le_iff_toNat_le]
      have h' : ¬ (s1.vault < a.collateral) := hcol
      rw [UInt64.lt_iff_toNat_lt] at h'
      omega
    have hsplit := liq_splitVault m2 s1 a owed equity bounty
      (pnlResult a.size a.entryPrice p a.isLong)
      (pnlResult a.size p a.entryPrice a.isLong) l20 rfl (by simpa [m2] using hst) rfl
      (by simpa [m2] using hmkt) (by simpa [m2] using hacct) (by simpa [m2] using hpres) hleVault
    let sV : MarketState := { s1 with vault := s1.vault - a.collateral }
    have hrun3 : runN liquidateProgram (k1 + 24 + 7) m = some { m2 with pc := 155, locals := lc7 owed equity bounty (pnlResult a.size a.entryPrice p a.isLong) (pnlResult a.size p a.entryPrice a.isLong) a.collateral l20, mkt := sV } := by
      have h3 := runN_add (k1 + 24) 7 m m2 _ hrun2 (by simpa [sV] using hsplit)
      simpa [Nat.add_assoc] using h3
    let m3 : M := { m with pc := 155, locals := lc7 owed equity bounty (pnlResult a.size a.entryPrice p a.isLong) (pnlResult a.size p a.entryPrice a.isLong) a.collateral l20, mkt := sV }
    have hgain := liqGainStage_run m3 sV a owed
      (pnlResult a.size p a.entryPrice a.isLong) equity bounty
      (pnlResult a.size a.entryPrice p a.isLong) a.collateral l20
      rfl (by simpa [m3] using hst) (by simp [m3, lc7]) rfl
      (by simpa [m3] using hacct) (by simpa [m3] using hpres) rfl
    have hlift := liq_lift
      (liqGainStage sV a owed (pnlResult a.size p a.entryPrice a.isLong) bounty
        (pnlResult a.size a.entryPrice p a.isLong))
      (k1 + 24 + 7) 115 163 m m3 (by omega)
      (by simpa [m3] using hrun3) hgain
    have hcolF : (a.collateral > s1.vault) = False := eq_false hcol
    have hmod : liqAfterCalc s1 a p owed equity notional =
        liqGainStage sV a owed (pnlResult a.size p a.entryPrice a.isLong) bounty
          (pnlResult a.size a.entryPrice p a.isLong) := by
      simp [liqAfterCalc, hmmrT, hdT, h100T, hcolF, hbounty, sV, liqBounty]
    rw [hmod]; exact hlift


set_option linter.unusedSimpArgs false in
theorem liqAfterMmr_run (m : M) (s1 : MarketState) (a : AccountState)
    (p owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 105) (hst : m.stack = [])
    (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hmmr : liqMmrSafe notional s1.mmrBps)
    (hlt : U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
      U128.mul notional (U128.ofU64 s1.mmrBps)) :
    LiqRun 163 m (liqAfterCalc s1 a p owed equity notional) := by
  by_cases h100 : liqMul100Safe notional
  · have hmul100 : notional = 0 ∨
        U128.div (U128.mul notional (U128.ofU64 100)) notional = U128.ofU64 100 := by
      simpa [liqMul100Safe, liqMulSafe] using h100
    exact liqAfterMmr_safe_run m s1 a p owed equity notional hpc hst hloc hmkt hacct hpres
      hmmr h100 hmul100 hlt
  · have hdT : decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
        U128.mul notional (U128.ofU64 s1.mmrBps)) = true := decide_eq_true hlt
    have hmmrT : liqMmrSafe notional s1.mmrBps = True := eq_true hmmr
    have h100F : liqMul100Safe notional = False := eq_false h100
    have hmod : liqAfterCalc s1 a p owed equity notional = .error .arithmeticOverflow := by
      simp [liqAfterCalc, hmmrT, hdT, h100F]
    rw [hmod]; simp only [LiqRun]
    exact ⟨3, by omega, liq_mul100_overflow m p s1 a owed equity notional
      hpc hst hloc hmkt hacct hpres h100⟩


set_option linter.unusedSimpArgs false in
theorem liq_init_abort3 (s : MarketState) (a : AccountState) (present : Bool)
    (ts ma now : UInt64) :
    reachesErr liquidateProgram 2 (liquidateInit s a present 0 ts ma now) (.moveAbort 3) := by
  rw [liquidateProgram]
  simp (config := { maxSteps := 300000 }) only [reachesErr, runN, step, liquidateInit,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd, ite_not_true,
    ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_init_abort2 (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64) (hp : p ≠ 0) (hfr : ¬ (ts ≤ now ∧ now - ts ≤ ma)) :
    reachesErr liquidateProgram 2 (liquidateInit s a present p ts ma now) (.moveAbort 2) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hfr
  rw [liquidateProgram]
  simp (config := { maxSteps := 300000 }) only [reachesErr, runN, step, liquidateInit,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpF, hfrF, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_init_accrue_err (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64) (e : Err) (hp : p ≠ 0)
    (hfr : ts ≤ now ∧ now - ts ≤ ma) (hacc : accrueModel s p now = .error e) :
    reachesErr liquidateProgram 8 (liquidateInit s a present p ts ma now) e := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  rw [liquidateProgram]
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, step, liquidateInit,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpF, hfrT, hacc, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liq_init_absent (s s1 : MarketState) (a : AccountState)
    (p ts ma now : UInt64) (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) :
    reachesErr liquidateProgram 19 (liquidateInit s a false p ts ma now) (.moveAbort 5) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  rw [liquidateProgram]
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, step, liquidateInit,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpF, hfrT, hacc, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd,
    ite_not_true, ite_not_false, if_not_eq_true_of_true, if_not_eq_true_of_false]

set_option linter.unusedSimpArgs false in
theorem liqAfterCalc_run (m : M) (s1 : MarketState) (a : AccountState)
    (p owed equity : UInt64) (notional : U128)
    (hpc : m.pc = 86) (hst : m.stack = [])
    (hloc : m.locals = lc4 p owed equity notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    LiqRun 176 m (liqAfterCalc s1 a p owed equity notional) := by
  by_cases hmmr : liqMmrSafe notional s1.mmrBps
  · have hmul : notional = 0 ∨ U128.div (U128.mul notional (U128.ofU64 s1.mmrBps)) notional
        = U128.ofU64 s1.mmrBps := by simpa [liqMmrSafe, liqMulSafe] using hmmr
    have hmmrT : liqMmrSafe notional s1.mmrBps = True := eq_true hmmr
    by_cases hlt : U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
        U128.mul notional (U128.ofU64 s1.mmrBps)
    · have hstep := liq_mmr_ok m p s1 a owed equity notional hpc hst hloc hmkt hacct hpres hmul hlt
      let m1 : M := { m with pc := 105 }
      have hrest := liqAfterMmr_run m1 s1 a p owed equity notional rfl (by simpa [m1] using hst)
        (by simpa [m1] using hloc) (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
        (by simpa [m1] using hpres) hmmr hlt
      exact liq_lift (liqAfterCalc s1 a p owed equity notional) 13 163 176 m m1 (by omega)
        (by simpa [m1] using hstep) hrest
    · have hstep := liq_mmr_abort10 m p s1 a owed equity notional hpc hst hloc hmkt hacct hpres
        hmul hlt
      have hdF : decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
          U128.mul notional (U128.ofU64 s1.mmrBps)) = false := decide_eq_false_iff_not.mpr hlt
      have hmod : liqAfterCalc s1 a p owed equity notional = .error (.moveAbort 10) := by
        simp [liqAfterCalc, hmmrT, hdF]
      rw [hmod]; simp only [LiqRun]
      exact ⟨17, by omega, hstep⟩
  · have hmmrF : liqMmrSafe notional s1.mmrBps = False := eq_false hmmr
    have hmod : liqAfterCalc s1 a p owed equity notional = .error .arithmeticOverflow := by
      simp [liqAfterCalc, hmmrF]
    rw [hmod]; simp only [LiqRun]
    exact ⟨9, by omega, liq_mmr_overflow m p s1 a owed equity notional hpc hst hloc hmkt hacct hpres
      hmmr⟩

set_option linter.unusedSimpArgs false in
theorem liqAfterAcc_run (m : M) (s1 : MarketState) (a : AccountState) (p : UInt64)
    (hpc : m.pc = 40) (hst : m.stack = [])
    (hloc : m.locals = lc2 p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    LiqRun 218 m (liqAfterAcc s1 a p) := by
  cases ha : a.isLong
  · have hstep0 := liq_accNow_short m p s1 a hpc hst hloc hmkt hacct hpres ha
    let m1 : M := { m with pc := 53, locals := lc3 p s1.fundingShort }
    by_cases hs : fundingOwedSafe a.size s1.fundingShort a.fundingEntry
    · have hpre := liq_calc_prefix m1 p s1 a s1.fundingShort rfl (by simpa [m1] using hst) rfl
        (by simpa [m1] using hmkt) (by simpa [m1] using hacct) (by simpa [m1] using hpres) hs
      let m2 : M := { m1 with pc := 86, locals := lc4 p (liqOwed a s1.fundingShort) (liqEquity a p (liqOwed a s1.fundingShort)) (liqNotional a p) }
      have hnext := liqAfterCalc_run m2 s1 a p (liqOwed a s1.fundingShort)
        (liqEquity a p (liqOwed a s1.fundingShort)) (liqNotional a p) rfl
        (by simpa [m2] using hst) rfl (by simpa [m2] using hmkt) (by simpa [m2] using hacct)
        (by simpa [m2] using hpres)
      have hrun := runN_add 8 33 m m1 m2 (by simpa [m1] using hstep0) (by simpa [m2] using hpre)
      have hlift := liq_lift (liqAfterCalc s1 a p (liqOwed a s1.fundingShort)
        (liqEquity a p (liqOwed a s1.fundingShort)) (liqNotional a p)) 41 176 218 m m2
        (by omega) (by simpa using hrun) hnext
      have hmod : liqAfterAcc s1 a p = liqAfterCalc s1 a p (liqOwed a s1.fundingShort)
          (liqEquity a p (liqOwed a s1.fundingShort)) (liqNotional a p) := by
        simp [liqAfterAcc, liqOwed, liqEquity, liqNotional, ha, hs]
      rw [hmod]; exact hlift
    · have herr := liq_calc_overflow m1 p s1 a s1.fundingShort rfl (by simpa [m1] using hst) rfl
        (by simpa [m1] using hmkt) (by simpa [m1] using hacct) (by simpa [m1] using hpres) hs
      have herr' : reachesErr liquidateProgram 17 m .arithmeticOverflow :=
        reachesErr_runN_add (k1 := 8) (k2 := 9)
          (m := m) (m1 := m1) (e := .arithmeticOverflow)
          (by simpa [m1] using hstep0) herr
      have hmod : liqAfterAcc s1 a p = .error .arithmeticOverflow := by
        simp [liqAfterAcc, ha, hs]
      rw [hmod]; simp only [LiqRun]
      exact ⟨17, by omega, herr'⟩
  · have hstep0 := liq_accNow_long m p s1 a hpc hst hloc hmkt hacct hpres ha
    let m1 : M := { m with pc := 53, locals := lc3 p s1.fundingLong }
    by_cases hs : fundingOwedSafe a.size s1.fundingLong a.fundingEntry
    · have hpre := liq_calc_prefix m1 p s1 a s1.fundingLong rfl (by simpa [m1] using hst) rfl
        (by simpa [m1] using hmkt) (by simpa [m1] using hacct) (by simpa [m1] using hpres) hs
      let m2 : M := { m1 with pc := 86, locals := lc4 p (liqOwed a s1.fundingLong) (liqEquity a p (liqOwed a s1.fundingLong)) (liqNotional a p) }
      have hnext := liqAfterCalc_run m2 s1 a p (liqOwed a s1.fundingLong)
        (liqEquity a p (liqOwed a s1.fundingLong)) (liqNotional a p) rfl
        (by simpa [m2] using hst) rfl (by simpa [m2] using hmkt) (by simpa [m2] using hacct)
        (by simpa [m2] using hpres)
      have hrun := runN_add 9 33 m m1 m2 (by simpa [m1] using hstep0) (by simpa [m2] using hpre)
      have hlift := liq_lift (liqAfterCalc s1 a p (liqOwed a s1.fundingLong)
        (liqEquity a p (liqOwed a s1.fundingLong)) (liqNotional a p)) 42 176 218 m m2
        (by omega) (by simpa using hrun) hnext
      have hmod : liqAfterAcc s1 a p = liqAfterCalc s1 a p (liqOwed a s1.fundingLong)
          (liqEquity a p (liqOwed a s1.fundingLong)) (liqNotional a p) := by
        simp [liqAfterAcc, liqOwed, liqEquity, liqNotional, ha, hs]
      rw [hmod]; exact hlift
    · have herr := liq_calc_overflow m1 p s1 a s1.fundingLong rfl (by simpa [m1] using hst) rfl
        (by simpa [m1] using hmkt) (by simpa [m1] using hacct) (by simpa [m1] using hpres) hs
      have herr' : reachesErr liquidateProgram 18 m .arithmeticOverflow :=
        reachesErr_runN_add (k1 := 9) (k2 := 9)
          (m := m) (m1 := m1) (e := .arithmeticOverflow)
          (by simpa [m1] using hstep0) herr
      have hmod : liqAfterAcc s1 a p = .error .arithmeticOverflow := by
        simp [liqAfterAcc, ha, hs]
      rw [hmod]; simp only [LiqRun]
      exact ⟨18, by omega, herr'⟩

set_option linter.unusedSimpArgs false in
theorem liqBorrow_run (m : M) (s1 : MarketState) (a : AccountState) (p : UInt64)
    (hpc : m.pc = 21) (hst : m.stack = [])
    (hloc : m.locals = lc1 p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    LiqRun 231 m (if a.size = 0 then .error (.moveAbort 13) else liqAfterAcc s1 a p) := by
  by_cases hsize : a.size = 0
  · have hmod : (if a.size = 0 then .error (.moveAbort 13) else liqAfterAcc s1 a p)
        = .error (.moveAbort 13) := by simp [hsize]
    rw [hmod]; simp only [LiqRun]
    exact ⟨17, by omega, liq_borrow_size0 m p s1 a hpc hst hloc hmkt hacct hpres hsize⟩
  · have hmod : (if a.size = 0 then .error (.moveAbort 13) else liqAfterAcc s1 a p)
        = liqAfterAcc s1 a p := by simp [hsize]
    rw [hmod]
    have hstep := liq_borrow m p s1 a hpc hst hloc hmkt hacct hpres hsize
    let m1 : M := { m with pc := 40, locals := lc2 p }
    have hnext := liqAfterAcc_run m1 s1 a p rfl (by simpa [m1] using hst) rfl
      (by simpa [m1] using hmkt) (by simpa [m1] using hacct) (by simpa [m1] using hpres)
    exact liq_lift (liqAfterAcc s1 a p) 13 218 231 m m1 (by omega)
      (by simpa [m1] using hstep) hnext

set_option linter.unusedSimpArgs false in
theorem liquidate_exec (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64) :
    LiqExec (liquidateInit s a present p ts ma now)
      (liquidateModel s a present p ts ma now) := by
  by_cases hp : p = 0
  · subst p
    have hmod : liquidateModel s a present 0 ts ma now = .error (.moveAbort 3) := by
      simp [liquidateModel]
    rw [hmod]
    refine liq_run_to_exec _ 2 _ (by omega) ?_
    simp only [LiqRun]
    exact ⟨2, by omega, liq_init_abort3 s a present ts ma now⟩
  · by_cases hfr : ts ≤ now ∧ now - ts ≤ ma
    · have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
      have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
      cases hacc : accrueModel s p now with
      | error e =>
        have hmod : liquidateModel s a present p ts ma now = .error e := by
          simp [liquidateModel, hpF, hfrT, hacc]
        rw [hmod]
        refine liq_run_to_exec _ 8 _ (by omega) ?_
        simp only [LiqRun]
        exact ⟨8, by omega, liq_init_accrue_err s a present p ts ma now e hp hfr hacc⟩
      | ok s1 =>
        by_cases hpres : present = true
        · subst hpres
          have hmod : liquidateModel s a true p ts ma now =
              (if a.size = 0 then .error (.moveAbort 13) else liqAfterAcc s1 a p) := by
            simp [liquidateModel, hpF, hfrT, hacc]
          rw [hmod]
          have hguard := liq_guard s s1 a p ts ma now hp hfr hacc
          let m1 : M := { liquidateInit s a true p ts ma now with pc := 21, locals := lc1 p, stack := [], mkt := s1 }
          have hborrow := liqBorrow_run m1 s1 a p rfl rfl rfl rfl rfl rfl
          have hlift := liq_lift (if a.size = 0 then .error (.moveAbort 13) else liqAfterAcc s1 a p)
            15 231 246 (liquidateInit s a true p ts ma now) m1 (by omega)
            (by simpa [m1] using hguard) hborrow
          exact liq_run_to_exec _ 246 _ (by omega) hlift
        · have hpf : present = false := by cases present <;> simp_all
          subst hpf
          have hmod : liquidateModel s a false p ts ma now = .error (.moveAbort 5) := by
            simp [liquidateModel, hpF, hfrT, hacc]
          rw [hmod]
          refine liq_run_to_exec _ 19 _ (by omega) ?_
          simp only [LiqRun]
          exact ⟨19, by omega, liq_init_absent s s1 a p ts ma now hp hfr hacc⟩
    · have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
      have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hfr
      have hmod : liquidateModel s a present p ts ma now = .error (.moveAbort 2) := by
        simp [liquidateModel, hpF, hfrF]
      rw [hmod]
      refine liq_run_to_exec _ 2 _ (by omega) ?_
      simp only [LiqRun]
      exact ⟨2, by omega, liq_init_abort2 s a present p ts ma now hp hfr⟩

end Spec




















