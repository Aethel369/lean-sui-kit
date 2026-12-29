import Spec.MoveVM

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
   .balSplitField 10,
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

set_option linter.unusedSimpArgs false in
/-- `liquidate`: the model of the 290 instructions. `price_checked` (abort 3/2), `accrueModel`, account presence
(abort 5), `size > 0` (abort 13), owed, equity, notional, the MMR guard (abort 10), bounty = min(raw, equity),
gain/loss (pnl), vault split of collateral, optional liquidity split/join for a gain (abort 8 if insolvent),
`pay = min(debit, settle)`, optional liquidity join, `rest = settle - bounty` to insurance, long/short size
decrease, zeroing of the account fields and `Coin<SUI>` payout. Arithmetic overflow guards of the balance
splits/joins and of the u128 products `equity*10000`, `notional*mmr_bps`, `notional*100` are hypotheses of
`liquidate_exec`. -/
def liquidateModel (s : MarketState) (a : AccountState) (present : Bool) (p ts ma now : UInt64) : Except Err (MarketState × AccountState × UInt64) :=
  if decide (p = 0) then .error (.moveAbort 3)
  else if decide (ts ≤ now ∧ now - ts ≤ ma) then
    match accrueModel s p now with
    | .error e => .error e
    | .ok s1 =>
      if !present then .error (.moveAbort 5)
      else if a.size = 0 then .error (.moveAbort 13)
      else
        let accNow : U128 := if a.isLong then s1.fundingLong else s1.fundingShort
        let owed : UInt64 := fundingOwedResult a.size accNow a.fundingEntry
        let equity : UInt64 := equityModel a.collateral a.size a.entryPrice p owed a.isLong
        let notional : U128 := notionalResult a.size p
        if !(decide (U128.mul (U128.ofU64 equity) (U128.ofNat 10000) <
            U128.mul notional (U128.ofU64 s1.mmrBps))) then .error (.moveAbort 10)
        else if a.collateral > s1.vault then .error (.moveAbort 0x2000b)
        else
          let rawBounty : UInt64 :=
            (U128.div (U128.mul notional (U128.ofU64 100)) (U128.ofNat 10000)).toU64
          let bounty : UInt64 := if decide (equity < rawBounty) then equity else rawBounty
          let gain : UInt64 := pnlResult a.size a.entryPrice p a.isLong
          let loss : UInt64 := pnlResult a.size p a.entryPrice a.isLong
          let sV : MarketState := { s1 with vault := s1.vault - a.collateral }
          let settle0 : UInt64 := a.collateral
          if 0 < gain then
            if sV.liquidity < gain then .error (.moveAbort 8)
            else if a.collateral + gain < a.collateral then .error .arithmeticOverflow
            else
              let sV2 : MarketState := { sV with liquidity := sV.liquidity - gain }
              let settle1 : UInt64 := a.collateral + gain
              let debit : U128 := U128.add (U128.ofU64 loss) (U128.ofU64 owed)
              let pay : UInt64 :=
                if decide (U128.ofU64 settle1 < debit) then settle1 else UInt64.ofNat debit.val
              let sV3 : MarketState :=
                if 0 < pay then
                  if sV2.liquidity + pay < sV2.liquidity then sV2
                  else { sV2 with liquidity := sV2.liquidity + pay }
                else sV2
              if 0 < pay ∧ sV2.liquidity + pay < sV2.liquidity then .error .arithmeticOverflow
              else
                let settle2 : UInt64 := if 0 < pay then settle1 - pay else settle1
                let rest : UInt64 := settle2 - bounty
                if settle2 < bounty then .error .arithmeticOverflow
                else
                  let sV4 : MarketState :=
                    if 0 < rest then
                      if sV3.insurance + rest < sV3.insurance then sV3
                      else { sV3 with insurance := sV3.insurance + rest }
                    else sV3
                  if 0 < rest ∧ sV3.insurance + rest < sV3.insurance then .error .arithmeticOverflow
                  else
                    let fin : MarketState :=
                      if a.isLong then
                        if sV4.longSize < a.size then sV4
                        else { sV4 with longSize := sV4.longSize - a.size }
                      else
                        if sV4.shortSize < a.size then sV4
                        else { sV4 with shortSize := sV4.shortSize - a.size }
                    if a.isLong ∧ sV4.longSize < a.size then .error .arithmeticOverflow
                    else if ¬ a.isLong ∧ sV4.shortSize < a.size then .error .arithmeticOverflow
                    else .ok (fin, settleCloseAcct a, settle2 - bounty)
          else
            let debit : U128 := U128.add (U128.ofU64 loss) (U128.ofU64 owed)
            let pay : UInt64 := if decide (U128.ofU64 settle0 < debit) then settle0 else UInt64.ofNat debit.val
            let sV2 : MarketState :=
              if 0 < pay then
                if sV.liquidity + pay < sV.liquidity then sV
                else { sV with liquidity := sV.liquidity + pay }
              else sV
            if 0 < pay ∧ sV.liquidity + pay < sV.liquidity then .error .arithmeticOverflow
            else
              let settle2 : UInt64 := if 0 < pay then settle0 - pay else settle0
              let rest : UInt64 := settle2 - bounty
              if settle2 < bounty then .error .arithmeticOverflow
              else
                let sV4 : MarketState :=
                  if 0 < rest then
                    if sV2.insurance + rest < sV2.insurance then sV2
                    else { sV2 with insurance := sV2.insurance + rest }
                  else sV2
                if 0 < rest ∧ sV2.insurance + rest < sV2.insurance then .error .arithmeticOverflow
                else
                  let fin : MarketState :=
                    if a.isLong then
                      if sV4.longSize < a.size then sV4
                      else { sV4 with longSize := sV4.longSize - a.size }
                    else
                      if sV4.shortSize < a.size then sV4
                      else { sV4 with shortSize := sV4.shortSize - a.size }
                  if a.isLong ∧ sV4.longSize < a.size then .error .arithmeticOverflow
                  else if ¬ a.isLong ∧ sV4.shortSize < a.size then .error .arithmeticOverflow
                  else .ok (fin, settleCloseAcct a, settle2 - bounty)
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

end Spec
