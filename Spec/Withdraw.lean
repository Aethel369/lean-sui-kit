import Spec.Perps
import Spec.SettleClose

/-!
# `perps::market::withdraw` end-to-end

`Spec/Perps.lean` refines `withdraw` as six padded tramos (`withdrawGuard_exec`,
`withdrawGate_exec`, `withdrawLedger_exec`, `withdrawAbort6_exec`, `withdrawKept_exec`,
`withdrawPay_exec`).  This file composes those slices on the single 172-instruction
`withdrawProgram` literal reconstructed in `Spec/Perps.lean`, and proves one
end-to-end theorem `withdraw_exec` with the model `withdrawModel`.

The model follows the bytecode in order: positive amount (`Abort 1`), price check
(`Abort 3`/`Abort 2`), `accrueModel`, presence (`Abort 5`), ledger guard
`owed < collateral` (`Abort 6`), `amount ≤ free` (`Abort 6`), the optional leverage
guard including the `u128` `Mul` overflow check (`arithmeticOverflow` or `Abort 12`),
and finally the vault `coin::take` branch (`amount ≤ vault`, else `Abort 0x2000b`).
No hypotheses on the state or arguments are assumed.
-/

namespace Spec
open Kit

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Entry state of `perps::market::withdraw` (172 instructions), with the 18 locals the
bytecode uses: 0 `market`, 1 `feed`, 2 `amount`, 3 `clock`, 4 `ctx`, 5..17 uninitialised. -/
def withdrawInit (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64) : M :=
  { pc := 0,
    locals := [.marketRef, .feedRef, .u64 amount, .clockRef, .ctxRef,
      .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
      .uninit, .uninit, .uninit, .uninit, .uninit],
    stack := [], obj := [], feed := [p, ts, ma], now := now,
    mkt := s, acct := a, acctPresent := present }

/-- The full 172-instruction `withdraw` literal. -/
theorem withdrawProgram_eq :
    withdrawProgram =
      [.copyLoc 2, .ldU64 0, .gt, .brFalse 5, .branch 15,
       .moveLoc 0, .pop, .moveLoc 1, .pop, .moveLoc 4, .pop, .moveLoc 3, .pop,
       .ldU64 1, .abort 1,
       .moveLoc 1, .copyLoc 3, .callPriceChecked, .stLoc 14,
       .copyLoc 0, .copyLoc 14, .moveLoc 3, .callTsMs, .callAccrue,
       .copyLoc 4, .freezeRef, .callSender, .stLoc 17,
       .copyLoc 0, .immBorrowField 6, .copyLoc 17, .tableContains,
       .brFalse 34, .branch 40,
       .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 5, .abort 5,
       .copyLoc 0, .immBorrowField 6, .copyLoc 17, .tableBorrow, .readRef, .stLoc 15,
       .copyLoc 0, .immBorrowField 4, .readRef, .stLoc 11,
       .copyLoc 0, .immBorrowField 5, .readRef, .stLoc 16,
       .immBorrowLoc 15, .immBorrowField 1, .readRef, .brFalse 61,
       .copyLoc 11, .stLoc 5, .branch 63,
       .copyLoc 16, .stLoc 5,
       .moveLoc 5, .stLoc 8,
       .immBorrowLoc 15, .immBorrowField 0, .readRef,
       .moveLoc 8, .immBorrowLoc 15, .immBorrowField 3, .readRef,
       .callFundingOwed, .stLoc 13,
       .copyLoc 13, .immBorrowLoc 15, .immBorrowField 4, .readRef, .lt,
       .brFalse 81, .branch 87,
       .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 6, .abort 6,
       .immBorrowLoc 15, .immBorrowField 4, .readRef, .moveLoc 13, .sub, .stLoc 9,
       .copyLoc 2, .copyLoc 9, .le, .brFalse 98, .branch 104,
       .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 6, .abort 6,
       .moveLoc 9, .copyLoc 2, .sub, .stLoc 10,
       .immBorrowLoc 15, .immBorrowField 0, .readRef, .ldU64 0, .gt, .brFalse 135,
       .immBorrowLoc 15, .immBorrowField 0, .readRef, .moveLoc 14, .callNotional,
       .copyLoc 10, .castU128, .copyLoc 0, .immBorrowField 11, .readRef, .castU128,
       .mul, .le, .brFalse 129, .branch 135,
       .moveLoc 0, .pop, .moveLoc 4, .pop, .ldU64 12, .abort 12,
       .copyLoc 0, .mutBorrowField 6, .copyLoc 17, .tableBorrow, .stLoc 7,
       .moveLoc 10, .copyLoc 7, .mutBorrowField 4, .writeRef,
       .immBorrowLoc 15, .immBorrowField 1, .readRef, .brFalse 151,
       .moveLoc 11, .stLoc 6, .branch 153,
       .moveLoc 16, .stLoc 6,
       .moveLoc 6, .moveLoc 7, .mutBorrowField 3, .writeRef,
       .copyLoc 0, .mutBorrowField 7, .copyLoc 2, .moveLoc 4, .coinTake, .stLoc 12,
       .moveLoc 0, .freezeRef, .objectIdMarket,
       .moveLoc 17, .moveLoc 2, .packWithdrawn, .emitClosed,
       .moveLoc 12, .ret] := by
  decide

/-- `withdraw`'s leverage guard on the `size > 0` path, including the exact `u128` `Mul`
overflow check of the VM (`kept = 0` multiplies to `0`; otherwise `mul/div` must recover
`max_leverage`, else `arithmeticOverflow`). -/
def withdrawKeptCheck (s : MarketState) (a : AccountState) (p kept : UInt64) :
    Except Err Unit :=
  if decide ((0 : UInt64) < a.size) then
    if U128.ofU64 kept = 0 then
      if decide (notionalResult a.size p ≤ withdrawLeveraged s kept) then .ok ()
      else .error (.moveAbort 12)
    else if decide (U128.div (withdrawLeveraged s kept) (U128.ofU64 kept) =
        U128.ofU64 s.maxLeverage) then
      if decide (notionalResult a.size p ≤ withdrawLeveraged s kept) then .ok ()
      else .error (.moveAbort 12)
    else .error .arithmeticOverflow
  else .ok ()

/-- The final `coin::take` on `Market.vault` and the two account writes, including the
`amount ≤ vault` branch of `coin::take` (abort code `0x2000b` otherwise). -/
def withdrawPayEffect (s : MarketState) (a : AccountState) (kept amount : UInt64) :
    Except Err (MarketState × AccountState) :=
  if decide (amount ≤ s.vault) then
    .ok ({ s with vault := s.vault - amount }, { a with collateral := kept, fundingEntry := if a.isLong then s.fundingLong else s.fundingShort })
  else .error (.moveAbort 0x2000b)

/-- End-to-end model of the 172 instructions of `perps::market::withdraw`. -/
def withdrawModel (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64) : Except Err (MarketState × AccountState) :=
  if amount = 0 then .error (.moveAbort 1)
  else if p = 0 then .error (.moveAbort 3)
  else if ¬ (ts ≤ now ∧ now - ts ≤ ma) then .error (.moveAbort 2)
  else
    match accrueModel s p now with
    | .error e => .error e
    | .ok s1 =>
      if !present then .error (.moveAbort 5)
      else if ¬ fundingOwedSafe a.size (withdrawAccNow s1 a) a.fundingEntry then
        .error .arithmeticOverflow
      else if ¬ (withdrawOwed s1 a < a.collateral) then .error (.moveAbort 6)
      else if ¬ (amount ≤ withdrawFree s1 a) then .error (.moveAbort 6)
      else
        let kept := withdrawKept (withdrawFree s1 a) amount
        match withdrawKeptCheck s1 a p kept with
        | .error e => .error e
        | .ok () => withdrawPayEffect s1 a kept amount

/-- Locals at `pc = 15` after the amount guard: the initial layout. -/
def wl15 (amount : UInt64) : List Operand :=
  [.marketRef, .feedRef, .u64 amount, .clockRef, .ctxRef,
   .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
   .uninit, .uninit, .uninit, .uninit, .uninit]

/-- Locals at `pc = 40` after the price/accrue/presence gate. -/
def wl40 (amount p : UInt64) : List Operand :=
  [.marketRef, .uninit, .u64 amount, .uninit, .ctxRef,
   .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
   .u64 p, .uninit, .uninit, .addr]

/-- Locals at `pc = 104` after the ledger and `amount ≤ free` check. -/
def wl104 (amount free p : UInt64) (long short : U128) : List Operand :=
  [.marketRef, .uninit, .u64 amount, .uninit, .ctxRef,
   .uninit, .uninit, .uninit, .uninit, .u64 free, .uninit,
   .u128 long, .uninit, .uninit, .u64 p, .acctVal, .u128 short, .addr]

/-- Locals at `pc = 135` after `kept` and the optional leverage guard (`l14` is `.u64 p`
on the `size = 0` path and `.uninit` on the `size > 0` path). -/
def wl135 (amount kept : UInt64) (long short : U128) (l14 : Operand) : List Operand :=
  [.marketRef, .uninit, .u64 amount, .uninit, .ctxRef,
   .uninit, .uninit, .uninit, .uninit, .uninit, .u64 kept,
   .u128 long, .uninit, .uninit, l14, .acctVal, .u128 short, .addr]

/-- `withdraw` instructions 0–14: the `amount > 0` guard. -/
theorem withdraw_guard_ok (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64) (hamt : amount ≠ 0) :
    runN withdrawProgram 5 (withdrawInit s a present p ts ma now amount) =
      some { withdrawInit s a present p ts ma now amount with
        pc := 15, locals := wl15 amount } := by
  have hgt : decide ((0 : UInt64) < amount) = true := decide_eq_true (u64_pos_of_ne_zero hamt)
  rw [withdrawProgram_eq]
  simp only [runN, step, withdrawInit, wl15,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hgt, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

/-- `withdraw` instructions 0–14 aborting with code 1 for `amount = 0`. -/
theorem withdraw_guard_zero (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64) :
    reachesErr withdrawProgram 13
      (withdrawInit s a present p ts ma now 0) (.moveAbort 1) := by
  have hgt : decide ((0 : UInt64) < 0) = false := by decide
  rw [withdrawProgram_eq]
  simp only [reachesErr, runN, step, withdrawInit,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hgt, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

/-- `withdraw` instructions 15–16 + the `callPriceChecked` arm aborting 3 on a zero price. -/
theorem withdraw_gate_abort3 (m : M) (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64)
    (hpc : m.pc = 15) (hst : m.stack = []) (hloc : m.locals = wl15 amount)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = present)
    (hp0 : p = 0) :
    reachesErr withdrawProgram 2 m (.moveAbort 3) := by
  rw [withdrawProgram_eq]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, wl15,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hacct,
    hpres, hp0, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

/-- The `callPriceChecked` arm aborting 2 on a stale feed. -/
theorem withdraw_gate_abort2 (m : M) (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64)
    (hpc : m.pc = 15) (hst : m.stack = []) (hloc : m.locals = wl15 amount)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = present)
    (hp : p ≠ 0) (hstale : ¬ (ts ≤ now ∧ now - ts ≤ ma)) :
    reachesErr withdrawProgram 2 m (.moveAbort 2) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hstale
  rw [withdrawProgram_eq]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, wl15,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hacct,
    hpres, hpF, hfrF, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

/-- The `callAccrue` arm returning an `accrueModel` error. -/
theorem withdraw_gate_accrue_err (m : M) (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64) (e : Err)
    (hpc : m.pc = 15) (hst : m.stack = []) (hloc : m.locals = wl15 amount)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = present)
    (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .error e) :
    reachesErr withdrawProgram 8 m e := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  rw [withdrawProgram_eq]
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, step, wl15,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hacct,
    hpres, hpF, hfrT, hacc, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

/-- The table-presence test aborting 5 when the caller has no account. -/
theorem withdraw_gate_absent (m : M) (s s1 : MarketState) (a : AccountState)
    (p ts ma now amount : UInt64)
    (hpc : m.pc = 15) (hst : m.stack = []) (hloc : m.locals = wl15 amount)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hmkt : m.mkt = s) (hacct : m.acct = a)
    (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) (habs : m.acctPresent = false) :
    reachesErr withdrawProgram 23 m (.moveAbort 5) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  rw [withdrawProgram_eq]
  simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl15,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, MarketState.read, hpc, hst, hloc, hfeed,
    hnow, hmkt, hacct, hacc, habs, hpF, hfrT, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

/-- The gate succeeds for a fresh price, successful accrual, and present account. -/
theorem withdraw_gate_ok (m : M) (s s1 : MarketState) (a : AccountState)
    (p ts ma now amount : UInt64)
    (hpc : m.pc = 15) (hst : m.stack = []) (hloc : m.locals = wl15 amount)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) :
    runN withdrawProgram 19 m =
      some { m with pc := 40, locals := wl40 amount p, stack := [], mkt := s1, acct := a, acctPresent := true } := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  rw [withdrawProgram_eq]
  simp (config := { maxSteps := 6000000 }) only [runN, step, wl15, wl40, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hacct,
    hpres, hacc, hpF, hfrT, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

/-- Ledger check `owed < collateral` aborting 6. -/
theorem withdraw_ledger_abort_owed (m : M) (s : MarketState) (a : AccountState)
    (amount p : UInt64)
    (hpc : m.pc = 40) (hst : m.stack = []) (hloc : m.locals = wl40 amount p)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsafe : fundingOwedSafe a.size (withdrawAccNow s a) a.fundingEntry)
    (hnot : ¬ withdrawOwed s a < a.collateral) :
    ∃ k : Nat, k ≤ 43 ∧ reachesErr withdrawProgram k m (.moveAbort 6) := by
  unfold withdrawOwed withdrawAccNow at hnot
  cases ha : a.isLong with
  | true =>
    have hn : ¬ fundingOwedResult a.size s.fundingLong a.fundingEntry < a.collateral := by
      simpa [ha] using hnot
    have hFsafe : fundingOwedSafe a.size s.fundingLong a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hFsafe
    have hF : decide (fundingOwedResult a.size s.fundingLong a.fundingEntry < a.collateral) = false :=
      decide_eq_false_iff_not.mpr hn
    refine ⟨43, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl40,
      MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hF, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  | false =>
    have hn : ¬ fundingOwedResult a.size s.fundingShort a.fundingEntry < a.collateral := by
      simpa [ha] using hnot
    have hFsafe : fundingOwedSafe a.size s.fundingShort a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hFsafe
    have hF : decide (fundingOwedResult a.size s.fundingShort a.fundingEntry < a.collateral) = false :=
      decide_eq_false_iff_not.mpr hn
    refine ⟨42, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl40,
      MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hF, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

/-- Ledger check `amount ≤ free` aborting 6 on the `amount > free` path. -/
theorem withdraw_ledger_abort_amount (m : M) (s : MarketState) (a : AccountState)
    (amount p : UInt64)
    (hpc : m.pc = 40) (hst : m.stack = []) (hloc : m.locals = wl40 amount p)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsafe : fundingOwedSafe a.size (withdrawAccNow s a) a.fundingEntry)
    (hgt : withdrawOwed s a < a.collateral)
    (hleF : ¬ amount ≤ withdrawFree s a) :
    ∃ k : Nat, k ≤ 54 ∧ reachesErr withdrawProgram k m (.moveAbort 6) := by
  unfold withdrawOwed withdrawAccNow at hgt
  cases ha : a.isLong with
  | true =>
    have hg : fundingOwedResult a.size s.fundingLong a.fundingEntry < a.collateral := by
      simpa [ha] using hgt
    have hFsafe : fundingOwedSafe a.size s.fundingLong a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hFsafe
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
    have hleF' : ¬ amount ≤ a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry := by
      simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hleF
    have hdlF : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry) = false :=
      decide_eq_false_iff_not.mpr hleF'
    refine ⟨54, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl40,
      MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hg, hgd, hdlF, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      ite_eq_right hltn, ite_eq_right hcn, Nat.reduceAdd]
  | false =>
    have hg : fundingOwedResult a.size s.fundingShort a.fundingEntry < a.collateral := by
      simpa [ha] using hgt
    have hFsafe : fundingOwedSafe a.size s.fundingShort a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hFsafe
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
    have hleF' : ¬ amount ≤ a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry := by
      simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hleF
    have hdlF : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry) = false :=
      decide_eq_false_iff_not.mpr hleF'
    refine ⟨53, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl40,
      MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hg, hgd, hdlF, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      ite_eq_right hltn, ite_eq_right hcn, Nat.reduceAdd]

/-- Successful ledger path: `owed < collateral`, `amount ≤ free`, ending at `pc = 104`. -/
theorem withdraw_ledger_ok (m : M) (s : MarketState) (a : AccountState)
    (amount p : UInt64)
    (hpc : m.pc = 40) (hst : m.stack = []) (hloc : m.locals = wl40 amount p)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsafe : fundingOwedSafe a.size (withdrawAccNow s a) a.fundingEntry)
    (hgt : withdrawOwed s a < a.collateral)
    (hle : amount ≤ withdrawFree s a) :
    ∃ k : Nat, k ≤ 50 ∧ ∃ m' : M, runN withdrawProgram k m = some m' ∧
      m'.pc = 104 ∧ m'.stack = [] ∧ m'.mkt = s ∧ m'.acct = a ∧ m'.acctPresent = true ∧
      m'.locals = wl104 amount (withdrawFree s a) p s.fundingLong s.fundingShort := by
  unfold withdrawOwed withdrawAccNow at hgt
  cases ha : a.isLong with
  | true =>
    have hg : fundingOwedResult a.size s.fundingLong a.fundingEntry < a.collateral := by
      simpa [ha] using hgt
    have hFsafe : fundingOwedSafe a.size s.fundingLong a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hFsafe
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
    have hle' : amount ≤ a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry := by
      simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hle
    have hdl : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingLong a.fundingEntry) = true :=
      decide_eq_true hle'
    refine ⟨50, by omega, ?_⟩
    let target : M := { m with pc := 104, locals := wl104 amount (withdrawFree s a) p s.fundingLong s.fundingShort, stack := [], mkt := s, acct := a, acctPresent := true }
    refine ⟨target, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [runN, step, wl40, wl104, target,
      MarketState.read, AccountState.read, withdrawFree, withdrawOwed, withdrawAccNow,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hg, hgd, hdl, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      ite_eq_right hltn, ite_eq_right hcn, Nat.reduceAdd]
  | false =>
    have hg : fundingOwedResult a.size s.fundingShort a.fundingEntry < a.collateral := by
      simpa [ha] using hgt
    have hFsafe : fundingOwedSafe a.size s.fundingShort a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hsafe
    have hstep := fundingOwedStep_eq_ok_of_safe hFsafe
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
    have hle' : amount ≤ a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry := by
      simpa [withdrawFree, withdrawOwed, withdrawAccNow, ha] using hle
    have hdl : decide (amount ≤ a.collateral - fundingOwedResult a.size s.fundingShort a.fundingEntry) = true :=
      decide_eq_true hle'
    refine ⟨49, by omega, ?_⟩
    let target : M := { m with pc := 104, locals := wl104 amount (withdrawFree s a) p s.fundingLong s.fundingShort, stack := [], mkt := s, acct := a, acctPresent := true }
    refine ⟨target, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [runN, step, wl40, wl104, target,
      MarketState.read, AccountState.read, withdrawFree, withdrawOwed, withdrawAccNow,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hg, hgd, hdl, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      ite_eq_right hltn, ite_eq_right hcn, Nat.reduceAdd]

/-- The overlarge `fundingOwed` product aborts the ledger at `callFundingOwed`:
`withdrawProgram` reaches `.arithmeticOverflow` within 31 instructions of `pc = 40`. -/
theorem withdraw_ledger_overflow (m : M) (s : MarketState) (a : AccountState)
    (amount p : UInt64)
    (hpc : m.pc = 40) (hst : m.stack = []) (hloc : m.locals = wl40 amount p)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hnot : ¬ fundingOwedSafe a.size (withdrawAccNow s a) a.fundingEntry) :
    ∃ k : Nat, k ≤ 31 ∧ reachesErr withdrawProgram k m .arithmeticOverflow := by
  cases ha : a.isLong with
  | true =>
    have hnotL : ¬ fundingOwedSafe a.size s.fundingLong a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnotL
    refine ⟨30, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl40,
      MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  | false =>
    have hnotS : ¬ fundingOwedSafe a.size s.fundingShort a.fundingEntry := by
      simpa [withdrawAccNow, ha] using hnot
    have hstep := fundingOwedStep_eq_err_of_not_safe hnotS
    refine ⟨29, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 6000000 }) only [reachesErr, runN, step, wl40,
      MarketState.read, AccountState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hstep, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


/-- `withdraw` instructions 104–134: `kept = free - amount`, the `size > 0` test and the
leverage guard (including the `u128` `Mul` overflow branch). -/
theorem withdraw_kept_run (m : M) (s : MarketState) (a : AccountState)
    (amount free p : UInt64) (long short : U128)
    (hpc : m.pc = 104) (hst : m.stack = [])
    (hloc : m.locals = wl104 amount free p long short)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : amount ≤ free) :
    match withdrawKeptCheck s a p (withdrawKept free amount) with
    | .ok () =>
        ∃ k : Nat, k ≤ 25 ∧ ∃ m' : M, runN withdrawProgram k m = some m' ∧
          m'.pc = 135 ∧ m'.stack = [] ∧ m'.mkt = s ∧ m'.acct = a ∧ m'.acctPresent = true ∧
          m'.locals = wl135 amount (withdrawKept free amount) long short
            (if decide ((0 : UInt64) < a.size) then .uninit else .u64 p)
    | .error e =>
        ∃ k : Nat, k ≤ 29 ∧ reachesErr withdrawProgram k m e := by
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
    have hmodel : withdrawKeptCheck s a p (withdrawKept free amount) = .ok () := by
      unfold withdrawKeptCheck; simp [hs]
    rw [hmodel]
    refine ⟨10, by omega, ?_⟩
    let target : M := { m with pc := 135, locals := wl135 amount (withdrawKept free amount) long short (.u64 p), stack := [], mkt := s, acct := a, acctPresent := true }
    refine ⟨target, ?_, rfl, rfl, rfl, rfl, rfl, by simp [target, hs]⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [runN, step, wl104, wl135, target,
      MarketState.read, AccountState.read, hwk, hlev,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hs, hpc, hst, hloc, hmkt, hacct, hpres, ite_eq_right hsubn, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true,
      Nat.reduceAdd]
  | true =>
    by_cases hk : U128.ofU64 (withdrawKept free amount) = 0
    · have hmul0 : U128.mul (U128.ofU64 (withdrawKept free amount)) (U128.ofU64 s.maxLeverage) = 0 := by
        rw [hk]; unfold U128.mul; simp [U128.ofNat]
      have hlev0 : withdrawLeveraged s (withdrawKept free amount) = 0 := by
        unfold withdrawLeveraged; exact hmul0
      cases hl : decide (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) with
      | true =>
        have hleP : notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount) :=
          of_decide_eq_true hl
        have h1 : (notionalResult a.size p).val ≤ (withdrawLeveraged s (withdrawKept free amount)).val :=
          Fin.le_def.mp hleP
        have h2 : (notionalResult a.size p).val ≤ 0 := by rw [hlev0] at h1; simpa using h1
        have hz : notionalResult a.size p = 0 := Fin.ext (Nat.le_zero.mp h2)
        have h0B : decide (notionalResult a.size p ≤ (0 : U128)) = true :=
          decide_eq_true (by rw [hz]; simp)
        have hmodel : withdrawKeptCheck s a p (withdrawKept free amount) = .ok () := by
          unfold withdrawKeptCheck; simp [hs, hk, hl]
        rw [hmodel]
        refine ⟨25, by omega, ?_⟩
        let target : M := { m with pc := 135, locals := wl135 amount (withdrawKept free amount) long short .uninit, stack := [], mkt := s, acct := a, acctPresent := true }
        refine ⟨target, ?_, rfl, rfl, rfl, rfl, rfl, by simp [target, hs]⟩
        rw [withdrawProgram_eq]
        simp (config := { maxSteps := 8000000 }) only [runN, step, wl104, wl135, target,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hmul0, hl, hlev0, h0B, hpc, hst, hloc, hmkt, hacct, hpres,
          ite_eq_right hsubn, decide_true, decide_false, ite_true, ite_false, eq_self_iff_true,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, Nat.reduceAdd]
      | false =>
        have hnP : ¬ (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) :=
          of_decide_eq_false hl
        have h1 : ¬ (notionalResult a.size p).val ≤ (withdrawLeveraged s (withdrawKept free amount)).val :=
          fun h => hnP (Fin.le_def.mpr h)
        have h2 : ¬ (notionalResult a.size p).val ≤ 0 := by rw [hlev0] at h1; exact h1
        have h0B : decide (notionalResult a.size p ≤ (0 : U128)) = false :=
          decide_eq_false_iff_not.mpr (fun h => h2 (Fin.le_def.mp h))
        have hmodel : withdrawKeptCheck s a p (withdrawKept free amount) = .error (.moveAbort 12) := by
          unfold withdrawKeptCheck; simp [hs, hk, hl]
        rw [hmodel]
        refine ⟨29, by omega, ?_⟩
        rw [withdrawProgram_eq]
        simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, wl104,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hmul0, hl, hlev0, h0B, hpc, hst, hloc, hmkt, hacct, hpres,
          ite_eq_right hsubn, decide_true, decide_false, ite_true, ite_false, eq_self_iff_true,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, Nat.reduceAdd]
    · have hk0 : withdrawKept free amount ≠ 0 := fun hz =>
        hk ((U128.ofU64_eq_zero_iff (withdrawKept free amount)).mpr hz)
      have hdiv : U128.div (withdrawLeveraged s (withdrawKept free amount))
          (U128.ofU64 (withdrawKept free amount)) = U128.ofU64 s.maxLeverage := by
        unfold withdrawLeveraged
        exact U128.div_mul_ofU64_of_ne (a := withdrawKept free amount) (b := s.maxLeverage) hk0
      have hdivB : decide (U128.div (withdrawLeveraged s (withdrawKept free amount))
          (U128.ofU64 (withdrawKept free amount)) = U128.ofU64 s.maxLeverage) = true :=
        decide_eq_true hdiv
      cases hl : decide (notionalResult a.size p ≤ withdrawLeveraged s (withdrawKept free amount)) with
      | true =>
        have hmodel : withdrawKeptCheck s a p (withdrawKept free amount) = .ok () := by
          unfold withdrawKeptCheck; simp [hs, hk, hdivB, hl]
        rw [hmodel]
        refine ⟨25, by omega, ?_⟩
        let target : M := { m with pc := 135, locals := wl135 amount (withdrawKept free amount) long short .uninit, stack := [], mkt := s, acct := a, acctPresent := true }
        refine ⟨target, ?_, rfl, rfl, rfl, rfl, rfl, by simp [target, hs]⟩
        rw [withdrawProgram_eq]
        simp (config := { maxSteps := 8000000 }) only [runN, step, wl104, wl135, target,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hdivB, hl, ite_eq_right hk, ite_eq_left hdiv, hpc, hst, hloc, hmkt, hacct, hpres,
          ite_eq_right hsubn, decide_true, decide_false, ite_true, ite_false, eq_self_iff_true,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, Nat.reduceAdd]
      | false =>
        have hmodel : withdrawKeptCheck s a p (withdrawKept free amount) = .error (.moveAbort 12) := by
          unfold withdrawKeptCheck; simp [hs, hk, hdivB, hl]
        rw [hmodel]
        refine ⟨29, by omega, ?_⟩
        rw [withdrawProgram_eq]
        simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, wl104,
          MarketState.read, AccountState.read, hwk, hlev,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hs, hk, hdivB, hl, ite_eq_right hk, ite_eq_left hdiv, hpc, hst, hloc, hmkt, hacct, hpres,
          ite_eq_right hsubn, decide_true, decide_false, ite_true, ite_false, eq_self_iff_true,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, Nat.reduceAdd]


/-- Final locals at `pc = 171` after `withdrawPay` (mostly consumed; `l14` and one of the
funding accumulators remain). -/
def wl171 (l14 : Operand) (long short : U128) : Bool → List Operand
  | true =>
    [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
     .uninit, .uninit, .uninit, .uninit, l14, .acctVal, .u128 short, .uninit]
  | false =>
    [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
     .uninit, .u128 long, .uninit, .uninit, l14, .acctVal, .uninit, .uninit]

/-- `withdraw` instructions 135–171 on the `amount ≤ vault` path: account update, `coin::take`,
event and return of `.coin amount`. -/
theorem withdraw_pay_ok (m : M) (s : MarketState) (a : AccountState)
    (amount kept : UInt64) (long short : U128) (l14 : Operand)
    (hpc : m.pc = 135) (hst : m.stack = [])
    (hloc : m.locals = wl135 amount kept long short l14)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hv : amount ≤ s.vault) :
    ∃ k : Nat, k ≤ 34 ∧ ∃ m' : M, runN withdrawProgram k m = some m' ∧
      m'.pc = 171 ∧ m'.stack = [.coin amount] ∧
      m'.mkt = { s with vault := s.vault - amount } ∧
      m'.acct = { a with collateral := kept, fundingEntry := if a.isLong then long else short } ∧
      m'.acctPresent = true := by
  have hvT : decide (amount ≤ s.vault) = true := decide_eq_true hv
  cases ha : a.isLong with
  | true =>
    refine ⟨34, by omega, ?_⟩
    let target : M := { m with pc := 171, locals := wl171 l14 long short true, stack := [.coin amount], mkt := { s with vault := s.vault - amount }, acct := { a with collateral := kept, fundingEntry := long }, acctPresent := true }
    refine ⟨target, ?_, rfl, rfl, rfl, by simp [target, ha], rfl⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [runN, step, wl135, wl171, target,
      MarketState.read, MarketState.write, MarketState.balOf, MarketState.setBal,
      AccountState.read, AccountState.write,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hvT, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true,
      Nat.reduceAdd]
  | false =>
    refine ⟨33, by omega, ?_⟩
    let target : M := { m with pc := 171, locals := wl171 l14 long short false, stack := [.coin amount], mkt := { s with vault := s.vault - amount }, acct := { a with collateral := kept, fundingEntry := short }, acctPresent := true }
    refine ⟨target, ?_, rfl, rfl, rfl, by simp [target, ha], rfl⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [runN, step, wl135, wl171, target,
      MarketState.read, MarketState.write, MarketState.balOf, MarketState.setBal,
      AccountState.read, AccountState.write,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hvT, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true,
      Nat.reduceAdd]

/-- `withdraw` instructions 135–171 on the `amount > vault` path: `coin::take` aborts with
`0x2000b`. -/
theorem withdraw_pay_fail (m : M) (s : MarketState) (a : AccountState)
    (amount kept : UInt64) (long short : U128) (l14 : Operand)
    (hpc : m.pc = 135) (hst : m.stack = [])
    (hloc : m.locals = wl135 amount kept long short l14)
    (hmkt : m.mkt = s) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hvF : ¬ amount ≤ s.vault) :
    ∃ k : Nat, k ≤ 24 ∧ reachesErr withdrawProgram k m (.moveAbort 0x2000b) := by
  have hvB : decide (amount ≤ s.vault) = false := decide_eq_false_iff_not.mpr hvF
  cases ha : a.isLong with
  | true =>
    refine ⟨24, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, wl135,
      MarketState.read, MarketState.write, MarketState.balOf, MarketState.setBal,
      AccountState.read, AccountState.write,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hvB, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true,
      Nat.reduceAdd]
  | false =>
    refine ⟨23, by omega, ?_⟩
    rw [withdrawProgram_eq]
    simp (config := { maxSteps := 8000000 }) only [reachesErr, runN, step, wl135,
      MarketState.read, MarketState.write, MarketState.balOf, MarketState.setBal,
      AccountState.read, AccountState.write,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ha, hvB, hpc, hst, hloc, hmkt, hacct, hpres, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true,
      Nat.reduceAdd]


theorem withdraw_prog_ret171 : withdrawProgram[171]? = some .ret := by
  rw [withdrawProgram_eq]; decide

theorem withdraw_exec_ok_200 (k : Nat) (m m' : M)
    (h : runN withdrawProgram k m = some m') (hk : k + 1 ≤ 200)
    (hpc : m'.pc = 171) :
    exec withdrawProgram 200 m = .ok m' := by
  have hins : withdrawProgram[m'.pc]? = some .ret := by rw [hpc]; exact withdraw_prog_ret171
  have hdone : step withdrawProgram m' = .done m' := by simp only [step, hins]
  exact runN_exec_ok k m m' m' h hdone 200 hk

/-- End-to-end refinement of `perps::market::withdraw`: from every initial state and every
argument (including a zero amount, bad price, stale feed, accrual abort, missing account,
ledger/leverage aborts, and insufficient vault), `withdrawProgram` with fuel 200 matches
`withdrawModel` exactly and returns `.coin amount` at `pc = 171`. -/
theorem withdraw_exec (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64) :
    match withdrawModel s a present p ts ma now amount with
    | .ok (s', a') =>
        ∃ m, exec withdrawProgram 200 (withdrawInit s a present p ts ma now amount) = .ok m ∧
          m.pc = 171 ∧ m.stack = [.coin amount] ∧ m.mkt = s' ∧ m.acct = a' ∧
          m.acctPresent = true
    | .error e =>
        exec withdrawProgram 200 (withdrawInit s a present p ts ma now amount) = .err e := by
  let m0 : M := withdrawInit s a present p ts ma now amount
  by_cases hamt : amount = 0
  · subst hamt
    have hmod : withdrawModel s a present p ts ma now 0 = .error (.moveAbort 1) := by
      simp [withdrawModel]
    rw [hmod]
    exact reachesErr_exec (withdraw_guard_zero s a present p ts ma now) 200 (by omega)
  · have hguard : runN withdrawProgram 5 m0 =
        some { m0 with pc := 15, locals := wl15 amount } := by
      simpa [m0] using withdraw_guard_ok s a present p ts ma now amount hamt
    let m5 : M := { m0 with pc := 15, locals := wl15 amount }
    have hpc5 : m5.pc = 15 := rfl
    have hst5 : m5.stack = [] := rfl
    have hloc5 : m5.locals = wl15 amount := rfl
    have hfeed5 : m5.feed = [p, ts, ma] := rfl
    have hnow5 : m5.now = now := rfl
    have hmkt5 : m5.mkt = s := rfl
    have hacct5 : m5.acct = a := rfl
    have hpres5 : m5.acctPresent = present := rfl
    have hguard5 : runN withdrawProgram 5 m0 = some m5 := hguard
    by_cases hp0 : p = 0
    · have hmod : withdrawModel s a present p ts ma now amount = .error (.moveAbort 3) := by
        simp [withdrawModel, hamt, hp0]
      rw [hmod]
      have hg := withdraw_gate_abort3 m5 s a present p ts ma now amount
        hpc5 hst5 hloc5 hfeed5 hnow5 hmkt5 hacct5 hpres5 hp0
      have htot := reachesErr_runN_add hguard5 hg
      exact reachesErr_exec htot 200 (by omega)
    · by_cases hfr : ts ≤ now ∧ now - ts ≤ ma
      · cases hacc : accrueModel s p now with
        | error e =>
          have hmod : withdrawModel s a present p ts ma now amount = .error e := by
            simp [withdrawModel, hamt, hp0, hfr, hacc]
          rw [hmod]
          have hg := withdraw_gate_accrue_err m5 s a present p ts ma now amount e
            hpc5 hst5 hloc5 hfeed5 hnow5 hmkt5 hacct5 hpres5 hp0 hfr hacc
          have htot := reachesErr_runN_add hguard5 hg
          exact reachesErr_exec htot 200 (by omega)
        | ok s1 =>
          cases present with
          | false =>
            have hmod : withdrawModel s a false p ts ma now amount = .error (.moveAbort 5) := by
              simp [withdrawModel, hamt, hp0, hfr, hacc]
            rw [hmod]
            have hg := withdraw_gate_absent m5 s s1 a p ts ma now amount
              hpc5 hst5 hloc5 hfeed5 hnow5 hmkt5 hacct5 hp0 hfr hacc (by rfl)
            have htot := reachesErr_runN_add hguard5 hg
            exact reachesErr_exec htot 200 (by omega)
          | true =>
            let m40 : M := { m5 with pc := 40, locals := wl40 amount p, stack := [], mkt := s1, acct := a, acctPresent := true }
            have hgate : runN withdrawProgram 19 m5 = some m40 := by
              have hg := withdraw_gate_ok m5 s s1 a p ts ma now amount
                hpc5 hst5 hloc5 hfeed5 hnow5 hmkt5 hacct5 (by rfl) hp0 hfr hacc
              simpa [m40] using hg
            have h24 : runN withdrawProgram 24 m0 = some m40 := by
              have h := runN_add 5 19 m0 m5 m40 hguard5 hgate
              simpa [Nat.reduceAdd] using h
            have hpc40 : m40.pc = 40 := rfl
            have hst40 : m40.stack = [] := rfl
            have hloc40 : m40.locals = wl40 amount p := rfl
            have hmkt40 : m40.mkt = s1 := rfl
            have hacct40 : m40.acct = a := rfl
            have hpres40 : m40.acctPresent = true := rfl
            by_cases hsafe : fundingOwedSafe a.size (withdrawAccNow s1 a) a.fundingEntry
            · by_cases hgt : withdrawOwed s1 a < a.collateral
              · by_cases hle : amount ≤ withdrawFree s1 a
                · -- ledger success
                  have hled := withdraw_ledger_ok m40 s1 a amount p
                    hpc40 hst40 hloc40 hmkt40 hacct40 hpres40 hsafe hgt hle
                  rcases hled with ⟨kL, hkL, m104, hrunL, hpc104, hst104, hmkt104,
                    hacct104, hpres104, hloc104⟩
                  have h40to104 : runN withdrawProgram (24 + kL) m0 = some m104 :=
                    runN_add 24 kL m0 m40 m104 h24 hrunL
                  have hle104 := hle
                  cases hk : withdrawKeptCheck s1 a p (withdrawKept (withdrawFree s1 a) amount) with
                  | error e =>
                    have hmod : withdrawModel s a true p ts ma now amount = .error e := by
                      simp [withdrawModel, withdrawPayEffect, hamt, hp0, hfr, hacc, hsafe,
                        hgt, hle104, hk]
                    rw [hmod]
                    have hkr := withdraw_kept_run m104 s1 a amount (withdrawFree s1 a) p
                      s1.fundingLong s1.fundingShort hpc104 hst104 hloc104 hmkt104 hacct104
                      hpres104 hle104
                    rw [hk] at hkr
                    rcases hkr with ⟨kK, hkK, herrK⟩
                    have herrTot := reachesErr_runN_add h40to104 herrK
                    exact reachesErr_exec herrTot 200 (by omega)
                  | ok u =>
                    cases u
                    rcases (by
                      have hkr := withdraw_kept_run m104 s1 a amount (withdrawFree s1 a) p
                        s1.fundingLong s1.fundingShort hpc104 hst104 hloc104 hmkt104 hacct104
                        hpres104 hle104
                      rw [hk] at hkr
                      exact hkr) with ⟨kK, hkK, m135, hrunK, hpc135, hst135, hmkt135,
                        hacct135, hpres135, hloc135⟩
                    have h104to135 : runN withdrawProgram (24 + kL + kK) m0 = some m135 := by
                      have h1 : runN withdrawProgram (24 + kL + kK) m0 =
                          runN withdrawProgram (24 + kL + kK) m0 := rfl
                      rw [show 24 + kL + kK = (24 + kL) + kK by omega]
                      exact runN_add (24 + kL) kK m0 m104 m135 h40to104 hrunK
                    have hto135 : runN withdrawProgram (24 + kL + kK) m0 = some m135 := h104to135
                    have hloc135' : m135.locals = wl135 amount (withdrawKept (withdrawFree s1 a) amount)
                        s1.fundingLong s1.fundingShort
                        (if decide ((0 : UInt64) < a.size) then .uninit else .u64 p) := hloc135
                    by_cases hv : amount ≤ s1.vault
                    · have hpay := withdraw_pay_ok m135 s1 a amount
                        (withdrawKept (withdrawFree s1 a) amount) s1.fundingLong s1.fundingShort
                        (if decide ((0 : UInt64) < a.size) then .uninit else .u64 p)
                        hpc135 hst135 hloc135' hmkt135 hacct135 hpres135 hv
                      rcases hpay with ⟨kP, hkP, mF, hrunP, hpcF, hstF, hmktF, hacctF, hpresF⟩
                      have hmod : withdrawModel s a true p ts ma now amount =
                          .ok ({ s1 with vault := s1.vault - amount }, { a with collateral := withdrawKept (withdrawFree s1 a) amount, fundingEntry := if a.isLong then s1.fundingLong else s1.fundingShort }) := by
                        simp [withdrawModel, withdrawPayEffect, hamt, hp0, hfr,
                          hacc, hsafe, hgt, hle104, hk, hv]
                      rw [hmod]
                      have hfinal : runN withdrawProgram (24 + kL + kK + kP) m0 = some mF := by
                        rw [show 24 + kL + kK + kP = (24 + kL + kK) + kP by omega]
                        exact runN_add (24 + kL + kK) kP m0 m135 mF hto135 hrunP
                      refine ⟨mF, ?_, hpcF, hstF, hmktF, hacctF, hpresF⟩
                      exact withdraw_exec_ok_200 (24 + kL + kK + kP) m0 mF hfinal (by omega) hpcF
                    · have hmod : withdrawModel s a true p ts ma now amount =
                          .error (.moveAbort 0x2000b) := by
                        simp [withdrawModel, withdrawPayEffect, hamt, hp0, hfr, hacc, hsafe,
                          hgt, hle104, hk, hv]
                      rw [hmod]
                      have hpf := withdraw_pay_fail m135 s1 a amount
                        (withdrawKept (withdrawFree s1 a) amount) s1.fundingLong s1.fundingShort
                        (if decide ((0 : UInt64) < a.size) then .uninit else .u64 p)
                        hpc135 hst135 hloc135' hmkt135 hacct135 hpres135 hv
                      rcases hpf with ⟨kP, hkP, herrP⟩
                      have herrTot := reachesErr_runN_add hto135 herrP
                      exact reachesErr_exec herrTot 200 (by omega)
                · -- amount > free
                  have hmod : withdrawModel s a true p ts ma now amount = .error (.moveAbort 6) := by
                    simp [withdrawModel, hamt, hp0, hfr, hacc, hsafe, hgt, hle]
                  rw [hmod]
                  have hlab := withdraw_ledger_abort_amount m40 s1 a amount p
                    hpc40 hst40 hloc40 hmkt40 hacct40 hpres40 hsafe hgt hle
                  rcases hlab with ⟨kL, hkL, herrL⟩
                  have herrTot := reachesErr_runN_add h24 herrL
                  exact reachesErr_exec herrTot 200 (by omega)
              · -- owed >= collateral
                have hmod : withdrawModel s a true p ts ma now amount = .error (.moveAbort 6) := by
                  simp [withdrawModel, hamt, hp0, hfr, hacc, hsafe, hgt]
                rw [hmod]
                have hlab := withdraw_ledger_abort_owed m40 s1 a amount p
                  hpc40 hst40 hloc40 hmkt40 hacct40 hpres40 hsafe hgt
                rcases hlab with ⟨kL, hkL, herrL⟩
                have herrTot := reachesErr_runN_add h24 herrL
                exact reachesErr_exec herrTot 200 (by omega)
            · have hmod : withdrawModel s a true p ts ma now amount = .error .arithmeticOverflow := by
                simp [withdrawModel, hamt, hp0, hfr, hacc, hsafe]
              rw [hmod]
              have hov := withdraw_ledger_overflow m40 s1 a amount p
                hpc40 hst40 hloc40 hmkt40 hacct40 hpres40 hsafe
              rcases hov with ⟨kO, hkO, herrO⟩
              have herrTot := reachesErr_runN_add h24 herrO
              exact reachesErr_exec herrTot 200 (by omega)
      · -- stale price
        have hmod : withdrawModel s a present p ts ma now amount = .error (.moveAbort 2) := by
          simp [withdrawModel, hamt, hp0, hfr]
        rw [hmod]
        have hg := withdraw_gate_abort2 m5 s a present p ts ma now amount
          hpc5 hst5 hloc5 hfeed5 hnow5 hmkt5 hacct5 hpres5 hp0 hfr
        have htot := reachesErr_runN_add hguard5 hg
        exact reachesErr_exec htot 200 (by omega)

end Spec
