import Spec.Perps

/-!
# Small `perps::market` entry points and views

`poke` (10 instructions) plus the read-only views, refined end-to-end against the machine.
-/

namespace Spec
open Kit

/-! ## `poke` -/

/-- `poke(market, feed, clock)`: `price_checked` then `accrue` at `clock::timestamp_ms`. -/
def pokeModel (s : MarketState) (p ts ma now : UInt64) : Except Err MarketState :=
  if decide (p = 0) then .error (.moveAbort 3)
  else if decide (ts ≤ now ∧ now - ts ≤ ma) then accrueModel s p now
  else .error (.moveAbort 2)

def pokeProgram : List Ins :=
  [.moveLoc 1, .copyLoc 2, .callPriceChecked, .stLoc 3,
   .moveLoc 0, .moveLoc 3, .moveLoc 2, .callTsMs, .callAccrue, .ret]

def pokeInit (s : MarketState) (p ts ma now : UInt64) : M :=
  { pc := 0, locals := [.marketRef, .feedRef, .clockRef, .uninit], stack := [], obj := [],
    feed := [p, ts, ma], now := now, mkt := s }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem poke_exec (s : MarketState) (p ts ma now : UInt64) :
    match pokeModel s p ts ma now with
    | .ok s' =>
        ∃ m, exec pokeProgram 12 (pokeInit s p ts ma now) = .ok m ∧
          m.pc = 9 ∧ m.stack = [] ∧ m.mkt = s'
    | .error e => exec pokeProgram 12 (pokeInit s p ts ma now) = .err e := by
  by_cases hp : p = 0
  · subst hp
    have hd : decide ((0 : UInt64) = 0) = true := decide_eq_true rfl
    have hmod : pokeModel s 0 ts ma now = .error (.moveAbort 3) := by
      simp [pokeModel, hd]
    rw [hmod]
    simp (config := { maxSteps := 3000000 }) only [exec, pokeProgram, pokeInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      List.getD_cons_zero, List.getD_cons_succ, hd, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, Nat.reduceAdd]
  · have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
    by_cases hfr : ts ≤ now ∧ now - ts ≤ ma
    · have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
      have hmod : pokeModel s p ts ma now = accrueModel s p now := by
        simp [pokeModel, hpF, hfrT]
      rw [hmod]
      cases hacc : accrueModel s p now with
      | ok s' =>
        dsimp only
        have hrun : exec pokeProgram 12 (pokeInit s p ts ma now) =
            .ok ({ pc := 9, locals := [.uninit, .uninit, .uninit, .uninit], stack := [], obj := [], feed := [p, ts, ma], now := now, mkt := s' } : M) := by
          simp (config := { maxSteps := 3000000 }) only [exec, pokeProgram, pokeInit, step,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
            List.getD_cons_zero, List.getD_cons_succ, hacc, hpF, hfrT, decide_true, decide_false,
            ite_true, ite_false, Bool.false_eq_true, Nat.reduceAdd]
        exact ⟨_, hrun, rfl, rfl, rfl⟩
      | error e =>
        dsimp only
        simp (config := { maxSteps := 3000000 }) only [exec, pokeProgram, pokeInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.getD_cons_zero, List.getD_cons_succ, hacc, hpF, hfrT, decide_true, decide_false,
          ite_true, ite_false, Bool.false_eq_true, Nat.reduceAdd]
    · have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hfr
      have hmod : pokeModel s p ts ma now = .error (.moveAbort 2) := by
        simp [pokeModel, hpF, hfrF]
      rw [hmod]
      simp (config := { maxSteps := 3000000 }) only [exec, pokeProgram, pokeInit, step,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        List.getD_cons_zero, List.getD_cons_succ, hpF, hfrF, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true, Nat.reduceAdd]

/-! ## Read-only views -/

def marketReadProgram (k : Nat) : List Ins :=
  [.moveLoc 0, .immBorrowField k, .readRef, .ret]

def marketViewInit (s : MarketState) : M :=
  { pc := 0, locals := [.marketRef], stack := [], obj := [], mkt := s }

set_option linter.unusedSimpArgs false in
theorem marketRead_exec (s : MarketState) (k : Nat) (op : Operand)
    (h : MarketState.read s k = some op) :
    match exec (marketReadProgram k) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [op] ∧ m.mkt = s
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, marketReadProgram, marketViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    h, Nat.reduceAdd]
  simp

theorem long_size_exec (s : MarketState) :
    match exec (marketReadProgram 0) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.longSize] ∧ m.mkt = s
    | .err _ => False :=
  marketRead_exec s 0 (.u64 s.longSize) rfl

theorem short_size_exec (s : MarketState) :
    match exec (marketReadProgram 1) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.shortSize] ∧ m.mkt = s
    | .err _ => False :=
  marketRead_exec s 1 (.u64 s.shortSize) rfl

theorem funding_long_exec (s : MarketState) :
    match exec (marketReadProgram 4) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u128 s.fundingLong] ∧ m.mkt = s
    | .err _ => False :=
  marketRead_exec s 4 (.u128 s.fundingLong) rfl

theorem funding_short_exec (s : MarketState) :
    match exec (marketReadProgram 5) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u128 s.fundingShort] ∧ m.mkt = s
    | .err _ => False :=
  marketRead_exec s 5 (.u128 s.fundingShort) rfl

theorem last_funding_ms_exec (s : MarketState) :
    match exec (marketReadProgram 3) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.lastFundingMs] ∧ m.mkt = s
    | .err _ => False :=
  marketRead_exec s 3 (.u64 s.lastFundingMs) rfl

def feedReadProgram (k : Nat) : List Ins :=
  [.moveLoc 0, .immBorrowField k, .readRef, .ret]

def feedViewInit (p ts ma : UInt64) : M :=
  { pc := 0, locals := [.feedRef], stack := [], obj := [], feed := [p, ts, ma] }

set_option linter.unusedSimpArgs false in
theorem feed_price_exec (p ts ma : UInt64) :
    match exec (feedReadProgram 0) 5 (feedViewInit p ts ma) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 p] ∧ m.feed = [p, ts, ma]
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, feedReadProgram, feedViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.reduceAdd]
  simp

set_option linter.unusedSimpArgs false in
theorem feed_ts_exec (p ts ma : UInt64) :
    match exec (feedReadProgram 1) 5 (feedViewInit p ts ma) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 ts] ∧ m.feed = [p, ts, ma]
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, feedReadProgram, feedViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.reduceAdd]
  simp

def acctReadProgram (k : Nat) : List Ins :=
  [.moveLoc 0, .immBorrowField k, .readRef, .ret]

def acctViewInit (a : AccountState) : M :=
  { pc := 0, locals := [.acctRef], stack := [], obj := [], acct := a }

set_option linter.unusedSimpArgs false in
theorem acctRead_exec (a : AccountState) (k : Nat) (op : Operand)
    (h : AccountState.read a k = some op) :
    match exec (acctReadProgram k) 5 (acctViewInit a) with
    | .ok m => m.pc = 3 ∧ m.stack = [op] ∧ m.acct = a
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, acctReadProgram, acctViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    h, Nat.reduceAdd]
  simp

theorem size_of_exec (a : AccountState) :
    match exec (acctReadProgram 0) 5 (acctViewInit a) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 a.size] ∧ m.acct = a
    | .err _ => False :=
  acctRead_exec a 0 (.u64 a.size) rfl

theorem is_long_of_exec (a : AccountState) :
    match exec (acctReadProgram 1) 5 (acctViewInit a) with
    | .ok m => m.pc = 3 ∧ m.stack = [.bool a.isLong] ∧ m.acct = a
    | .err _ => False :=
  acctRead_exec a 1 (.bool a.isLong) rfl

theorem entry_price_of_exec (a : AccountState) :
    match exec (acctReadProgram 2) 5 (acctViewInit a) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 a.entryPrice] ∧ m.acct = a
    | .err _ => False :=
  acctRead_exec a 2 (.u64 a.entryPrice) rfl

theorem collateral_of_exec (a : AccountState) :
    match exec (acctReadProgram 4) 5 (acctViewInit a) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 a.collateral] ∧ m.acct = a
    | .err _ => False :=
  acctRead_exec a 4 (.u64 a.collateral) rfl

def balViewProgram (k : Nat) : List Ins :=
  [.moveLoc 0, .immBorrowField k, .balValueField k, .ret]

theorem vault_value_exec (s : MarketState) :
    match exec (balViewProgram 7) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.vault] ∧ m.mkt = s
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, balViewProgram, marketViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    MarketState.balOf, Nat.reduceAdd]
  simp

theorem liquidity_value_exec (s : MarketState) :
    match exec (balViewProgram 8) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.liquidity] ∧ m.mkt = s
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, balViewProgram, marketViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    MarketState.balOf, Nat.reduceAdd]
  simp

theorem insurance_value_exec (s : MarketState) :
    match exec (balViewProgram 10) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.insurance] ∧ m.mkt = s
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, balViewProgram, marketViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    MarketState.balOf, Nat.reduceAdd]
  simp

def hasAccountProgram : List Ins :=
  [.moveLoc 0, .immBorrowField 6, .moveLoc 1, .tableContains, .ret]

def hasAccountInit (s : MarketState) (present : Bool) : M :=
  { pc := 0, locals := [.marketRef, .addr], stack := [], obj := [], mkt := s, acctPresent := present }

set_option linter.unusedSimpArgs false in
theorem has_account_exec (s : MarketState) (present : Bool) :
    match exec hasAccountProgram 8 (hasAccountInit s present) with
    | .ok m => m.pc = 4 ∧ m.stack = [.bool present] ∧ m.mkt = s ∧ m.acctPresent = present
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, hasAccountProgram, hasAccountInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.reduceAdd]
  simp

def accountOfProgram : List Ins :=
  [.moveLoc 0, .immBorrowField 6, .moveLoc 1, .tableBorrow, .readRef, .ret]

def accountOfInit (s : MarketState) (a : AccountState) (present : Bool) : M :=
  { pc := 0, locals := [.marketRef, .addr], stack := [], obj := [], mkt := s, acct := a,
    acctPresent := present }

set_option linter.unusedSimpArgs false in
theorem account_of_present (s : MarketState) (a : AccountState) :
    match exec accountOfProgram 10 (accountOfInit s a true) with
    | .ok m => m.pc = 5 ∧ m.stack = [.acctVal] ∧ m.acct = a ∧ m.mkt = s
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, accountOfProgram, accountOfInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    ite_true, ite_false, Bool.false_eq_true, Nat.reduceAdd]
  simp

set_option linter.unusedSimpArgs false in
theorem account_of_absent (s : MarketState) (a : AccountState) :
    exec accountOfProgram 10 (accountOfInit s a false) = .err (.moveAbort 0x20005) := by
  simp (config := { maxSteps := 2000000 }) only [exec, accountOfProgram, accountOfInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    ite_true, ite_false, Bool.false_eq_true, Nat.reduceAdd]

end Spec
