import Spec.MoveVM

/-!
# Small `perps::market` entry points and views

`poke` (10 instructions) plus the read-only views, refined end-to-end against the machine.
-/

namespace Spec
open Kit

/-- `0 < x` from `x ≠ 0`, for `u64` (local copy so this module only imports `Spec.MoveVM`). -/
theorem small_u64_pos {x : UInt64} (h : x ≠ 0) : (0 : UInt64) < x := by
  rw [UInt64.lt_iff_toNat_lt]
  exact Nat.pos_of_ne_zero (fun hz => h (UInt64.toNat_inj.mp (by simpa using hz)))


set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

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

/-! ## `lp_supply`, `shares_of`, `set_paused`, `set_price`, `new_feed` -/

theorem lp_supply_exec (s : MarketState) :
    match exec (marketReadProgram 12) 5 (marketViewInit s) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 s.lpSupply] ∧ m.mkt = s
    | .err _ => False :=
  marketRead_exec s 12 (.u64 s.lpSupply) rfl

def shareReadProgram (k : Nat) : List Ins :=
  [.moveLoc 0, .immBorrowField k, .readRef, .ret]

def shareViewInit (sh : UInt64) : M :=
  { pc := 0, locals := [.shareRef], stack := [], obj := [], share := sh }

set_option linter.unusedSimpArgs false in
theorem shares_of_exec (sh : UInt64) :
    match exec (shareReadProgram 0) 5 (shareViewInit sh) with
    | .ok m => m.pc = 3 ∧ m.stack = [.u64 sh] ∧ m.share = sh
    | .err _ => False := by
  simp (config := { maxSteps := 2000000 }) only [exec, shareReadProgram, shareViewInit, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    ite_true, Nat.reduceAdd]
  simp

def setPausedModel (s : MarketState) (paused adminOK : Bool) : Except Err MarketState :=
  if adminOK then .ok { s with paused := paused } else .error (.moveAbort 4)

def setPausedProgram : List Ins :=
  [.moveLoc 2, .callSender, .copyLoc 0, .immBorrowField 16, .readRef, .eq, .brFalse 8, .branch 12,
   .moveLoc 0, .pop, .ldU64 4, .abort 4,
   .moveLoc 1, .moveLoc 0, .mutBorrowField 15, .writeRef, .ret]

def setPausedInit (s : MarketState) (paused adminOK : Bool) : M :=
  { pc := 0, locals := [.marketRef, .bool paused, .ctxRef], stack := [], obj := [],
    mkt := s, senderIsAdmin := adminOK }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem set_paused_exec (s : MarketState) (paused adminOK : Bool) :
    match setPausedModel s paused adminOK with
    | .ok s' =>
        ∃ m, exec setPausedProgram 20 (setPausedInit s paused adminOK) = .ok m ∧
          m.pc = 16 ∧ m.stack = [] ∧ m.mkt = s'
    | .error e => exec setPausedProgram 20 (setPausedInit s paused adminOK) = .err e := by
  cases adminOK with
  | true =>
    have hmod : setPausedModel s paused true = .ok { s with paused := paused } := by
      simp [setPausedModel]
    rw [hmod]
    have hrun : exec setPausedProgram 20 (setPausedInit s paused true) =
        .ok ({ pc := 16, locals := [.uninit, .uninit, .uninit], stack := [], obj := [], mkt := { s with paused := paused }, senderIsAdmin := true } : M) := by
      simp (config := { maxSteps := 3000000 }) only [exec, setPausedProgram, setPausedInit, step,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        MarketState.read, MarketState.write, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, Nat.reduceAdd]
    exact ⟨_, hrun, rfl, rfl, rfl⟩
  | false =>
    have hmod : setPausedModel s paused false = .error (.moveAbort 4) := by
      simp [setPausedModel]
    rw [hmod]
    simp (config := { maxSteps := 3000000 }) only [exec, setPausedProgram, setPausedInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      MarketState.read, MarketState.write, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Nat.reduceAdd]

def setPriceModel (_p _ts ma price now : UInt64) (adminOK : Bool) : Except Err (List UInt64) :=
  if adminOK then
    if price = 0 then .error (.moveAbort 3)
    else .ok [price, now, ma]
  else .error (.moveAbort 4)

def setPriceProgram : List Ins :=
  [.moveLoc 3, .callSender, .copyLoc 0, .immBorrowField 3, .readRef, .eq, .brFalse 8, .branch 14,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 4, .abort 4,
   .copyLoc 1, .ldU64 0, .gt, .brFalse 19, .branch 25,
   .moveLoc 0, .pop, .moveLoc 2, .pop, .ldU64 3, .abort 3,
   .copyLoc 1, .copyLoc 0, .mutBorrowField 0, .writeRef,
   .moveLoc 2, .callTsMs, .copyLoc 0, .mutBorrowField 1, .writeRef,
   .copyLoc 0, .freezeRef, .objectIdFeed,
   .moveLoc 1, .moveLoc 0, .immBorrowField 1, .readRef,
   .packPriceSet, .emitClosed, .ret]

def setPriceInit (p ts ma price now : UInt64) (adminOK : Bool) : M :=
  { pc := 0, locals := [.feedRef, .u64 price, .clockRef, .ctxRef], stack := [], obj := [],
    feed := [p, ts, ma], now := now, senderIsAdmin := adminOK }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem set_price_exec (p ts ma price now : UInt64) (adminOK : Bool) :
    match setPriceModel p ts ma price now adminOK with
    | .ok f =>
        ∃ m, exec setPriceProgram 50 (setPriceInit p ts ma price now adminOK) = .ok m ∧
          m.pc = 43 ∧ m.stack = [] ∧ m.feed = f
    | .error e => exec setPriceProgram 50 (setPriceInit p ts ma price now adminOK) = .err e := by
  cases adminOK with
  | false =>
    have hmod : setPriceModel p ts ma price now false = .error (.moveAbort 4) := by
      simp [setPriceModel]
    rw [hmod]
    simp (config := { maxSteps := 3000000 }) only [exec, setPriceProgram, setPriceInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  | true =>
    by_cases hp0 : price = 0
    · subst hp0
      have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
      have hmod : setPriceModel p ts ma 0 now true = .error (.moveAbort 3) := by
        simp [setPriceModel]
      rw [hmod]
      simp (config := { maxSteps := 3000000 }) only [exec, setPriceProgram, setPriceInit, step,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hlt0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    · have hgtP : decide ((0 : UInt64) < price) = true := decide_eq_true (small_u64_pos hp0)
      have hmod : setPriceModel p ts ma price now true = .ok [price, now, ma] := by
        simp [setPriceModel, hp0]
      rw [hmod]
      have hrun : exec setPriceProgram 50 (setPriceInit p ts ma price now true) =
          .ok ({ pc := 43, locals := [.uninit, .uninit, .uninit, .uninit], stack := [], obj := [], feed := [price, now, ma], now := now, senderIsAdmin := true } : M) := by
        simp (config := { maxSteps := 4000000 }) only [exec, setPriceProgram, setPriceInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.set_cons_succ, hgtP, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
          Nat.reduceAdd]
      exact ⟨_, hrun, rfl, rfl, rfl⟩

def newFeedModel (price ma now : UInt64) : Except Err (List UInt64) :=
  if price = 0 then .error (.moveAbort 3)
  else if ma = 0 then .error (.moveAbort 9)
  else .ok [price, now, ma]

def newFeedProgram : List Ins :=
  [.copyLoc 0, .ldU64 0, .gt, .brFalse 5, .branch 11,
   .moveLoc 3, .pop, .moveLoc 2, .pop, .ldU64 3, .abort 3,
   .copyLoc 1, .ldU64 0, .gt, .brFalse 16, .branch 22,
   .moveLoc 3, .pop, .moveLoc 2, .pop, .ldU64 9, .abort 9,
   .moveLoc 2, .callTsMs, .stLoc 5,
   .copyLoc 3, .callObjectNew, .moveLoc 3, .freezeRef, .callSender,
   .copyLoc 0, .copyLoc 5, .moveLoc 1, .packFeed, .stLoc 4,
   .immBorrowLoc 4, .objectIdFeed,
   .moveLoc 0, .moveLoc 5, .packPriceSet, .emitClosed,
   .moveLoc 4, .shareFeed, .ret]

def newFeedInit (price ma now : UInt64) : M :=
  { pc := 0, locals := [.u64 price, .u64 ma, .clockRef, .ctxRef, .uninit, .uninit],
    stack := [], obj := [], now := now }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
theorem new_feed_exec (price ma now : UInt64) :
    match newFeedModel price ma now with
    | .ok f =>
        ∃ m, exec newFeedProgram 50 (newFeedInit price ma now) = .ok m ∧
          m.pc = 43 ∧ m.stack = [] ∧ m.feed = f
    | .error e => exec newFeedProgram 50 (newFeedInit price ma now) = .err e := by
  by_cases hp0 : price = 0
  · subst hp0
    have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
    have hmod : newFeedModel 0 ma now = .error (.moveAbort 3) := by simp [newFeedModel]
    rw [hmod]
    simp (config := { maxSteps := 3000000 }) only [exec, newFeedProgram, newFeedInit, step,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hlt0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
  · have hgtP : decide ((0 : UInt64) < price) = true := decide_eq_true (small_u64_pos hp0)
    by_cases hm0 : ma = 0
    · subst hm0
      have hlt0 : decide ((0 : UInt64) < 0) = false := by decide
      have hmod : newFeedModel price 0 now = .error (.moveAbort 9) := by
        simp [newFeedModel, hp0]
      rw [hmod]
      simp (config := { maxSteps := 3000000 }) only [exec, newFeedProgram, newFeedInit, step,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hgtP, hlt0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    · have hgtM : decide ((0 : UInt64) < ma) = true := decide_eq_true (small_u64_pos hm0)
      have hmod : newFeedModel price ma now = .ok [price, now, ma] := by
        simp [newFeedModel, hp0, hm0]
      rw [hmod]
      have hrun : exec newFeedProgram 50 (newFeedInit price ma now) =
          .ok ({ pc := 43, locals := [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit], stack := [], obj := [], feed := [price, now, ma], now := now } : M) := by
        simp (config := { maxSteps := 4000000 }) only [exec, newFeedProgram, newFeedInit, step,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          hgtP, hgtM, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
      exact ⟨_, hrun, rfl, rfl, rfl⟩

end Spec
