import Spec.Liquidate

/-!
# `perps::market::open` (310 instructions)

Refinement of the 310-instruction body of `open` against `Spec.MoveVM`.
-/

namespace Spec
open Kit

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def openProgram : List Ins :=
  [.copyLoc 0,
   .immBorrowField 15,
   .readRef,
   .not,
   .brFalse 6,
   .branch 16,
   .moveLoc 0,
   .pop,
   .moveLoc 1,
   .pop,
   .moveLoc 5,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 11,
   .abort 11,
   .copyLoc 2,
   .ldU64 0,
   .gt,
   .brFalse 21,
   .branch 31,
   .moveLoc 0,
   .pop,
   .moveLoc 1,
   .pop,
   .moveLoc 5,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 1,
   .abort 1,
   .copyLoc 2,
   .copyLoc 0,
   .immBorrowField 14,
   .readRef,
   .le,
   .brFalse 38,
   .branch 48,
   .moveLoc 0,
   .pop,
   .moveLoc 1,
   .pop,
   .moveLoc 5,
   .pop,
   .moveLoc 4,
   .pop,
   .ldU64 7,
   .abort 7,
   .moveLoc 1,
   .copyLoc 4,
   .callPriceChecked,
   .stLoc 21,
   .copyLoc 0,
   .copyLoc 21,
   .moveLoc 4,
   .callTsMs,
   .callAccrue,
   .moveLoc 5,
   .freezeRef,
   .callSender,
   .stLoc 24,
   .copyLoc 0,
   .immBorrowField 6,
   .copyLoc 24,
   .tableContains,
   .brFalse 67,
   .branch 71,
   .moveLoc 0,
   .pop,
   .ldU64 5,
   .abort 5,
   .copyLoc 0,
   .immBorrowField 6,
   .copyLoc 24,
   .tableBorrow,
   .readRef,
   .stLoc 22,
   .immBorrowLoc 22,
   .immBorrowField 0,
   .readRef,
   .ldU64 0,
   .eq,
   .brFalse 86,
   .ldTrue,
   .stLoc 6,
   .branch 92,
   .immBorrowLoc 22,
   .immBorrowField 1,
   .readRef,
   .copyLoc 3,
   .eq,
   .stLoc 6,
   .moveLoc 6,
   .brFalse 95,
   .branch 99,
   .moveLoc 0,
   .pop,
   .ldU64 14,
   .abort 14,
   .copyLoc 0,
   .immBorrowField 4,
   .readRef,
   .stLoc 15,
   .copyLoc 0,
   .immBorrowField 5,
   .readRef,
   .stLoc 23,
   .immBorrowLoc 22,
   .immBorrowField 1,
   .readRef,
   .brFalse 114,
   .copyLoc 15,
   .stLoc 7,
   .branch 116,
   .copyLoc 23,
   .stLoc 7,
   .moveLoc 7,
   .stLoc 11,
   .immBorrowLoc 22,
   .immBorrowField 0,
   .readRef,
   .moveLoc 11,
   .immBorrowLoc 22,
   .immBorrowField 3,
   .readRef,
   .callFundingOwed,
   .stLoc 20,
   .copyLoc 20,
   .immBorrowLoc 22,
   .immBorrowField 4,
   .readRef,
   .lt,
   .brFalse 134,
   .branch 138,
   .moveLoc 0,
   .pop,
   .ldU64 6,
   .abort 6,
   .immBorrowLoc 22,
   .immBorrowField 4,
   .readRef,
   .moveLoc 20,
   .sub,
   .stLoc 17,
   .immBorrowLoc 22,
   .immBorrowField 0,
   .readRef,
   .copyLoc 2,
   .add,
   .stLoc 18,
   .copyLoc 18,
   .copyLoc 0,
   .immBorrowField 14,
   .readRef,
   .le,
   .brFalse 157,
   .branch 161,
   .moveLoc 0,
   .pop,
   .ldU64 7,
   .abort 7,
   .immBorrowLoc 22,
   .immBorrowField 0,
   .readRef,
   .ldU64 0,
   .eq,
   .brFalse 170,
   .copyLoc 21,
   .stLoc 8,
   .branch 190,
   .immBorrowLoc 22,
   .immBorrowField 0,
   .readRef,
   .castU128,
   .immBorrowLoc 22,
   .immBorrowField 2,
   .readRef,
   .castU128,
   .mul,
   .copyLoc 2,
   .castU128,
   .copyLoc 21,
   .castU128,
   .mul,
   .add,
   .copyLoc 18,
   .castU128,
   .div,
   .castU64,
   .stLoc 8,
   .moveLoc 8,
   .stLoc 12,
   .copyLoc 18,
   .moveLoc 21,
   .callNotional,
   .stLoc 19,
   .copyLoc 19,
   .copyLoc 0,
   .immBorrowField 9,
   .readRef,
   .castU128,
   .mul,
   .ldConst128 (U128.ofNat 10000),
   .div,
   .castU64,
   .stLoc 14,
   .copyLoc 17,
   .copyLoc 14,
   .gt,
   .brFalse 211,
   .branch 215,
   .moveLoc 0,
   .pop,
   .ldU64 6,
   .abort 6,
   .moveLoc 17,
   .copyLoc 14,
   .sub,
   .stLoc 16,
   .moveLoc 19,
   .copyLoc 16,
   .castU128,
   .copyLoc 0,
   .immBorrowField 11,
   .readRef,
   .castU128,
   .mul,
   .le,
   .brFalse 230,
   .branch 234,
   .moveLoc 0,
   .pop,
   .ldU64 12,
   .abort 12,
   .copyLoc 14,
   .ldU64 0,
   .gt,
   .brFalse 246,
   .copyLoc 0,
   .mutBorrowField 10,
   .copyLoc 0,
   .mutBorrowField 7,
   .moveLoc 14,
   .balSplitField 7,
   .balJoinField 10,
   .pop,
   .copyLoc 3,
   .brFalse 257,
   .copyLoc 0,
   .immBorrowField 0,
   .readRef,
   .moveLoc 2,
   .add,
   .copyLoc 0,
   .mutBorrowField 0,
   .writeRef,
   .branch 265,
   .copyLoc 0,
   .immBorrowField 1,
   .readRef,
   .moveLoc 2,
   .add,
   .copyLoc 0,
   .mutBorrowField 1,
   .writeRef,
   .copyLoc 3,
   .brFalse 270,
   .moveLoc 15,
   .stLoc 9,
   .branch 272,
   .moveLoc 23,
   .stLoc 9,
   .moveLoc 9,
   .stLoc 13,
   .copyLoc 0,
   .mutBorrowField 6,
   .copyLoc 24,
   .tableBorrow,
   .stLoc 10,
   .copyLoc 18,
   .copyLoc 10,
   .mutBorrowField 0,
   .writeRef,
   .copyLoc 3,
   .copyLoc 10,
   .mutBorrowField 1,
   .writeRef,
   .copyLoc 12,
   .copyLoc 10,
   .mutBorrowField 2,
   .writeRef,
   .copyLoc 16,
   .copyLoc 10,
   .mutBorrowField 4,
   .writeRef,
   .moveLoc 13,
   .moveLoc 10,
   .mutBorrowField 3,
   .writeRef,
   .moveLoc 0,
   .freezeRef,
   .objectIdMarket,
   .moveLoc 24,
   .moveLoc 18,
   .moveLoc 3,
   .moveLoc 12,
   .moveLoc 16,
   .packOpened,
   .emitClosed,
   .ret]

theorem openProgram_length : openProgram.length = 310 := by decide

def openInitLocals (size : UInt64) (isLong : Bool) : List Operand :=
  [.marketRef, .feedRef, .u64 size, .bool isLong, .clockRef, .ctxRef,
   .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
   .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit]

/-- Entry state of `open`: the six parameters in locals 0–5, the temporaries uninitialised. -/
def openInit (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) : M :=
  { pc := 0, locals := openInitLocals size isLong,
    stack := [], obj := [], mkt := s, acct := a, acctPresent := present,
    feed := [p, ts, ma], now := now }

/-- Local layout from pc 58 onwards: locals 1, 4 and 5 have been consumed. -/
def olc2 (l2 l3 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 : Operand) :
    List Operand :=
  [.marketRef, .uninit, l2, l3, .uninit, .uninit, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
   l16, l17, l18, l19, l20, l21, l22, l23, l24]

def loc71 (size : UInt64) (isLong : Bool) (p : UInt64) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit
    .uninit .uninit .uninit .uninit (.u64 p) .uninit .uninit .addr

def loc99 (size : UInt64) (isLong : Bool) (p : UInt64) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit
    .uninit .uninit .uninit .uninit (.u64 p) .acctVal .uninit .addr

def loc138 (size : UInt64) (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (owed : UInt64) :
    List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit (.u128 longAcc)
    .uninit .uninit .uninit .uninit (.u64 owed) (.u64 p) .acctVal (.u128 shortAcc) .addr

def loc144 (size : UInt64) (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before : UInt64) :
    List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit (.u128 longAcc)
    .uninit (.u64 margin_before) .uninit .uninit .uninit (.u64 p) .acctVal (.u128 shortAcc) .addr

def loc161 (size : UInt64) (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128)
    (margin_before new_size : UInt64) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit .uninit (.u128 longAcc)
    .uninit (.u64 margin_before) (.u64 new_size) .uninit .uninit (.u64 p) .acctVal (.u128 shortAcc) .addr

def loc196 (size : UInt64) (isLong : Bool) (longAcc shortAcc : U128)
    (margin_before new_size : UInt64) (entry : UInt64) (notional : U128) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) .uninit .uninit (.u128 longAcc)
    .uninit (.u64 margin_before) (.u64 new_size) (.u128 notional) .uninit .uninit .acctVal (.u128 shortAcc) .addr

def loc206 (size : UInt64) (isLong : Bool) (longAcc shortAcc : U128)
    (margin_before new_size : UInt64) (entry fee : UInt64) (notional : U128) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) .uninit (.u64 fee) (.u128 longAcc)
    .uninit (.u64 margin_before) (.u64 new_size) (.u128 notional) .uninit .uninit .acctVal (.u128 shortAcc) .addr

def loc219 (size : UInt64) (isLong : Bool) (longAcc shortAcc : U128)
    (new_size : UInt64) (entry fee margin : UInt64) (notional : U128) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) .uninit (.u64 fee) (.u128 longAcc)
    (.u64 margin) .uninit (.u64 new_size) (.u128 notional) .uninit .uninit .acctVal (.u128 shortAcc) .addr

def loc234 (size : UInt64) (isLong : Bool) (longAcc shortAcc : U128)
    (new_size : UInt64) (entry fee margin : UInt64) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) .uninit (.u64 fee) (.u128 longAcc)
    (.u64 margin) .uninit (.u64 new_size) .uninit .uninit .uninit .acctVal (.u128 shortAcc) .addr

def loc246 (l14 : Operand) (size : UInt64) (isLong : Bool) (longAcc shortAcc : U128)
    (margin new_size entry : UInt64) : List Operand :=
  olc2 (.u64 size) (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) .uninit l14 (.u128 longAcc)
    (.u64 margin) .uninit (.u64 new_size) .uninit .uninit .uninit .acctVal (.u128 shortAcc) .addr

def loc265 (l14 : Operand) (isLong : Bool) (longAcc shortAcc : U128)
    (margin new_size entry : UInt64) : List Operand :=
  olc2 .uninit (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) .uninit l14 (.u128 longAcc)
    (.u64 margin) .uninit (.u64 new_size) .uninit .uninit .uninit .acctVal (.u128 shortAcc) .addr

def loc274 (isLong : Bool) (entry margin new_size : UInt64) (entryAcc : U128)
    (l14 l15 l23 : Operand) : List Operand :=
  olc2 .uninit (.bool isLong)
    .uninit .uninit .uninit .uninit .uninit .uninit (.u64 entry) (.u128 entryAcc) l14 l15
    (.u64 margin) .uninit (.u64 new_size) .uninit .uninit .uninit .acctVal l23 .addr

def locFinal (l14 l15 l23 : Operand) : List Operand :=
  [.uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
   .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, l14, l15,
   .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .acctVal, l23, .uninit]

def opAccNow (s : MarketState) (a : AccountState) : U128 :=
  if a.isLong then s.fundingLong else s.fundingShort

def opOwed (s : MarketState) (a : AccountState) : UInt64 :=
  fundingOwedResult a.size (opAccNow s a) a.fundingEntry

def opFeeMul (s : MarketState) (new_size price : UInt64) : U128 :=
  U128.mul (notionalResult new_size price) (U128.ofU64 s.openFeeBps)

def opFeeOk (s : MarketState) (new_size price : UInt64) : Bool :=
  decide (notionalResult new_size price = 0 ∨
    U128.div (opFeeMul s new_size price) (notionalResult new_size price) = U128.ofU64 s.openFeeBps)

def opFee (s : MarketState) (new_size price : UInt64) : UInt64 :=
  (U128.div (opFeeMul s new_size price) (U128.ofNat 10000)).toU64

def opEntryP1 (a : AccountState) : U128 :=
  U128.mul (U128.ofU64 a.size) (U128.ofU64 a.entryPrice)

def opEntryP2 (size price : UInt64) : U128 :=
  U128.mul (U128.ofU64 size) (U128.ofU64 price)

def opEntryVal (a : AccountState) (new_size price size : UInt64) : UInt64 :=
  U128.toU64 (U128.div (U128.add (opEntryP1 a) (opEntryP2 size price)) (U128.ofU64 new_size))

def opEntryCalc (a : AccountState) (new_size price size : UInt64) : Except Err UInt64 :=
  if a.size = 0 then .ok price
  else if U128.addOverflow (opEntryP1 a) (opEntryP2 size price) then .error .arithmeticOverflow
  else if U128.ofU64 new_size = 0 then .error .arithmeticOverflow
  else .ok (opEntryVal a new_size price size)

def opSizeTail (s2 : MarketState) (a : AccountState) (size : UInt64) (isLong : Bool)
    (new_size entry margin : UInt64) (longAcc shortAcc : U128) :
    Except Err (MarketState × AccountState) :=
  if isLong then
    if s2.longSize + size < s2.longSize then .error .arithmeticOverflow
    else .ok ({ s2 with longSize := s2.longSize + size },
      { a with size := new_size, isLong := isLong, entryPrice := entry, collateral := margin, fundingEntry := longAcc })
  else
    if s2.shortSize + size < s2.shortSize then .error .arithmeticOverflow
    else .ok ({ s2 with shortSize := s2.shortSize + size },
      { a with size := new_size, isLong := isLong, entryPrice := entry, collateral := margin, fundingEntry := shortAcc })

def opFeeBranch (s1 : MarketState) (a : AccountState) (size : UInt64) (isLong : Bool)
    (new_size entry margin fee : UInt64) (longAcc shortAcc : U128) :
    Except Err (MarketState × AccountState) :=
  if 0 < fee then
    if fee ≤ s1.vault then
      if s1.insurance + fee < s1.insurance then .error .arithmeticOverflow
      else opSizeTail { s1 with vault := s1.vault - fee, insurance := s1.insurance + fee }
        a size isLong new_size entry margin longAcc shortAcc
    else .error (.moveAbort 0x2000b)
  else
    opSizeTail s1 a size isLong new_size entry margin longAcc shortAcc

def opFeeGuard (s1 : MarketState) (a : AccountState) (size : UInt64) (isLong : Bool)
    (new_size price entry : UInt64) (margin_before fee : UInt64) (longAcc shortAcc : U128) :
    Except Err (MarketState × AccountState) :=
  if margin_before > fee then
    let margin := margin_before - fee
    if notionalResult new_size price ≤ U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage) then
      opFeeBranch s1 a size isLong new_size entry margin fee longAcc shortAcc
    else .error (.moveAbort 12)
  else .error (.moveAbort 6)

def opFeeStage (s1 : MarketState) (a : AccountState) (size : UInt64) (isLong : Bool)
    (new_size price entry : UInt64) (margin_before : UInt64) (longAcc shortAcc : U128) :
    Except Err (MarketState × AccountState) :=
  if opFeeOk s1 new_size price then
    opFeeGuard s1 a size isLong new_size price entry margin_before (opFee s1 new_size price) longAcc shortAcc
  else .error .arithmeticOverflow

def opNewSize (s1 : MarketState) (a : AccountState) (size : UInt64) (isLong : Bool)
    (price margin_before : UInt64) (longAcc shortAcc : U128) :
    Except Err (MarketState × AccountState) :=
  if a.size + size < a.size then .error .arithmeticOverflow
  else
    let new_size := a.size + size
    if new_size ≤ s1.maxSize then
      match opEntryCalc a new_size price size with
      | .error e => .error e
      | .ok entry => opFeeStage s1 a size isLong new_size price entry margin_before longAcc shortAcc
    else .error (.moveAbort 7)

def opAfterFlip (s1 : MarketState) (a : AccountState) (size : UInt64) (price : UInt64)
    (isLong : Bool) : Except Err (MarketState × AccountState) :=
  let owed := opOwed s1 a
  if fundingOwedSafe a.size (opAccNow s1 a) a.fundingEntry then
    if owed < a.collateral then
      opNewSize s1 a size isLong price (a.collateral - owed) s1.fundingLong s1.fundingShort
    else .error (.moveAbort 6)
  else .error .arithmeticOverflow

def opFinalAcct (a : AccountState) (new_size entry margin : UInt64) (isLong : Bool)
    (entryAcc : U128) : AccountState :=
  { a with size := new_size, isLong := isLong, entryPrice := entry, collateral := margin, fundingEntry := entryAcc }

/-- The model of the 310 instructions of `perps::market::open`. -/
def openModel (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) : Except Err (MarketState × AccountState) :=
  if s.paused then .error (.moveAbort 11)
  else if size = 0 then .error (.moveAbort 1)
  else if size ≤ s.maxSize then
    if p = 0 then .error (.moveAbort 3)
    else if ts ≤ now ∧ now - ts ≤ ma then
      match accrueModel s p now with
      | .error e => .error e
      | .ok s1 =>
        if !present then .error (.moveAbort 5)
        else if a.size = 0 ∨ a.isLong = isLong then opAfterFlip s1 a size p isLong
        else .error (.moveAbort 14)
    else .error (.moveAbort 2)
  else .error (.moveAbort 7)




theorem u128_mul_ofU64_ok (a b : UInt64) :
    U128.ofU64 a = 0 ∨
      U128.div (U128.mul (U128.ofU64 a) (U128.ofU64 b)) (U128.ofU64 a) = U128.ofU64 b := by
  by_cases hz : U128.ofU64 a = 0
  · exact Or.inl hz
  · right
    exact U128.div_mul_ofU64_of_ne (a := a) (b := b)
      (fun ha => hz (by rw [ha]; exact U128.ofU64_zero))

/-! ## Leading guards: paused, size > 0, size ≤ max_size -/

set_option linter.unusedSimpArgs false in
theorem open_abort11 (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) (hp : s.paused = true) :
    reachesErr openProgram 14 (openInit s a present p ts ma now size isLong) (.moveAbort 11) := by
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, openProgram, openInit, openInitLocals, step,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hp, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_abort1 (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) (hp : s.paused = false) (hsize : size = 0) :
    reachesErr openProgram 19 (openInit s a present p ts ma now size isLong) (.moveAbort 1) := by
  have hgtF : decide ((0 : UInt64) < size) = false := by rw [hsize]; rfl
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, openProgram, openInit, openInitLocals, step,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hp, hgtF, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_abort7_1 (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) (hp : s.paused = false) (hsize : size ≠ 0)
    (hgt : ¬ size ≤ s.maxSize) :
    reachesErr openProgram 26 (openInit s a present p ts ma now size isLong) (.moveAbort 7) := by
  have hgtT : decide ((0 : UInt64) < size) = true := decide_eq_true (u64_pos_of_ne_zero hsize)
  have hleF : decide (size ≤ s.maxSize) = false := decide_eq_false_iff_not.mpr hgt
  simp (config := { maxSteps := 4000000 }) only [reachesErr, runN, openProgram, openInit, openInitLocals, step,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hp, hgtT, hleF, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_guards_ok (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) (hp : s.paused = false) (hsize : size ≠ 0)
    (hle : size ≤ s.maxSize) :
    runN openProgram 18 (openInit s a present p ts ma now size isLong) =
      some { openInit s a present p ts ma now size isLong with pc := 48 } := by
  have hgtT : decide ((0 : UInt64) < size) = true := decide_eq_true (u64_pos_of_ne_zero hsize)
  have hleT : decide (size ≤ s.maxSize) = true := decide_eq_true hle
  simp (config := { maxSteps := 4000000 }) only [runN, openProgram, openInit, openInitLocals, step,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hp, hgtT, hleT, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


/-! ## Price check, accrue, sender, table lookup -/

set_option linter.unusedSimpArgs false in
theorem open_price_abort3 (m : M) (p ts ma now : UInt64) (s : MarketState) (size : UInt64)
    (isLong : Bool) (hpc : m.pc = 48) (hst : m.stack = [])
    (hloc : m.locals = openInitLocals size isLong) (hfeed : m.feed = [p, ts, ma])
    (hnow : m.now = now) (hmkt : m.mkt = s) (hp0 : p = 0) :
    reachesErr openProgram 2 m (.moveAbort 3) := by
  simp (config := { maxSteps := 200000 }) only [reachesErr, runN, openProgram, openInitLocals, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hp0,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_price_abort2 (m : M) (p ts ma now : UInt64) (s : MarketState) (size : UInt64)
    (isLong : Bool) (hpc : m.pc = 48) (hst : m.stack = [])
    (hloc : m.locals = openInitLocals size isLong) (hfeed : m.feed = [p, ts, ma])
    (hnow : m.now = now) (hmkt : m.mkt = s) (hp : p ≠ 0)
    (hfr : ¬ (ts ≤ now ∧ now - ts ≤ ma)) :
    reachesErr openProgram 2 m (.moveAbort 2) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrF : decide (ts ≤ now ∧ now - ts ≤ ma) = false := decide_eq_false_iff_not.mpr hfr
  simp (config := { maxSteps := 200000 }) only [reachesErr, runN, openProgram, openInitLocals, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hpF, hfrF,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_accrue_err (m : M) (p ts ma now : UInt64) (s : MarketState) (size : UInt64)
    (isLong : Bool) (e : Err) (hpc : m.pc = 48) (hst : m.stack = [])
    (hloc : m.locals = openInitLocals size isLong) (hfeed : m.feed = [p, ts, ma])
    (hnow : m.now = now) (hmkt : m.mkt = s) (hp : p ≠ 0)
    (hfr : ts ≤ now ∧ now - ts ≤ ma) (hacc : accrueModel s p now = .error e) :
    reachesErr openProgram 8 m e := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  simp (config := { maxSteps := 300000 }) only [reachesErr, runN, openProgram, openInitLocals, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hpF, hfrT,
    hacc, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_absent (m : M) (p ts ma now : UInt64) (s s1 : MarketState) (a : AccountState)
    (size : UInt64) (isLong : Bool) (hpc : m.pc = 48) (hst : m.stack = [])
    (hloc : m.locals = openInitLocals size isLong) (hfeed : m.feed = [p, ts, ma])
    (hnow : m.now = now) (hmkt : m.mkt = s) (hacct : m.acct = a)
    (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) (hpres : m.acctPresent = false) :
    reachesErr openProgram 21 m (.moveAbort 5) := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, openProgram, openInitLocals, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hacct, hpF,
    hfrT, hacc, hpres, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_present_ok (m : M) (p ts ma now : UInt64) (s s1 : MarketState)
    (a : AccountState) (size : UInt64) (isLong : Bool)
    (hpc : m.pc = 48) (hst : m.stack = []) (hloc : m.locals = openInitLocals size isLong)
    (hfeed : m.feed = [p, ts, ma]) (hnow : m.now = now) (hmkt : m.mkt = s)
    (hacct : m.acct = a) (hp : p ≠ 0) (hfr : ts ≤ now ∧ now - ts ≤ ma)
    (hacc : accrueModel s p now = .ok s1) (hpres : m.acctPresent = true) :
    runN openProgram 19 m =
      some { m with pc := 71, locals := loc71 size isLong p, stack := [], mkt := s1, acct := a, acctPresent := true } := by
  have hpF : decide (p = 0) = false := decide_eq_false_iff_not.mpr hp
  have hfrT : decide (ts ≤ now ∧ now - ts ≤ ma) = true := decide_eq_true hfr
  simp (config := { maxSteps := 600000 }) only [runN, openProgram, openInitLocals, step,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.getD_cons_zero, List.getD_cons_succ, hpc, hst, hloc, hfeed, hnow, hmkt, hacct, hpF,
    hfrT, hacc, hpres, loc71, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


/-! ## The account exists and the flip guard -/

set_option linter.unusedSimpArgs false in
theorem open_flip_abort14 (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 71) (hst : m.stack = [])
    (hloc : m.locals = loc71 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (hsize : a.size ≠ 0) (hne : a.isLong ≠ isLong) :
    reachesErr openProgram 23 m (.moveAbort 14) := by
  have hbeq0 : (a.size == 0) = false := by
    cases hh : (a.size == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) hsize
  have hbeqL : (a.isLong == isLong) = false := by
    cases hh : (a.isLong == isLong)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) hne
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, openProgram, step,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hbeq0, hbeqL, loc71, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_flip_ok_zero (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 71) (hst : m.stack = [])
    (hloc : m.locals = loc71 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (hsize : a.size = 0) :
    runN openProgram 18 m = some { m with pc := 99, locals := loc99 size isLong p } := by
  have hbeq0 : (a.size == 0) = true := by simp [hsize]
  simp (config := { maxSteps := 500000 }) only [runN, openProgram, step, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, hbeq0, loc71, loc99, olc2, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_flip_ok_nonzero (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 71) (hst : m.stack = [])
    (hloc : m.locals = loc71 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (hsize : a.size ≠ 0) (heq : a.isLong = isLong) :
    runN openProgram 21 m = some { m with pc := 99, locals := loc99 size isLong p } := by
  have hbeq0 : (a.size == 0) = false := by
    cases hh : (a.size == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) hsize
  have hbeqL : (a.isLong == isLong) = true := by simp [heq]
  simp (config := { maxSteps := 500000 }) only [runN, openProgram, step, AccountState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, hbeq0, hbeqL, loc71, loc99, olc2, decide_true,
    decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
    Nat.reduceAdd]


/-! ## `acc_now`, `funding_owed_of`, and the collateral guard -/

set_option linter.unusedSimpArgs false in
theorem open_owed_ok_long (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 99) (hst : m.stack = [])
    (hloc : m.locals = loc99 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (ha : a.isLong = true)
    (hsafe : fundingOwedSafe a.size s1.fundingLong a.fundingEntry)
    (hlt : fundingOwedResult a.size s1.fundingLong a.fundingEntry < a.collateral) :
    runN openProgram 33 m =
      some { m with pc := 138, locals := loc138 size isLong p s1.fundingLong s1.fundingShort (fundingOwedResult a.size s1.fundingLong a.fundingEntry) } := by
  have hltT : decide (fundingOwedResult a.size s1.fundingLong a.fundingEntry < a.collateral) = true :=
    decide_eq_true hlt
  have hstep := fundingOwedStep_eq_ok_of_safe hsafe
  simp (config := { maxSteps := 1000000 }) only [runN, openProgram, step, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hltT, hstep, loc99, loc138, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_owed_ok_short (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 99) (hst : m.stack = [])
    (hloc : m.locals = loc99 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (ha : a.isLong = false)
    (hsafe : fundingOwedSafe a.size s1.fundingShort a.fundingEntry)
    (hlt : fundingOwedResult a.size s1.fundingShort a.fundingEntry < a.collateral) :
    runN openProgram 32 m =
      some { m with pc := 138, locals := loc138 size isLong p s1.fundingLong s1.fundingShort (fundingOwedResult a.size s1.fundingShort a.fundingEntry) } := by
  have hltT : decide (fundingOwedResult a.size s1.fundingShort a.fundingEntry < a.collateral) = true :=
    decide_eq_true hlt
  have hstep := fundingOwedStep_eq_ok_of_safe hsafe
  simp (config := { maxSteps := 1000000 }) only [runN, openProgram, step, MarketState.read,
    AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hltT, hstep, loc99, loc138, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_owed_abort6_long (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 99) (hst : m.stack = [])
    (hloc : m.locals = loc99 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (ha : a.isLong = true)
    (hsafe : fundingOwedSafe a.size s1.fundingLong a.fundingEntry)
    (hge : ¬ fundingOwedResult a.size s1.fundingLong a.fundingEntry < a.collateral) :
    reachesErr openProgram 35 m (.moveAbort 6) := by
  have hltF : decide (fundingOwedResult a.size s1.fundingLong a.fundingEntry < a.collateral) = false :=
    decide_eq_false_iff_not.mpr hge
  have hstep := fundingOwedStep_eq_ok_of_safe hsafe
  simp (config := { maxSteps := 1000000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hltF, hstep,
    loc99, loc138, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_owed_abort6_short (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 99) (hst : m.stack = [])
    (hloc : m.locals = loc99 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (ha : a.isLong = false)
    (hsafe : fundingOwedSafe a.size s1.fundingShort a.fundingEntry)
    (hge : ¬ fundingOwedResult a.size s1.fundingShort a.fundingEntry < a.collateral) :
    reachesErr openProgram 34 m (.moveAbort 6) := by
  have hltF : decide (fundingOwedResult a.size s1.fundingShort a.fundingEntry < a.collateral) = false :=
    decide_eq_false_iff_not.mpr hge
  have hstep := fundingOwedStep_eq_ok_of_safe hsafe
  simp (config := { maxSteps := 1000000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hltF, hstep,
    loc99, loc138, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_owed_overflow_long (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 99) (hst : m.stack = [])
    (hloc : m.locals = loc99 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (ha : a.isLong = true)
    (hnot : ¬ fundingOwedSafe a.size s1.fundingLong a.fundingEntry) :
    reachesErr openProgram 24 m .arithmeticOverflow := by
  have hstep := fundingOwedStep_eq_err_of_not_safe hnot
  simp (config := { maxSteps := 1000000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hstep,
    loc99, loc138, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_owed_overflow_short (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (hpc : m.pc = 99) (hst : m.stack = [])
    (hloc : m.locals = loc99 size isLong p) (hmkt : m.mkt = s1) (hacct : m.acct = a)
    (hpres : m.acctPresent = true) (ha : a.isLong = false)
    (hnot : ¬ fundingOwedSafe a.size s1.fundingShort a.fundingEntry) :
    reachesErr openProgram 23 m .arithmeticOverflow := by
  have hstep := fundingOwedStep_eq_err_of_not_safe hnot
  simp (config := { maxSteps := 1000000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, AccountState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hstep,
    loc99, loc138, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


/-! ## `margin_before`, `new_size`, and the second `max_size` guard -/

set_option linter.unusedSimpArgs false in
theorem open_margin_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (owed : UInt64)
    (hpc : m.pc = 138) (hst : m.stack = []) (hloc : m.locals = loc138 size isLong p s1.fundingLong s1.fundingShort owed)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hlt : owed < a.collateral) :
    runN openProgram 6 m =
      some { m with pc := 144, locals := loc144 size isLong p s1.fundingLong s1.fundingShort (a.collateral - owed) } := by
  have hnotlt : ¬ (a.collateral < owed) := by
    intro h
    exact Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp h) (UInt64.lt_iff_toNat_lt.mp hlt)
  have hnotltF : (a.collateral < owed) = False := eq_false hnotlt
  simp (config := { maxSteps := 300000 }) only [runN, openProgram, step, AccountState.read,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hnotltF, loc138, loc144, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_newsize_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (margin_before : UInt64)
    (hpc : m.pc = 144) (hst : m.stack = [])
    (hloc : m.locals = loc144 size isLong p s1.fundingLong s1.fundingShort margin_before)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hnov : ¬ (a.size + size < a.size)) (hle : a.size + size ≤ s1.maxSize) :
    runN openProgram 13 m =
      some { m with pc := 161, locals := loc161 size isLong p s1.fundingLong s1.fundingShort margin_before (a.size + size) } := by
  have hnovF : (a.size + size < a.size) = False := eq_false hnov
  have hleT : decide (a.size + size ≤ s1.maxSize) = true := decide_eq_true hle
  simp (config := { maxSteps := 500000 }) only [runN, openProgram, step, AccountState.read,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hnovF, hleT, loc144, loc161, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_newsize_overflow (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (margin_before : UInt64)
    (hpc : m.pc = 144) (hst : m.stack = [])
    (hloc : m.locals = loc144 size isLong p s1.fundingLong s1.fundingShort margin_before)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hov : a.size + size < a.size) :
    reachesErr openProgram 4 m .arithmeticOverflow := by
  have hovT : (a.size + size < a.size) = True := eq_true hov
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, openProgram, step,
    AccountState.read, MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hovT, loc144,
    olc2, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_maxsize_abort7 (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (margin_before : UInt64)
    (hpc : m.pc = 144) (hst : m.stack = [])
    (hloc : m.locals = loc144 size isLong p s1.fundingLong s1.fundingShort margin_before)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hnov : ¬ (a.size + size < a.size)) (hgt : ¬ (a.size + size ≤ s1.maxSize)) :
    reachesErr openProgram 15 m (.moveAbort 7) := by
  have hnovF : (a.size + size < a.size) = False := eq_false hnov
  have hleF : decide (a.size + size ≤ s1.maxSize) = false := decide_eq_false_iff_not.mpr hgt
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, openProgram, step,
    AccountState.read, MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hnovF, hleF,
    loc144, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]


/-! ## Entry price computation and `notional_of` -/

set_option linter.unusedSimpArgs false in
theorem open_entry_zero (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before new_size : UInt64)
    (hpc : m.pc = 161) (hst : m.stack = [])
    (hloc : m.locals = loc161 size isLong p longAcc shortAcc margin_before new_size)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsize : a.size = 0) :
    runN openProgram 15 m =
      some { m with pc := 196, locals := loc196 size isLong longAcc shortAcc margin_before new_size p (notionalResult new_size p) } := by
  have hbeq0 : (a.size == 0) = true := by simp [hsize]
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, AccountState.read,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hbeq0, loc161, loc196, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_entry_nonzero_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before new_size : UInt64)
    (hpc : m.pc = 161) (hst : m.stack = [])
    (hloc : m.locals = loc161 size isLong p longAcc shortAcc margin_before new_size)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsize : a.size ≠ 0) (hsz : size ≠ 0) (hnewsz : new_size ≠ 0)
    (hnovAdd : U128.addOverflow (opEntryP1 a) (opEntryP2 size p) = false) :
    runN openProgram 32 m =
      some { m with pc := 196, locals := loc196 size isLong longAcc shortAcc margin_before new_size (opEntryVal a new_size p size) (notionalResult new_size p) } := by
  have hbeq0 : (a.size == 0) = false := by
    cases hh : (a.size == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) hsize
  have haNZ : U128.ofU64 a.size ≠ 0 := fun h => hsize ((U128.ofU64_eq_zero_iff a.size).mp h)
  have hszNZ : U128.ofU64 size ≠ 0 := fun h => hsz ((U128.ofU64_eq_zero_iff size).mp h)
  have hnsNZ : U128.ofU64 new_size ≠ 0 := fun h => hnewsz ((U128.ofU64_eq_zero_iff new_size).mp h)
  have hdivF : (U128.ofU64 new_size = 0) = False := eq_false hnsNZ
  have hdiv1 : U128.div (U128.mul (U128.ofU64 a.size) (U128.ofU64 a.entryPrice)) (U128.ofU64 a.size) = U128.ofU64 a.entryPrice :=
    U128.div_mul_ofU64_of_ne (a := a.size) (b := a.entryPrice) hsize
  have hdiv2 : U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 p)) (U128.ofU64 size) = U128.ofU64 p :=
    U128.div_mul_ofU64_of_ne (a := size) (b := p) hsz
  have hnovAddE : U128.addOverflow (U128.mul (U128.ofU64 a.size) (U128.ofU64 a.entryPrice)) (U128.mul (U128.ofU64 size) (U128.ofU64 p)) = false := by
    simpa [opEntryP1, opEntryP2] using hnovAdd
  simp (config := { maxSteps := 1500000 }) only [runN, openProgram, step, AccountState.read,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hbeq0, haNZ, hszNZ, hnsNZ, hdivF,
    hdiv1, hdiv2, hnovAddE, opEntryP1, opEntryP2, opEntryVal, loc161, loc196, olc2, decide_true,
    decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
    Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_entry_overflow (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before new_size : UInt64)
    (hpc : m.pc = 161) (hst : m.stack = [])
    (hloc : m.locals = loc161 size isLong p longAcc shortAcc margin_before new_size)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsize : a.size ≠ 0) (hsz : size ≠ 0)
    (hovAdd : U128.addOverflow (opEntryP1 a) (opEntryP2 size p) = true) :
    reachesErr openProgram 20 m .arithmeticOverflow := by
  have hbeq0 : (a.size == 0) = false := by
    cases hh : (a.size == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hh) hsize
  have haNZ : U128.ofU64 a.size ≠ 0 := fun h => hsize ((U128.ofU64_eq_zero_iff a.size).mp h)
  have hszNZ : U128.ofU64 size ≠ 0 := fun h => hsz ((U128.ofU64_eq_zero_iff size).mp h)
  have hdiv1 : U128.div (U128.mul (U128.ofU64 a.size) (U128.ofU64 a.entryPrice)) (U128.ofU64 a.size) = U128.ofU64 a.entryPrice :=
    U128.div_mul_ofU64_of_ne (a := a.size) (b := a.entryPrice) hsize
  have hdiv2 : U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 p)) (U128.ofU64 size) = U128.ofU64 p :=
    U128.div_mul_ofU64_of_ne (a := size) (b := p) hsz
  have hovAddE : U128.addOverflow (U128.mul (U128.ofU64 a.size) (U128.ofU64 a.entryPrice)) (U128.mul (U128.ofU64 size) (U128.ofU64 p)) = true := by
    simpa [opEntryP1, opEntryP2] using hovAdd
  simp (config := { maxSteps := 1500000 }) only [reachesErr, runN, openProgram, step,
    AccountState.read, MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hbeq0, haNZ,
    hszNZ, hdiv1, hdiv2, hovAddE, opEntryP1, opEntryP2, loc161, olc2, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


/-! ## Fee computation, the fee guard, and the leverage guard -/

set_option linter.unusedSimpArgs false in
theorem open_fee_calc_zero (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before new_size entry : UInt64)
    (hpc : m.pc = 196) (hst : m.stack = [])
    (hloc : m.locals = loc196 size isLong longAcc shortAcc margin_before new_size entry (notionalResult new_size p))
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hzero : notionalResult new_size p = 0) :
    runN openProgram 10 m =
      some { m with pc := 206, locals := loc206 size isLong longAcc shortAcc margin_before new_size entry (opFee s1 new_size p) (notionalResult new_size p) } := by
  have h10ne : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  have hdiv0 : U128.div 0 (U128.ofNat 10000) = 0 := u128_div_zero _
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, hzero, h10ne, hdiv0, opFee, opFeeMul, U128.zero_mul,
    u128_toU64_zero, loc196, loc206, olc2, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_calc_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before new_size entry : UInt64)
    (hpc : m.pc = 196) (hst : m.stack = [])
    (hloc : m.locals = loc196 size isLong longAcc shortAcc margin_before new_size entry (notionalResult new_size p))
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hne : notionalResult new_size p ≠ 0)
    (hdiv : U128.div (U128.mul (notionalResult new_size p) (U128.ofU64 s1.openFeeBps))
      (notionalResult new_size p) = U128.ofU64 s1.openFeeBps) :
    runN openProgram 10 m =
      some { m with pc := 206, locals := loc206 size isLong longAcc shortAcc margin_before new_size entry (opFee s1 new_size p) (notionalResult new_size p) } := by
  have h10ne : U128.ofNat 10000 ≠ 0 := U128.ofNat_ne_zero (n := 10000) (by decide)
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, hne, hdiv, h10ne, opFee, opFeeMul, loc196, loc206, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_calc_overflow (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (p : UInt64) (longAcc shortAcc : U128) (margin_before new_size entry : UInt64)
    (hpc : m.pc = 196) (hst : m.stack = [])
    (hloc : m.locals = loc196 size isLong longAcc shortAcc margin_before new_size entry (notionalResult new_size p))
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hne : notionalResult new_size p ≠ 0)
    (hbad : ¬ U128.div (U128.mul (notionalResult new_size p) (U128.ofU64 s1.openFeeBps))
      (notionalResult new_size p) = U128.ofU64 s1.openFeeBps) :
    reachesErr openProgram 5 m .arithmeticOverflow := by
  have hbadF : (U128.div (U128.mul (notionalResult new_size p) (U128.ofU64 s1.openFeeBps))
      (notionalResult new_size p) = U128.ofU64 s1.openFeeBps) = False := eq_false hbad
  simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hne, hbadF, loc196, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_abort6 (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (margin_before new_size entry fee : UInt64)
    (notional : U128) (hpc : m.pc = 206) (hst : m.stack = [])
    (hloc : m.locals = loc206 size isLong longAcc shortAcc margin_before new_size entry fee notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hgt : ¬ fee < margin_before) :
    reachesErr openProgram 7 m (.moveAbort 6) := by
  have hgtF : decide (fee < margin_before) = false := decide_eq_false_iff_not.mpr hgt
  simp (config := { maxSteps := 500000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hgtF, loc206, olc2, decide_true,
    decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
    Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_margin_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (margin_before new_size entry fee : UInt64)
    (notional : U128) (hpc : m.pc = 206) (hst : m.stack = [])
    (hloc : m.locals = loc206 size isLong longAcc shortAcc margin_before new_size entry fee notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hgt : fee < margin_before) :
    runN openProgram 9 m =
      some { m with pc := 219, locals := loc219 size isLong longAcc shortAcc new_size entry fee (margin_before - fee) notional } := by
  have hgtT : decide (fee < margin_before) = true := decide_eq_true hgt
  have hnotlt : ¬ (margin_before < fee) := by
    intro h
    exact Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp h) (UInt64.lt_iff_toNat_lt.mp hgt)
  have hnotltF : (margin_before < fee) = False := eq_false hnotlt
  simp (config := { maxSteps := 500000 }) only [runN, openProgram, step, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, hgtT, hnotltF, loc206, loc219, olc2, decide_true,
    decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
    Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_leverage_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (notional : U128) (hpc : m.pc = 219) (hst : m.stack = [])
    (hloc : m.locals = loc219 size isLong longAcc shortAcc new_size entry fee margin notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hle : notional ≤ U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)) :
    runN openProgram 11 m =
      some { m with pc := 234, locals := loc234 size isLong longAcc shortAcc new_size entry fee margin } := by
  have hmul := u128_mul_ofU64_ok margin s1.maxLeverage
  by_cases hm0 : U128.ofU64 margin = 0
  · have hprod0 : U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage) = 0 := by
      rw [hm0]; exact U128.zero_mul _
    have hle' : notional ≤ 0 := by simpa [hprod0] using hle
    have hleT : decide (notional ≤ (0 : U128)) = true := decide_eq_true hle'
    simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hpc, hst, hloc, hmkt, hacct, hpres, hm0, hprod0, hleT, loc219, loc234, olc2, decide_true,
      decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      Nat.reduceAdd]
  · have hd : U128.div (U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)) (U128.ofU64 margin) = U128.ofU64 s1.maxLeverage := by
      rcases hmul with h | h
      · exact absurd h hm0
      · exact h
    have hleT : decide (notional ≤ U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)) = true :=
      decide_eq_true hle
    simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hpc, hst, hloc, hmkt, hacct, hpres, hm0, hd, hleT, loc219, loc234, olc2, decide_true,
      decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_leverage_abort12 (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (notional : U128) (hpc : m.pc = 219) (hst : m.stack = [])
    (hloc : m.locals = loc219 size isLong longAcc shortAcc new_size entry fee margin notional)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hgt : ¬ notional ≤ U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)) :
    reachesErr openProgram 13 m (.moveAbort 12) := by
  have hmul := u128_mul_ofU64_ok margin s1.maxLeverage
  by_cases hm0 : U128.ofU64 margin = 0
  · have hprod0 : U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage) = 0 := by
      rw [hm0]; exact U128.zero_mul _
    have hgt' : ¬ notional ≤ (0 : U128) := by simpa [hprod0] using hgt
    have hleF : decide (notional ≤ (0 : U128)) = false := decide_eq_false_iff_not.mpr hgt'
    simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hm0, hprod0, hleF, loc219, olc2,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
      ite_false, Nat.reduceAdd]
  · have hd : U128.div (U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)) (U128.ofU64 margin) = U128.ofU64 s1.maxLeverage := by
      rcases hmul with h | h
      · exact absurd h hm0
      · exact h
    have hleF : decide (notional ≤ U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)) = false :=
      decide_eq_false_iff_not.mpr hgt
    simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
      MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hm0, hd, hleF, loc219, olc2,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
      ite_false, Nat.reduceAdd]


/-! ## Fee branch, position size update, entry accumulator, and account writes -/

set_option linter.unusedSimpArgs false in
theorem open_fee_branch_zero (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (hpc : m.pc = 234) (hst : m.stack = [])
    (hloc : m.locals = loc234 size isLong longAcc shortAcc new_size entry fee margin)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hzero : fee = 0) :
    runN openProgram 4 m =
      some { m with pc := 246, locals := loc246 (.u64 fee) size isLong longAcc shortAcc margin new_size entry } := by
  have hgtF : decide ((0 : UInt64) < fee) = false := by rw [hzero]; rfl
  simp (config := { maxSteps := 500000 }) only [runN, openProgram, step, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, hgtF, loc234, loc246, olc2, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_vault_abort (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (hpc : m.pc = 234) (hst : m.stack = [])
    (hloc : m.locals = loc234 size isLong longAcc shortAcc new_size entry fee margin)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : (0 : UInt64) < fee) (hnotle : ¬ fee ≤ s1.vault) :
    reachesErr openProgram 9 m (.moveAbort 0x2000b) := by
  have hposT : decide ((0 : UInt64) < fee) = true := decide_eq_true hpos
  have hleF : (fee ≤ s1.vault) = False := eq_false hnotle
  simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hposT, hleF, loc234, loc246, olc2, decide_true, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_ins_overflow (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (hpc : m.pc = 234) (hst : m.stack = [])
    (hloc : m.locals = loc234 size isLong longAcc shortAcc new_size entry fee margin)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : (0 : UInt64) < fee) (hleVault : fee ≤ s1.vault)
    (hov : s1.insurance + fee < s1.insurance) :
    reachesErr openProgram 10 m .arithmeticOverflow := by
  have hposT : decide ((0 : UInt64) < fee) = true := decide_eq_true hpos
  have hleT : (fee ≤ s1.vault) = True := eq_true hleVault
  have hovT : (s1.insurance + fee < s1.insurance) = True := eq_true hov
  simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt,
    hacct, hpres, hposT, hleT, hovT, loc234, loc246, olc2, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_fee_branch_pos_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (hpc : m.pc = 234) (hst : m.stack = [])
    (hloc : m.locals = loc234 size isLong longAcc shortAcc new_size entry fee margin)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hpos : (0 : UInt64) < fee) (hleVault : fee ≤ s1.vault)
    (hnovIns : ¬ s1.insurance + fee < s1.insurance) :
    runN openProgram 12 m =
      some { m with pc := 246, locals := loc246 .uninit size isLong longAcc shortAcc margin new_size entry, mkt := { s1 with vault := s1.vault - fee, insurance := s1.insurance + fee } } := by
  have hposT : decide ((0 : UInt64) < fee) = true := decide_eq_true hpos
  have hleT : (fee ≤ s1.vault) = True := eq_true hleVault
  have hnovF : (s1.insurance + fee < s1.insurance) = False := eq_false hnovIns
  simp (config := { maxSteps := 1000000 }) only [runN, openProgram, step, MarketState.read,
    MarketState.balOf, MarketState.setBal, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, hposT, hleT,
    hnovF, loc234, loc246, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


set_option linter.unusedSimpArgs false in
theorem open_size_long_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (hpc : m.pc = 246) (hst : m.stack = [])
    (hloc : m.locals = loc246 l14 size isLong longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (ha : isLong = true) (hnov : ¬ s1.longSize + size < s1.longSize) :
    runN openProgram 11 m =
      some { m with pc := 265, locals := loc265 l14 isLong longAcc shortAcc margin new_size entry, mkt := { s1 with longSize := s1.longSize + size } } := by
  have hnovF : (s1.longSize + size < s1.longSize) = False := eq_false hnov
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
    MarketState.write, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hnovF, loc246, loc265, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_size_short_ok (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (hpc : m.pc = 246) (hst : m.stack = [])
    (hloc : m.locals = loc246 l14 size isLong longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (ha : isLong = false) (hnov : ¬ s1.shortSize + size < s1.shortSize) :
    runN openProgram 10 m =
      some { m with pc := 265, locals := loc265 l14 isLong longAcc shortAcc margin new_size entry, mkt := { s1 with shortSize := s1.shortSize + size } } := by
  have hnovF : (s1.shortSize + size < s1.shortSize) = False := eq_false hnov
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
    MarketState.write, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hnovF, loc246, loc265, olc2,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_size_long_overflow (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (hpc : m.pc = 246) (hst : m.stack = [])
    (hloc : m.locals = loc246 l14 size isLong longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (ha : isLong = true) (hov : s1.longSize + size < s1.longSize) :
    reachesErr openProgram 6 m .arithmeticOverflow := by
  have hovT : (s1.longSize + size < s1.longSize) = True := eq_true hov
  simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, MarketState.write, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hovT, loc246,
    loc265, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_size_short_overflow (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (hpc : m.pc = 246) (hst : m.stack = [])
    (hloc : m.locals = loc246 l14 size isLong longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (ha : isLong = false) (hov : s1.shortSize + size < s1.shortSize) :
    reachesErr openProgram 6 m .arithmeticOverflow := by
  have hovT : (s1.shortSize + size < s1.shortSize) = True := eq_true hov
  simp (config := { maxSteps := 800000 }) only [reachesErr, runN, openProgram, step,
    MarketState.read, MarketState.write, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, ha, hovT, loc246,
    loc265, olc2, decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_entry_acc_long (m : M) (a : AccountState) (s2 : MarketState)
    (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (hpc : m.pc = 265) (hst : m.stack = [])
    (hloc : m.locals = loc265 l14 (true) longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    runN openProgram 7 m =
      some { m with pc := 274, locals := loc274 true entry margin new_size longAcc l14 .uninit (.u128 shortAcc) } := by
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, loc265, loc274, olc2, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem open_entry_acc_short (m : M) (a : AccountState) (s2 : MarketState)
    (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (hpc : m.pc = 265) (hst : m.stack = [])
    (hloc : m.locals = loc265 l14 (false) longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    runN openProgram 6 m =
      some { m with pc := 274, locals := loc274 false entry margin new_size shortAcc l14 (.u128 longAcc) .uninit } := by
  simp (config := { maxSteps := 800000 }) only [runN, openProgram, step, MarketState.read,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hpc, hst, hloc, hmkt, hacct, hpres, loc265, loc274, olc2, decide_true, decide_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


set_option linter.unusedSimpArgs false in
theorem open_tail (m : M) (a : AccountState) (s2 : MarketState) (isLong : Bool)
    (entry margin new_size : UInt64) (entryAcc : U128) (l14 l15 l23 : Operand)
    (hpc : m.pc = 274) (hst : m.stack = [])
    (hloc : m.locals = loc274 isLong entry margin new_size entryAcc l14 l15 l23)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    ∃ m', runN openProgram 35 m = some m' ∧ m'.pc = 309 ∧ m'.stack = [] ∧ m'.mkt = s2 ∧
      m'.acct = opFinalAcct a new_size entry margin isLong entryAcc ∧ m'.acctPresent = true := by
  let w : M := { m with pc := 309, locals := locFinal l14 l15 l23, stack := [], mkt := s2, acct := opFinalAcct a new_size entry margin isLong entryAcc, acctPresent := true }
  refine ⟨w, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { maxSteps := 2000000 }) only [runN, openProgram, step, AccountState.read,
    AccountState.write, MarketState.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, hpc, hst, hloc, hmkt, hacct, hpres, w, loc274,
    locFinal, olc2, opFinalAcct, decide_true, decide_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]


/-! ## Run bounds and execution conversion -/

def OpenRun (B : Nat) (m : M) (res : Except Err (MarketState × AccountState)) : Prop :=
  match res with
  | .ok p =>
      let (mkt', a') := p
      ∃ (k : Nat) (m' : M), k ≤ B ∧ runN openProgram k m = some m' ∧
        m'.pc = 309 ∧ m'.stack = [] ∧ m'.mkt = mkt' ∧ m'.acct = a' ∧ m'.acctPresent = true
  | .error e => ∃ k : Nat, k ≤ B ∧ reachesErr openProgram k m e

def OpenExec (m : M) (res : Except Err (MarketState × AccountState)) : Prop :=
  match res with
  | .ok p =>
      let (mkt', a') := p
      ∃ m', exec openProgram 310 m = .ok m' ∧
        m'.pc = 309 ∧ m'.stack = [] ∧ m'.mkt = mkt' ∧ m'.acct = a'
  | .error e => exec openProgram 310 m = .err e

theorem openp_309 : openProgram[309]? = some .ret := by decide

set_option linter.unusedSimpArgs false in
theorem open_exec_ok_310 (k : Nat) (m m' : M)
    (h : runN openProgram k m = some m') (hk : k + 1 ≤ 310) (hpc : m'.pc = 309) :
    exec openProgram 310 m = .ok m' := by
  have hins : openProgram[m'.pc]? = some .ret := by rw [hpc]; exact openp_309
  have hdone : step openProgram m' = .done m' := by simp only [step, hins]
  exact runN_exec_ok k m m' m' h hdone 310 hk

set_option linter.unusedSimpArgs false in
theorem open_lift (res : Except Err (MarketState × AccountState))
    (k1 B Bout : Nat) (m m1 : M) (hB : B + k1 ≤ Bout)
    (h1 : runN openProgram k1 m = some m1) (h2 : OpenRun B m1 res) : OpenRun Bout m res := by
  cases res with
  | ok p =>
    rcases p with ⟨mkt', a'⟩
    simp only [OpenRun] at h2 ⊢
    rcases h2 with ⟨k, m', hk, hrun, hpc, hst, hmkt, hacct, hpres⟩
    refine ⟨k1 + k, m', by omega, ?_, hpc, hst, hmkt, hacct, hpres⟩
    exact runN_add k1 k m m1 m' h1 hrun
  | error e =>
    simp only [OpenRun] at h2 ⊢
    rcases h2 with ⟨k, hk, herr⟩
    exact ⟨k1 + k, by omega, reachesErr_runN_add h1 herr⟩

set_option linter.unusedSimpArgs false in
theorem open_run_to_exec (res : Except Err (MarketState × AccountState))
    (B : Nat) (m : M) (hB : B ≤ 309) (h : OpenRun B m res) : OpenExec m res := by
  cases res with
  | ok p =>
    rcases p with ⟨mkt', a'⟩
    simp only [OpenRun, OpenExec] at h ⊢
    rcases h with ⟨k, m', hk, hrun, hpc, hst, hmkt, hacct, hpres⟩
    exact ⟨m', open_exec_ok_310 k m m' hrun (by omega) hpc, hpc, hst, hmkt, hacct⟩
  | error e =>
    simp only [OpenRun, OpenExec] at h ⊢
    rcases h with ⟨k, hk, herr⟩
    exact reachesErr_exec herr 310 (by omega)

theorem u64_add_ne_zero_of_pos {a b : UInt64} (hpos : (0 : UInt64) < b)
    (hnov : ¬ a + b < a) : a + b ≠ 0 := by
  intro h0
  have hb0 : b ≠ 0 := u64_ne_zero_of_pos hpos
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha] at h0
    simp at h0
    exact hb0 h0
  apply hnov
  rw [h0]
  exact u64_pos_of_ne_zero ha0


/-! ## Layered run lemmas for the model tail -/

set_option linter.unusedSimpArgs false in
theorem open_tail_run (m : M) (a : AccountState) (s2 : MarketState) (size : UInt64)
    (l14 : Operand) (longAcc shortAcc : U128) (margin new_size entry : UInt64)
    (isLong : Bool) (hpc : m.pc = 246) (hst : m.stack = [])
    (hloc : m.locals = loc246 l14 size isLong longAcc shortAcc margin new_size entry)
    (hmkt : m.mkt = s2) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    OpenRun 53 m (opSizeTail s2 a size isLong new_size entry margin longAcc shortAcc) := by
  cases isLong with
  | true =>
    simp only [opSizeTail, ite_true]
    by_cases hov : s2.longSize + size < s2.longSize
    · rw [ite_eq_left hov]
      simp only [OpenRun]
      exact ⟨6, by omega, open_size_long_overflow m a s2 size true l14 longAcc shortAcc margin new_size entry hpc hst hloc hmkt hacct hpres rfl hov⟩
    · rw [ite_eq_right hov]
      let s3 : MarketState := { s2 with longSize := s2.longSize + size }
      let m1 : M := { m with pc := 265, locals := loc265 l14 true longAcc shortAcc margin new_size entry, mkt := s3 }
      have h1run : runN openProgram 11 m = some m1 := by
        have h := open_size_long_ok m a s2 size true l14 longAcc shortAcc margin new_size entry
          hpc hst hloc hmkt hacct hpres rfl hov
        simpa [m1, s3] using h
      let m2 : M := { m1 with pc := 274, locals := loc274 true entry margin new_size longAcc l14 .uninit (.u128 shortAcc) }
      have h2run : runN openProgram 7 m1 = some m2 := by
        have h := open_entry_acc_long m1 a s3 l14 longAcc shortAcc margin new_size entry
          rfl (by simpa [m1] using hst) rfl rfl (by simpa [m1] using hacct) (by simpa [m1] using hpres)
        simpa [m2] using h
      obtain ⟨m3, h35, hpc3, hst3, hmkt3, hacct3, hpres3⟩ :=
        open_tail m2 a s3 true entry margin new_size longAcc l14 .uninit (.u128 shortAcc)
          rfl (by simpa [m2] using hst) rfl rfl (by simpa [m2, m1] using hacct)
          (by simpa [m2, m1] using hpres)
      have h12 : runN openProgram (11 + 7) m = some m2 := by
        simpa using runN_add 11 7 m m1 m2 h1run h2run
      have h123 : runN openProgram 53 m = some m3 := by
        have h := runN_add (11 + 7) 35 m m2 m3 h12 h35
        have hsum : 11 + 7 + 35 = 53 := by omega
        simpa [hsum] using h
      simp only [OpenRun]
      refine ⟨53, m3, by omega, h123, hpc3, hst3, ?_, ?_, hpres3⟩
      · simpa [s3] using hmkt3
      · simpa [opFinalAcct] using hacct3
  | false =>
    simp only [opSizeTail, ite_false]
    by_cases hov : s2.shortSize + size < s2.shortSize
    · rw [ite_eq_left hov]
      simp only [OpenRun]
      exact ⟨6, by omega, open_size_short_overflow m a s2 size false l14 longAcc shortAcc margin new_size entry hpc hst hloc hmkt hacct hpres rfl hov⟩
    · rw [ite_eq_right hov]
      let s3 : MarketState := { s2 with shortSize := s2.shortSize + size }
      let m1 : M := { m with pc := 265, locals := loc265 l14 false longAcc shortAcc margin new_size entry, mkt := s3 }
      have h1run : runN openProgram 10 m = some m1 := by
        have h := open_size_short_ok m a s2 size false l14 longAcc shortAcc margin new_size entry
          hpc hst hloc hmkt hacct hpres rfl hov
        simpa [m1, s3] using h
      let m2 : M := { m1 with pc := 274, locals := loc274 false entry margin new_size shortAcc l14 (.u128 longAcc) .uninit }
      have h2run : runN openProgram 6 m1 = some m2 := by
        have h := open_entry_acc_short m1 a s3 l14 longAcc shortAcc margin new_size entry
          rfl (by simpa [m1] using hst) rfl rfl (by simpa [m1] using hacct) (by simpa [m1] using hpres)
        simpa [m2] using h
      obtain ⟨m3, h35, hpc3, hst3, hmkt3, hacct3, hpres3⟩ :=
        open_tail m2 a s3 false entry margin new_size shortAcc l14 (.u128 longAcc) .uninit
          rfl (by simpa [m2] using hst) rfl rfl (by simpa [m2, m1] using hacct)
          (by simpa [m2, m1] using hpres)
      have h12 : runN openProgram (10 + 6) m = some m2 := by
        simpa using runN_add 10 6 m m1 m2 h1run h2run
      have h123 : runN openProgram 51 m = some m3 := by
        have h := runN_add (10 + 6) 35 m m2 m3 h12 h35
        have hsum : 10 + 6 + 35 = 51 := by omega
        simpa [hsum] using h
      simp only [OpenRun]
      refine ⟨51, m3, by omega, h123, hpc3, hst3, ?_, ?_, hpres3⟩
      · simpa [s3] using hmkt3
      · simpa [opFinalAcct] using hacct3


set_option linter.unusedSimpArgs false in
theorem open_fee_branch_run (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry fee margin : UInt64)
    (hpc : m.pc = 234) (hst : m.stack = [])
    (hloc : m.locals = loc234 size isLong longAcc shortAcc new_size entry fee margin)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    OpenRun 65 m (opFeeBranch s1 a size isLong new_size entry margin fee longAcc shortAcc) := by
  simp only [opFeeBranch]
  by_cases hpos : (0 : UInt64) < fee
  · rw [ite_eq_left hpos]
    by_cases hle : fee ≤ s1.vault
    · rw [ite_eq_left hle]
      by_cases hov : s1.insurance + fee < s1.insurance
      · rw [ite_eq_left hov]
        simp only [OpenRun]
        exact ⟨10, by omega, open_fee_ins_overflow m a s1 size isLong longAcc shortAcc new_size entry fee margin
          hpc hst hloc hmkt hacct hpres hpos hle hov⟩
      · rw [ite_eq_right hov]
        let sF : MarketState := { s1 with vault := s1.vault - fee, insurance := s1.insurance + fee }
        let m1 : M := { m with pc := 246, locals := loc246 .uninit size isLong longAcc shortAcc margin new_size entry, mkt := sF }
        have hstep : runN openProgram 12 m = some m1 := by
          have h := open_fee_branch_pos_ok m a s1 size isLong longAcc shortAcc new_size entry fee margin
            hpc hst hloc hmkt hacct hpres hpos hle hov
          simpa [m1, sF] using h
        have htail := open_tail_run m1 a sF size .uninit longAcc shortAcc margin new_size entry isLong
          rfl (by simpa [m1] using hst) rfl rfl (by simpa [m1] using hacct) (by simpa [m1] using hpres)
        have hl := open_lift (opSizeTail sF a size isLong new_size entry margin longAcc shortAcc)
          12 53 65 m m1 (by omega) hstep htail
        simpa [sF] using hl
    · rw [ite_eq_right hle]
      simp only [OpenRun]
      exact ⟨9, by omega, open_fee_vault_abort m a s1 size isLong longAcc shortAcc new_size entry fee margin
        hpc hst hloc hmkt hacct hpres hpos hle⟩
  · rw [ite_eq_right hpos]
    have hfee0 : fee = 0 := u64_eq_zero_of_not_pos hpos
    let m1 : M := { m with pc := 246, locals := loc246 (.u64 fee) size isLong longAcc shortAcc margin new_size entry }
    have hstep : runN openProgram 4 m = some m1 := by
      have h := open_fee_branch_zero m a s1 size isLong longAcc shortAcc new_size entry fee margin
        hpc hst hloc hmkt hacct hpres hfee0
      simpa [m1] using h
    have htail := open_tail_run m1 a s1 size (.u64 fee) longAcc shortAcc margin new_size entry isLong
      rfl (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
      (by simpa [m1] using hpres)
    exact open_lift (opSizeTail s1 a size isLong new_size entry margin longAcc shortAcc)
      4 53 65 m m1 (by omega) hstep htail


set_option linter.unusedSimpArgs false in
theorem open_fee_guard_run (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry margin_before p : UInt64)
    (hpc : m.pc = 206) (hst : m.stack = [])
    (hloc : m.locals = loc206 size isLong longAcc shortAcc margin_before new_size entry (opFee s1 new_size p) (notionalResult new_size p))
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    OpenRun 85 m (opFeeGuard s1 a size isLong new_size p entry margin_before (opFee s1 new_size p) longAcc shortAcc) := by
  simp only [opFeeGuard]
  let fee : UInt64 := opFee s1 new_size p
  by_cases hgt : margin_before > fee
  · rw [ite_eq_left hgt]
    let margin : UInt64 := margin_before - fee
    let m1 : M := { m with pc := 219, locals := loc219 size isLong longAcc shortAcc new_size entry fee margin (notionalResult new_size p) }
    have hstep : runN openProgram 9 m = some m1 := by
      have h := open_fee_margin_ok m a s1 size isLong longAcc shortAcc margin_before new_size entry fee (notionalResult new_size p)
        hpc hst (by simpa [fee] using hloc) hmkt hacct hpres hgt
      simpa [m1, margin, fee] using h
    by_cases hle : notionalResult new_size p ≤ U128.mul (U128.ofU64 margin) (U128.ofU64 s1.maxLeverage)
    · rw [ite_eq_left hle]
      let m2 : M := { m1 with pc := 234, locals := loc234 size isLong longAcc shortAcc new_size entry fee margin }
      have hstep2 : runN openProgram 11 m1 = some m2 := by
        have h := open_leverage_ok m1 a s1 size isLong longAcc shortAcc new_size entry fee margin (notionalResult new_size p)
          rfl (by simpa [m1] using hst) (by simp [m1, loc219]) (by simpa [m1] using hmkt)
          (by simpa [m1] using hacct) (by simpa [m1] using hpres) hle
        simpa [m2] using h
      have hbranch := open_fee_branch_run m2 a s1 size isLong longAcc shortAcc new_size entry fee margin
        rfl (by simpa [m2, m1] using hst) (by simp [m2, loc234]) (by simpa [m2, m1] using hmkt)
        (by simpa [m2, m1] using hacct) (by simpa [m2, m1] using hpres)
      have hleRun := open_lift (opFeeBranch s1 a size isLong new_size entry margin fee longAcc shortAcc)
        11 65 76 m1 m2 (by omega) hstep2 hbranch
      exact open_lift (opFeeBranch s1 a size isLong new_size entry margin fee longAcc shortAcc)
        9 76 85 m m1 (by omega) hstep hleRun
    · rw [ite_eq_right hle]
      simp only [OpenRun]
      have herr := open_leverage_abort12 m1 a s1 size isLong longAcc shortAcc new_size entry fee margin (notionalResult new_size p)
        rfl (by simpa [m1] using hst) (by simp [m1, loc219]) (by simpa [m1] using hmkt)
        (by simpa [m1] using hacct) (by simpa [m1] using hpres) hle
      exact ⟨9 + 13, by omega, reachesErr_runN_add hstep herr⟩
  · rw [ite_eq_right hgt]
    simp only [OpenRun]
    have herr := open_fee_abort6 m a s1 size isLong longAcc shortAcc margin_before new_size entry fee (notionalResult new_size p)
      hpc hst (by simpa [fee] using hloc) hmkt hacct hpres hgt
    exact ⟨7, by omega, herr⟩


set_option linter.unusedSimpArgs false in
theorem open_fee_stage_run (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (longAcc shortAcc : U128) (new_size entry margin_before p : UInt64)
    (hpc : m.pc = 196) (hst : m.stack = [])
    (hloc : m.locals = loc196 size isLong longAcc shortAcc margin_before new_size entry (notionalResult new_size p))
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true) :
    OpenRun 95 m (opFeeStage s1 a size isLong new_size p entry margin_before longAcc shortAcc) := by
  simp only [opFeeStage]
  by_cases hgood : notionalResult new_size p = 0 ∨
      U128.div (U128.mul (notionalResult new_size p) (U128.ofU64 s1.openFeeBps))
        (notionalResult new_size p) = U128.ofU64 s1.openFeeBps
  · have hgoodB : opFeeOk s1 new_size p = true := by
      unfold opFeeOk; exact decide_eq_true hgood
    simp only [hgoodB, eq_self_iff_true, ite_true]
    let m1 : M := { m with pc := 206, locals := loc206 size isLong longAcc shortAcc margin_before new_size entry (opFee s1 new_size p) (notionalResult new_size p) }
    have hstep : runN openProgram 10 m = some m1 := by
      by_cases hzero : notionalResult new_size p = 0
      · have h := open_fee_calc_zero m a s1 size isLong p longAcc shortAcc margin_before new_size entry
          hpc hst hloc hmkt hacct hpres hzero
        simpa [m1] using h
      · have hdiv : U128.div (U128.mul (notionalResult new_size p) (U128.ofU64 s1.openFeeBps))
            (notionalResult new_size p) = U128.ofU64 s1.openFeeBps := by
          rcases hgood with h0 | hd
          · exact absurd h0 hzero
          · exact hd
        have h := open_fee_calc_ok m a s1 size isLong p longAcc shortAcc margin_before new_size entry
          hpc hst hloc hmkt hacct hpres hzero hdiv
        simpa [m1] using h
    have hguard := open_fee_guard_run m1 a s1 size isLong longAcc shortAcc new_size entry margin_before p
      rfl (by simpa [m1] using hst) (by simp [m1, loc206]) (by simpa [m1] using hmkt)
      (by simpa [m1] using hacct) (by simpa [m1] using hpres)
    exact open_lift (opFeeGuard s1 a size isLong new_size p entry margin_before (opFee s1 new_size p) longAcc shortAcc)
      10 85 95 m m1 (by omega) hstep hguard
  · have hgoodF : opFeeOk s1 new_size p = false := by
      unfold opFeeOk
      rw [decide_eq_false_iff_not]
      exact hgood
    simp only [hgoodF, Bool.false_eq_true, ite_false]
    simp only [OpenRun]
    have hne : notionalResult new_size p ≠ 0 := fun h => hgood (Or.inl h)
    have hbad : ¬ U128.div (U128.mul (notionalResult new_size p) (U128.ofU64 s1.openFeeBps))
        (notionalResult new_size p) = U128.ofU64 s1.openFeeBps := fun h => hgood (Or.inr h)
    have h := open_fee_calc_overflow m a s1 size isLong p longAcc shortAcc margin_before new_size entry
      hpc hst hloc hmkt hacct hpres hne hbad
    exact ⟨5, by omega, h⟩


set_option linter.unusedSimpArgs false in
theorem open_newsize_run (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (isLong : Bool) (margin_before p : UInt64)
    (hpc : m.pc = 144) (hst : m.stack = [])
    (hloc : m.locals = loc144 size isLong p s1.fundingLong s1.fundingShort margin_before)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsz : size ≠ 0) :
    OpenRun 140 m (opNewSize s1 a size isLong p margin_before s1.fundingLong s1.fundingShort) := by
  simp only [opNewSize]
  by_cases hov : a.size + size < a.size
  · rw [ite_eq_left hov]
    simp only [OpenRun]
    exact ⟨4, by omega, open_newsize_overflow m a s1 size isLong p margin_before
      hpc hst hloc hmkt hacct hpres hov⟩
  · rw [ite_eq_right hov]
    change OpenRun 140 m
      (if a.size + size ≤ s1.maxSize then
        match opEntryCalc a (a.size + size) p size with
        | .error e => Except.error e
        | .ok entry => opFeeStage s1 a size isLong (a.size + size) p entry margin_before s1.fundingLong s1.fundingShort
       else Except.error (Err.moveAbort 7))
    by_cases hle : a.size + size ≤ s1.maxSize
    · rw [ite_eq_left hle]
      let m1 : M := { m with pc := 161, locals := loc161 size isLong p s1.fundingLong s1.fundingShort margin_before (a.size + size) }
      have hstep : runN openProgram 13 m = some m1 := by
        have h := open_newsize_ok m a s1 size isLong p margin_before hpc hst hloc hmkt hacct hpres hov hle
        simpa [m1] using h
      by_cases hsize0 : a.size = 0
      · have hentry : opEntryCalc a (a.size + size) p size = .ok p := by
          simp [opEntryCalc, hsize0]
        rw [hentry]
        let m2 : M := { m1 with pc := 196, locals := loc196 size isLong s1.fundingLong s1.fundingShort margin_before (a.size + size) p (notionalResult (a.size + size) p) }
        have hstep2 : runN openProgram 15 m1 = some m2 := by
          have h := open_entry_zero m1 a s1 size isLong p s1.fundingLong s1.fundingShort margin_before (a.size + size)
            rfl (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
            (by simpa [m1] using hpres) hsize0
          simpa [m2] using h
        have hfee := open_fee_stage_run m2 a s1 size isLong s1.fundingLong s1.fundingShort (a.size + size) p margin_before p
          rfl (by simpa [m2] using hst) (by simp [m2, loc196]) (by simpa [m2, m1] using hmkt)
          (by simpa [m2, m1] using hacct) (by simpa [m2, m1] using hpres)
        have hlift1 := open_lift (opFeeStage s1 a size isLong (a.size + size) p p margin_before s1.fundingLong s1.fundingShort)
          15 95 110 m1 m2 (by omega) hstep2 hfee
        exact open_lift (opFeeStage s1 a size isLong (a.size + size) p p margin_before s1.fundingLong s1.fundingShort)
          13 110 140 m m1 (by omega) hstep hlift1
      · have hsizeNe : a.size ≠ 0 := hsize0
        by_cases hadd : U128.addOverflow (opEntryP1 a) (opEntryP2 size p) = true
        · have hcalcErr : opEntryCalc a (a.size + size) p size = .error .arithmeticOverflow := by
            simp [opEntryCalc, hsizeNe, hadd]
          rw [hcalcErr]
          simp only [OpenRun]
          have herr := open_entry_overflow m1 a s1 size isLong p s1.fundingLong s1.fundingShort margin_before (a.size + size)
            rfl (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
            (by simpa [m1] using hpres) hsizeNe hsz hadd
          exact ⟨13 + 20, by omega, reachesErr_runN_add hstep herr⟩
        · have haddF : U128.addOverflow (opEntryP1 a) (opEntryP2 size p) = false := by
            cases h : U128.addOverflow (opEntryP1 a) (opEntryP2 size p) with
            | false => rfl
            | true => exact absurd h hadd
          have hnewsz : a.size + size ≠ 0 := u64_add_ne_zero_of_pos (u64_pos_of_ne_zero hsz) hov
          have hnsNZ : U128.ofU64 (a.size + size) ≠ 0 := fun h =>
            hnewsz ((U128.ofU64_eq_zero_iff (a.size + size)).mp h)
          have hnsF : (U128.ofU64 (a.size + size) = 0) = False := eq_false hnsNZ
          have hcalcOk : opEntryCalc a (a.size + size) p size = .ok (opEntryVal a (a.size + size) p size) := by
            simp [opEntryCalc, hsizeNe, haddF, hnsF]
          rw [hcalcOk]
          let m2 : M := { m1 with pc := 196, locals := loc196 size isLong s1.fundingLong s1.fundingShort margin_before (a.size + size) (opEntryVal a (a.size + size) p size) (notionalResult (a.size + size) p) }
          have hstep2 : runN openProgram 32 m1 = some m2 := by
            have h := open_entry_nonzero_ok m1 a s1 size isLong p s1.fundingLong s1.fundingShort margin_before (a.size + size)
              rfl (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
              (by simpa [m1] using hpres) hsizeNe hsz hnewsz haddF
            simpa [m2] using h
          have hfee := open_fee_stage_run m2 a s1 size isLong s1.fundingLong s1.fundingShort (a.size + size) (opEntryVal a (a.size + size) p size) margin_before p
            rfl (by simpa [m2] using hst) (by simp [m2, loc196]) (by simpa [m2, m1] using hmkt)
            (by simpa [m2, m1] using hacct) (by simpa [m2, m1] using hpres)
          have hlift1 := open_lift (opFeeStage s1 a size isLong (a.size + size) p (opEntryVal a (a.size + size) p size) margin_before s1.fundingLong s1.fundingShort)
            32 95 127 m1 m2 (by omega) hstep2 hfee
          exact open_lift (opFeeStage s1 a size isLong (a.size + size) p (opEntryVal a (a.size + size) p size) margin_before s1.fundingLong s1.fundingShort)
            13 127 140 m m1 (by omega) hstep hlift1
    · rw [ite_eq_right hle]
      simp only [OpenRun]
      have herr := open_maxsize_abort7 m a s1 size isLong p margin_before
        hpc hst hloc hmkt hacct hpres hov hle
      exact ⟨15, by omega, herr⟩


set_option linter.unusedSimpArgs false in
theorem open_after_flip_run (m : M) (a : AccountState) (s1 : MarketState) (size : UInt64)
    (p : UInt64) (isLong : Bool)
    (hpc : m.pc = 99) (hst : m.stack = []) (hloc : m.locals = loc99 size isLong p)
    (hmkt : m.mkt = s1) (hacct : m.acct = a) (hpres : m.acctPresent = true)
    (hsz : size ≠ 0) :
    OpenRun 181 m (opAfterFlip s1 a size p isLong) := by
  cases ha : a.isLong with
  | true =>
    by_cases hsafe : fundingOwedSafe a.size s1.fundingLong a.fundingEntry
    · simp only [opAfterFlip, opOwed, opAccNow, ha, eq_self_iff_true, ite_true]
      rw [ite_eq_left hsafe]
      let owed : UInt64 := fundingOwedResult a.size s1.fundingLong a.fundingEntry
      by_cases hlt : owed < a.collateral
      · rw [ite_eq_left hlt]
        let m1 : M := { m with pc := 138, locals := loc138 size isLong p s1.fundingLong s1.fundingShort owed }
        have hstep : runN openProgram 33 m = some m1 := by
          have h := open_owed_ok_long m a s1 size isLong p hpc hst hloc hmkt hacct hpres ha hsafe (by simpa [owed] using hlt)
          simpa [m1, owed] using h
        let m2 : M := { m1 with pc := 144, locals := loc144 size isLong p s1.fundingLong s1.fundingShort (a.collateral - owed) }
        have hstep2 : runN openProgram 6 m1 = some m2 := by
          have h := open_margin_ok m1 a s1 size isLong p owed
            rfl (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
            (by simpa [m1] using hpres) hlt
          simpa [m2] using h
        have hnew := open_newsize_run m2 a s1 size isLong (a.collateral - owed) p
          rfl (by simpa [m2, m1] using hst) rfl (by simpa [m2, m1] using hmkt)
          (by simpa [m2, m1] using hacct) (by simpa [m2, m1] using hpres) hsz
        have hlift1 := open_lift (opNewSize s1 a size isLong p (a.collateral - owed) s1.fundingLong s1.fundingShort)
          6 140 146 m1 m2 (by omega) hstep2 hnew
        have htotal := open_lift (opNewSize s1 a size isLong p (a.collateral - owed) s1.fundingLong s1.fundingShort)
          33 146 179 m m1 (by omega) hstep hlift1
        exact open_lift (opNewSize s1 a size isLong p (a.collateral - owed) s1.fundingLong s1.fundingShort)
          0 179 181 m m (by omega) (by simp [runN]) htotal
      · rw [ite_eq_right hlt]
        simp only [OpenRun]
        exact ⟨35, by omega, open_owed_abort6_long m a s1 size isLong p hpc hst hloc hmkt hacct hpres ha hsafe hlt⟩
    · simp only [opAfterFlip, opOwed, opAccNow, ha, eq_self_iff_true, ite_true]
      rw [ite_eq_right hsafe]
      simp only [OpenRun]
      exact ⟨24, by omega, open_owed_overflow_long m a s1 size isLong p hpc hst hloc hmkt hacct hpres ha hsafe⟩
  | false =>
    by_cases hsafe : fundingOwedSafe a.size s1.fundingShort a.fundingEntry
    · simp only [opAfterFlip, opOwed, opAccNow, ha, Bool.false_eq_true, ite_false]
      rw [ite_eq_left hsafe]
      let owed : UInt64 := fundingOwedResult a.size s1.fundingShort a.fundingEntry
      by_cases hlt : owed < a.collateral
      · rw [ite_eq_left hlt]
        let m1 : M := { m with pc := 138, locals := loc138 size isLong p s1.fundingLong s1.fundingShort owed }
        have hstep : runN openProgram 32 m = some m1 := by
          have h := open_owed_ok_short m a s1 size isLong p hpc hst hloc hmkt hacct hpres ha hsafe (by simpa [owed] using hlt)
          simpa [m1, owed] using h
        let m2 : M := { m1 with pc := 144, locals := loc144 size isLong p s1.fundingLong s1.fundingShort (a.collateral - owed) }
        have hstep2 : runN openProgram 6 m1 = some m2 := by
          have h := open_margin_ok m1 a s1 size isLong p owed
            rfl (by simpa [m1] using hst) rfl (by simpa [m1] using hmkt) (by simpa [m1] using hacct)
            (by simpa [m1] using hpres) hlt
          simpa [m2] using h
        have hnew := open_newsize_run m2 a s1 size isLong (a.collateral - owed) p
          rfl (by simpa [m2, m1] using hst) rfl (by simpa [m2, m1] using hmkt)
          (by simpa [m2, m1] using hacct) (by simpa [m2, m1] using hpres) hsz
        have hlift1 := open_lift (opNewSize s1 a size isLong p (a.collateral - owed) s1.fundingLong s1.fundingShort)
          6 140 146 m1 m2 (by omega) hstep2 hnew
        have htotal := open_lift (opNewSize s1 a size isLong p (a.collateral - owed) s1.fundingLong s1.fundingShort)
          32 146 178 m m1 (by omega) hstep hlift1
        exact open_lift (opNewSize s1 a size isLong p (a.collateral - owed) s1.fundingLong s1.fundingShort)
          0 178 181 m m (by omega) (by simp [runN]) htotal
      · rw [ite_eq_right hlt]
        simp only [OpenRun]
        exact ⟨34, by omega, open_owed_abort6_short m a s1 size isLong p hpc hst hloc hmkt hacct hpres ha hsafe hlt⟩
    · simp only [opAfterFlip, opOwed, opAccNow, ha, Bool.false_eq_true, ite_false]
      rw [ite_eq_right hsafe]
      simp only [OpenRun]
      exact ⟨23, by omega, open_owed_overflow_short m a s1 size isLong p hpc hst hloc hmkt hacct hpres ha hsafe⟩


set_option linter.unusedSimpArgs false in
theorem open_exec (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool) :
    OpenExec (openInit s a present p ts ma now size isLong)
      (openModel s a present p ts ma now size isLong) := by
  by_cases hpaused : s.paused = true
  · have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 11) := by
      simp [openModel, hpaused]
    rw [hmod]
    simp only [OpenExec]
    exact reachesErr_exec (open_abort11 s a present p ts ma now size isLong hpaused) 310 (by omega)
  · have hpausedF : s.paused = false := by
      cases hs : s.paused with
      | false => rfl
      | true => exact absurd hs hpaused
    by_cases hzeroSize : size = 0
    · have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 1) := by
        simp [openModel, hpausedF, hzeroSize]
      rw [hmod]
      simp only [OpenExec]
      exact reachesErr_exec (open_abort1 s a present p ts ma now size isLong hpausedF hzeroSize) 310 (by omega)
    · have hsz : size ≠ 0 := hzeroSize
      by_cases hle : size ≤ s.maxSize
      · let m48 : M := { openInit s a present p ts ma now size isLong with pc := 48 }
        have hguards : runN openProgram 18 (openInit s a present p ts ma now size isLong) = some m48 := by
          have h := open_guards_ok s a present p ts ma now size isLong hpausedF hsz hle
          simpa [m48] using h
        by_cases hpzero : p = 0
        · have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 3) := by
            simp [openModel, hpausedF, hzeroSize, hle, hpzero]
          rw [hmod]
          simp only [OpenExec]
          have habort := open_price_abort3 m48 p ts ma now s size isLong rfl rfl rfl rfl rfl rfl hpzero
          exact reachesErr_exec (reachesErr_runN_add hguards habort) 310 (by omega)
        · by_cases hfr : ts ≤ now ∧ now - ts ≤ ma
          · cases hacc : accrueModel s p now with
            | error e =>
              have hmod : openModel s a present p ts ma now size isLong = .error e := by
                simp [openModel, hpausedF, hzeroSize, hle, hpzero, hfr, hacc]
              rw [hmod]
              simp only [OpenExec]
              have habort := open_accrue_err m48 p ts ma now s size isLong e rfl rfl rfl rfl rfl rfl hpzero hfr hacc
              exact reachesErr_exec (reachesErr_runN_add hguards habort) 310 (by omega)
            | ok s1 =>
              by_cases hpresentTrue : present = true
              · let m71 : M := { m48 with pc := 71, locals := loc71 size isLong p, stack := [], mkt := s1, acct := a, acctPresent := true }
                have hpresent : runN openProgram 19 m48 = some m71 := by
                  have h := open_present_ok m48 p ts ma now s s1 a size isLong
                    rfl rfl rfl rfl rfl rfl rfl hpzero hfr hacc (by simp [openInit, m48, hpresentTrue])
                  simpa [m71] using h
                have h48_71 : runN openProgram 37 (openInit s a present p ts ma now size isLong) = some m71 := by
                  simpa using runN_add 18 19 (openInit s a present p ts ma now size isLong) m48 m71 hguards hpresent
                by_cases hflip : a.size = 0 ∨ a.isLong = isLong
                · have hmod : openModel s a present p ts ma now size isLong = opAfterFlip s1 a size p isLong := by
                    simp [openModel, hpausedF, hzeroSize, hle, hpzero, hfr, hacc, hpresentTrue, hflip]
                  rw [hmod]
                  let m99 : M := { m71 with pc := 99, locals := loc99 size isLong p }
                  have hflipStep : ∃ kf : Nat, kf ≤ 21 ∧ runN openProgram kf m71 = some m99 := by
                    by_cases hsizez : a.size = 0
                    · refine ⟨18, by omega, ?_⟩
                      have h := open_flip_ok_zero m71 a s1 size isLong p rfl rfl rfl rfl rfl rfl hsizez
                      simpa [m99] using h
                    · have heq : a.isLong = isLong := hflip.resolve_left hsizez
                      refine ⟨21, by omega, ?_⟩
                      have h := open_flip_ok_nonzero m71 a s1 size isLong p rfl rfl rfl rfl rfl rfl hsizez heq
                      simpa [m99] using h
                  rcases hflipStep with ⟨kf, hkf, hflipRun⟩
                  have hpre : runN openProgram (37 + kf) (openInit s a present p ts ma now size isLong) = some m99 := by
                    have h := runN_add 37 kf (openInit s a present p ts ma now size isLong) m71 m99 h48_71 hflipRun
                    simpa using h
                  have hAF := open_after_flip_run m99 a s1 size p isLong rfl rfl rfl rfl rfl rfl hsz
                  have hl := open_lift (opAfterFlip s1 a size p isLong) (37 + kf) 181 309
                    (openInit s a present p ts ma now size isLong) m99 (by omega) hpre hAF
                  exact open_run_to_exec (opAfterFlip s1 a size p isLong) 309
                    (openInit s a present p ts ma now size isLong) (by omega) hl
                · have hsizeNe : a.size ≠ 0 := fun h => hflip (Or.inl h)
                  have hne : a.isLong ≠ isLong := fun h => hflip (Or.inr h)
                  have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 14) := by
                    simp [openModel, hpausedF, hzeroSize, hle, hpzero, hfr, hacc, hpresentTrue, hflip]
                  rw [hmod]
                  simp only [OpenExec]
                  have habort := open_flip_abort14 m71 a s1 size isLong p rfl rfl rfl rfl rfl rfl hsizeNe hne
                  exact reachesErr_exec (reachesErr_runN_add h48_71 habort) 310 (by omega)
              · have hpresentF : present = false := by cases present <;> simp_all
                have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 5) := by
                  simp [openModel, hpausedF, hzeroSize, hle, hpzero, hfr, hacc, hpresentF]
                rw [hmod]
                simp only [OpenExec]
                have habs := open_absent m48 p ts ma now s s1 a size isLong
                  rfl rfl rfl rfl rfl rfl rfl hpzero hfr hacc (by simp [openInit, m48, hpresentF])
                exact reachesErr_exec (reachesErr_runN_add hguards habs) 310 (by omega)
          · have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 2) := by
              simp [openModel, hpausedF, hzeroSize, hle, hpzero, hfr]
            rw [hmod]
            simp only [OpenExec]
            have habort := open_price_abort2 m48 p ts ma now s size isLong rfl rfl rfl rfl rfl rfl hpzero hfr
            exact reachesErr_exec (reachesErr_runN_add hguards habort) 310 (by omega)
      · have hmod : openModel s a present p ts ma now size isLong = .error (.moveAbort 7) := by
          simp [openModel, hpausedF, hzeroSize, hle]
        rw [hmod]
        simp only [OpenExec]
        exact reachesErr_exec (open_abort7_1 s a present p ts ma now size isLong hpausedF hsz hle) 310 (by omega)

end Spec
