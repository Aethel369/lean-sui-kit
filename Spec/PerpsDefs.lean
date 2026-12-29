import Kit
import Spec.U128

/-!
# The pure functions of `perps::market`: the models the bytecode proofs speak about

`pnlCore`/`pnlResult` (from `pnl_of`) live here so that the machine can model `Call pnl_of` (instruction `callPnl`)
by the function `pnl_of` was proved to compute (`pnl_exec`).
-/

namespace Spec

open Kit

structure MarketState where
  longSize : UInt64 := 0
  shortSize : UInt64 := 0
  fundingBps : UInt64 := 0
  lastFundingMs : UInt64 := 0
  fundingLong : U128 := 0
  fundingShort : U128 := 0
  /-- The `SUI` balance of `Market.vault` (field 7) and `Market.liquidity` (field 8); `Market.accounts` is field 6. -/
  vault : UInt64 := 0
  liquidity : UInt64 := 0
  /-- `Market.open_fee_bps` (field 9). -/
  openFeeBps : UInt64 := 0
  /-- `Market.insurance` (field 10). -/
  insurance : UInt64 := 0
  /-- `Market.max_leverage` (field 11). -/
  maxLeverage : UInt64 := 0
  /-- `Market.lp_supply` (Spec field 12). -/
  lpSupply : UInt64 := 0
  /-- `Market.mmr_bps` (Spec field 13). -/
  mmrBps : UInt64 := 0
  /-- `Market.max_size` (Spec field 14). -/
  maxSize : UInt64 := 0
  /-- `Market.paused` (Spec field 15). -/
  paused : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The amount of a `Balance<SUI>` field of `Market` (7 vault, 8 liquidity). -/
def MarketState.balOf (s : MarketState) : Nat → Option UInt64
  | 7 => some s.vault
  | 8 => some s.liquidity
  | 10 => some s.insurance
  | _ => none

/-- Set a `Balance<SUI>` field of `Market` to a new amount. -/
def MarketState.setBal (s : MarketState) : Nat → UInt64 → Option MarketState
  | 7, v => some { s with vault := v }
  | 8, v => some { s with liquidity := v }
  | 10, v => some { s with insurance := v }
  | _, _ => none


structure AccountState where
  size : UInt64 := 0
  isLong : Bool := true
  entryPrice : UInt64 := 0
  fundingEntry : U128 := 0
  collateral : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited



/-- `size * d / 1000000` in 128-bit arithmetic, back to `u64`. -/
def pnlCore (size d : UInt64) : UInt64 :=
  (U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 d)) (U128.ofNat 1000000)).toU64

/-- The value `pnl_of` returns: 0 unless the price moved in the position's favour and the size is not 0. -/
def pnlResult (size entry mark : UInt64) (isLong : Bool) : UInt64 :=
  match isLong with
  | true => if mark ≤ entry ∨ size = 0 then 0 else pnlCore size (mark - entry)
  | false => if entry ≤ mark ∨ size = 0 then 0 else pnlCore size (entry - mark)

/-- `funding_rate_bps`: `funding_bps * |long - short| / (long + short)`, 0 when both sides are 0. -/
def fundingRateTotal (long short : UInt64) : U128 := U128.add (U128.ofU64 long) (U128.ofU64 short)

def fundingRateSkew (long short : UInt64) : UInt64 := if short < long then long - short else short - long

def fundingRateRatio (long short fb : UInt64) : UInt64 :=
  (U128.div (U128.mul (U128.ofU64 fb) (U128.ofU64 (fundingRateSkew long short)))
    (fundingRateTotal long short)).toU64

def fundingRateResult (long short fb : UInt64) : UInt64 :=
  if fundingRateTotal long short = 0 then 0 else fundingRateRatio long short fb


/-- `funding_delta(price, rate_bps, elapsed) : u128`: `price * rate * elapsed / (10000 * 3600000)`. -/
def fundingDeltaResult (price rate elapsed : UInt64) : U128 :=
  U128.div (U128.mul (U128.mul (U128.ofU64 price) (U128.ofU64 rate)) (U128.ofU64 elapsed))
    (U128.mul (U128.ofNat 10000) (U128.ofNat 3600000))

/-- `funding_owed_of(size, acc_now, entry) : u64`: the funding accumulated since the position's entry. -/
def fundingOwedCore (size : UInt64) (acc entry : U128) : U128 :=
  U128.div (U128.mul (U128.ofU64 size) (U128.sub acc entry)) (U128.ofNat 1000000)

def fundingOwedResult (size : UInt64) (acc entry : U128) : UInt64 :=
  if acc ≤ entry ∨ size = 0 then 0
  else if U128.ofNat 18446744073709551615 < fundingOwedCore size acc entry then
    (U128.ofNat 18446744073709551615).toU64
  else (fundingOwedCore size acc entry).toU64


/-- `notional_of(size, price) : u128`: `size * price / 1000000`. -/
def notionalResult (size price : UInt64) : U128 :=
  U128.div (U128.mul (U128.ofU64 size) (U128.ofU64 price)) (U128.ofNat 1000000)

def accrueElapsed (s : MarketState) (now : UInt64) : UInt64 :=
  if s.lastFundingMs < now then now - s.lastFundingMs else 0

def accrueTotal (s : MarketState) : U128 :=
  U128.add (U128.ofU64 s.longSize) (U128.ofU64 s.shortSize)

def accrueDelta (s : MarketState) (price now : UInt64) : U128 :=
  fundingDeltaResult price (fundingRateResult s.longSize s.shortSize s.fundingBps) (accrueElapsed s now)

def accrueStep (s : MarketState) (price now : UInt64) : Except Err MarketState :=
  if s.shortSize < s.longSize then
    if U128.addOverflow s.fundingLong (accrueDelta s price now) then .error .arithmeticOverflow
    else .ok { s with fundingLong := U128.add s.fundingLong (accrueDelta s price now), lastFundingMs := now }
  else if s.longSize < s.shortSize then
    if U128.addOverflow s.fundingShort (accrueDelta s price now) then .error .arithmeticOverflow
    else .ok { s with fundingShort := U128.add s.fundingShort (accrueDelta s price now), lastFundingMs := now }
  else .ok { s with lastFundingMs := now }

/-- The state `accrue` leaves: nothing if no time passed, else the funding accumulator of the crowded side grows
and `last_funding_ms` becomes `now` (an overflowing `u128` accumulator aborts as in the VM). -/
def accrueModel (s : MarketState) (price now : UInt64) : Except Err MarketState :=
  if 0 < accrueElapsed s now then
    if 0 < accrueTotal s then accrueStep s price now
    else .ok { s with lastFundingMs := now }
  else .ok s


/-- `acc_now`: the funding accumulator of the account's side. -/
def settleAccNow (s : MarketState) (a : AccountState) : U128 :=
  if a.isLong then s.fundingLong else s.fundingShort

def settleCloseModelTail (s : MarketState) (a : AccountState) (feeEff settle1 : UInt64) :
    Except Err (MarketState × UInt64) :=
  if s.insurance + feeEff < s.insurance then .error .arithmeticOverflow
  else
    let s2 : MarketState := if feeEff = 0 then s else { s with insurance := s.insurance + feeEff }
    let settle2 : UInt64 := settle1 - feeEff
    if a.isLong then
      if s2.longSize < a.size then .error .arithmeticOverflow
      else .ok ({ s2 with longSize := s2.longSize - a.size }, settle2)
    else
      if s2.shortSize < a.size then .error .arithmeticOverflow
      else .ok ({ s2 with shortSize := s2.shortSize - a.size }, settle2)

def settleCloseModelAfterPay (s : MarketState) (a : AccountState) (_owed _loss fee settle pay : UInt64) :
    Except Err (MarketState × UInt64) :=
  if s.liquidity + pay < s.liquidity then .error .arithmeticOverflow
  else
    let s1 : MarketState := if pay = 0 then s else { s with liquidity := s.liquidity + pay }
    let settle1 : UInt64 := settle - pay
    let feeEff : UInt64 := if settle1 < fee then settle1 else fee
    settleCloseModelTail s1 a feeEff settle1

def settleCloseModelMid (s : MarketState) (a : AccountState) (owed loss fee settle : UInt64) :
    Except Err (MarketState × UInt64) :=
  let debit : U128 := U128.add (U128.ofU64 loss) (U128.ofU64 owed)
  let pay : UInt64 := if U128.ofU64 settle < debit then settle else debit.toU64
  settleCloseModelAfterPay s a owed loss fee settle pay

def settleCloseModelAfterSize (s : MarketState) (a : AccountState) (price : UInt64) :
    Except Err (MarketState × UInt64) :=
  let accNow := settleAccNow s a
  let owed := fundingOwedResult a.size accNow a.fundingEntry
  let gain := pnlResult a.size a.entryPrice price a.isLong
  let loss := pnlResult a.size price a.entryPrice a.isLong
  let notl := notionalResult a.size price
  let prod := U128.mul notl (U128.ofU64 s.openFeeBps)
  if notl ≠ 0 ∧ U128.div prod notl ≠ U128.ofU64 s.openFeeBps then .error .arithmeticOverflow
  else
    let fee := (U128.div prod (U128.ofNat 10000)).toU64
    if s.vault < a.collateral then .error (.moveAbort 0x2000b)
    else
      let s1 : MarketState := { s with vault := s.vault - a.collateral }
      if gain = 0 then settleCloseModelMid s1 a owed loss fee a.collateral
      else if s1.liquidity < gain then .error (.moveAbort 8)
      else if a.collateral + gain < a.collateral then .error .arithmeticOverflow
      else settleCloseModelMid { s1 with liquidity := s1.liquidity - gain } a owed loss fee
        (a.collateral + gain)

def settleCloseModel (s : MarketState) (a : AccountState) (price : UInt64) :
    Except Err (MarketState × UInt64) :=
  if a.size = 0 then .error (.moveAbort 13) else settleCloseModelAfterSize s a price

def settleCloseAcct (a : AccountState) : AccountState :=
  { a with size := 0, entryPrice := 0, collateral := 0, fundingEntry := 0 }

/-- The value `equity_of` returns: `collateral + gain - loss - funding`, floored at 0. -/
def equityModel (coll size entry price owed : UInt64) (isLong : Bool) : UInt64 :=
  if U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong))
      ≤ U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed) then 0
  else (U128.sub (U128.add (U128.ofU64 coll) (U128.ofU64 (pnlResult size entry price isLong)))
        (U128.add (U128.ofU64 (pnlResult size price entry isLong)) (U128.ofU64 owed))).toU64

end Spec
