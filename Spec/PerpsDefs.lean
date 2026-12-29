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


end Spec
