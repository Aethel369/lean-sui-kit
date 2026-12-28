import Spec.U128

/-!
# The pure functions of `perps::market`: the models the bytecode proofs speak about

`pnlCore`/`pnlResult` (from `pnl_of`) live here so that the machine can model `Call pnl_of` (instruction `callPnl`)
by the function `pnl_of` was proved to compute (`pnl_exec`).
-/

namespace Spec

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

end Spec
