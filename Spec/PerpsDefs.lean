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

end Spec
