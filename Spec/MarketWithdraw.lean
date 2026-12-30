import Spec.MarketModule
import Spec.Withdraw

/-!
# Layer 6: full module bundle for `perps::market` including `withdraw`

`Spec.MarketModuleRefines` already carries the end-to-end `withdraw_exec` field
over the 172-instruction `withdrawProgram` literal (`Spec/Withdraw.lean`).
`MarketModuleRefinesFull` is kept as the compatibility name for that full
bundle; it is an abbreviation of `MarketModuleRefines`, and this file only
re-exports the witness and the `withdraw_exec` membership theorems.
-/

namespace Spec
open Kit

/-- Compatibility name: the full module bundle already includes `withdraw_exec`. -/
abbrev MarketModuleRefinesFull := MarketModuleRefines

/-- Full witness: every `perps::market` entry including `withdraw` end-to-end. -/
theorem market_module_refines_full : MarketModuleRefinesFull := market_module_refines

/-- The full module bundle contains the end-to-end `withdraw_exec` theorem. -/
theorem market_module_refines_with_withdraw :
    market_module_refines_full.withdraw_exec = withdraw_exec :=
  rfl

/-- The full module bundle contains the end-to-end `withdraw_exec` theorem. -/
theorem market_module_withdraw_included :
    ∃ b : MarketModuleRefinesFull, b.withdraw_exec = withdraw_exec :=
  ⟨market_module_refines_full, rfl⟩

end Spec
