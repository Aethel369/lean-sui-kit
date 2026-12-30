import Spec.MarketModule
import Spec.Withdraw

/-!
# Layer 6: full module bundle for `perps::market` including `withdraw`

`Spec.MarketModule` records only the six `withdraw` tramo names in
`withdraw_tramos`, because `Spec.Withdraw` imports `Spec.MarketModule` to reuse
`withdrawProgram`.  `Spec.Withdraw` now proves the end-to-end `withdraw_exec`
theorem over that same 172-instruction literal.

This file extends `Spec.MarketModuleRefines` with the end-to-end `withdraw_exec`
field.  It does not re-prove any instruction: every inherited field is taken
from `market_module_refines`, and the new field is filled by the existing
`withdraw_exec` theorem.
-/

namespace Spec
open Kit

/-- `MarketModuleRefines` plus the end-to-end `withdraw_exec` theorem. -/
structure MarketModuleRefinesFull extends MarketModuleRefines where
  /-- End-to-end refinement of `withdraw` (`withdrawProgram`, fuel 200). -/
  withdraw_exec : ∀ (s : MarketState) (a : AccountState) (present : Bool)
      (p ts ma now amount : UInt64),
    match withdrawModel s a present p ts ma now amount with
    | .ok (s', a') =>
        ∃ m, exec withdrawProgram 200 (withdrawInit s a present p ts ma now amount) = .ok m ∧
          m.pc = 171 ∧ m.stack = [.coin amount] ∧ m.mkt = s' ∧ m.acct = a' ∧
          m.acctPresent = true
    | .error e =>
        exec withdrawProgram 200 (withdrawInit s a present p ts ma now amount) = .err e

/-- Full witness: every `perps::market` entry including `withdraw` end-to-end. -/
def market_module_refines_full : MarketModuleRefinesFull where
  toMarketModuleRefines := market_module_refines
  withdraw_exec := withdraw_exec

/-- The full module bundle contains the end-to-end `withdraw_exec` theorem. -/
theorem market_module_refines_with_withdraw :
    market_module_refines_full.withdraw_exec = withdraw_exec :=
  rfl

/-- The full module bundle contains the end-to-end `withdraw_exec` theorem. -/
theorem market_module_withdraw_included :
    ∃ b : MarketModuleRefinesFull, b.withdraw_exec = withdraw_exec :=
  ⟨market_module_refines_full, rfl⟩

end Spec
