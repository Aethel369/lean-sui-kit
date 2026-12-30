import Spec.MarketModule
import Spec.PerpsDecode
import Spec.MarketRuntime
import Spec.Withdraw

/-!
# Layer 6: `perps::market` module composition

Aggregates the module-level composition artifacts:

* `Spec.MarketModule`: inventory of every `perps::market` entry point, their
  program literals and lengths, and `market_module_refines` bundling the
  end-to-end refinement theorems.
* `Spec.PerpsDecode`: decoder from the compiled `market.mv` bytecode to
  `Spec.Ins`, with `checkMarketPrograms` comparing the real module bodies with
  the `Spec` literals (38 full bodies plus `withdraw` by its six tramo slices).
* `Spec.MarketRuntime`: runtime coverage connecting every local call arm to
  `Spec.CallFrames`, every Sui framework arm to `Spec.Framework`, and every
  instruction occurring in the market programs to those sets.
-/
