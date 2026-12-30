import Spec.MarketModule
import Spec.PerpsDecode
import Spec.MarketRuntime
import Spec.Withdraw
import Spec.FrameAccrueTerm
import Spec.FrameGeneral
import Spec.MarketWithdraw
import Spec.FrameExec
import Spec.FrameSide

/-!
# Layer 6: `perps::market` module composition

Aggregates the module-level composition artifacts:

* `Spec.MarketModule`: inventory of every `perps::market` entry point, their
  program literals and lengths, and `market_module_refines` bundling the
  end-to-end refinement theorems.
* `Spec.PerpsDecode`: decoder from the compiled `market.mv` bytecode to
  `Spec.Ins`, with `checkMarketPrograms` comparing the real module bodies with
  the `Spec` literals (39 full bodies, including `withdraw` in full against the
  172-instruction `withdrawProgram` of `Spec.MarketModule`).
* `Spec.MarketRuntime`: runtime coverage connecting every local call arm to
  `Spec.CallFrames`, every Sui framework arm to `Spec.Framework`, and every
  instruction occurring in the market programs to those sets.
-/
