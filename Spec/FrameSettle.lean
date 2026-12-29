import Spec.SettleClose

/-!
# Layer 4: call frame for `settle_close`

The summary arm `Ins.callSettleClose` is refined by running the actual 246-instruction
`settleCloseProgram` from `scEntry s a true price`: on `.ok (mkt', pay)` the callee returns
stack `[.coin pay]` at `pc = 245` with market `mkt'` and zeroed account `settleCloseAcct a`;
on `.error e` it aborts with `e`.
-/

namespace Spec
open Kit

theorem frame_callSettleClose (s : MarketState) (a : AccountState) (price : UInt64) :
    match settleCloseModel s a price with
    | .ok (mkt', pay) =>
        ∃ r, exec settleCloseProgram 246 (scEntry s a true price) = .ok r ∧
          r.pc = 245 ∧ r.stack = [.coin pay] ∧ r.mkt = mkt' ∧ r.acct = settleCloseAcct a
    | .error e => exec settleCloseProgram 246 (scEntry s a true price) = .err e := by
  have h := settleClose_exec s a price
  unfold ExecOutcome at h
  cases hm : settleCloseModel s a price with
  | ok pair =>
    rcases pair with ⟨mkt', pay⟩
    rw [hm] at h
    exact h
  | error e =>
    rw [hm] at h
    exact h

end Spec
