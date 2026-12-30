import Spec.Open
import Spec.Liquidate
import Spec.SettleClose
import Spec.RemoveLiquidity
import Spec.NewMarket
import Spec.AddLiquidity
import Spec.Deposit
import Spec.Perps
import Spec.Small
import Spec.CallFrames
import Spec.Framework

/-!
# Layer 6: module-level composition for `perps::market`

This file only bundles the existing per-entry refinement theorems.  It does
not add assumptions or re-prove any bytecode instruction: each field of
`Spec.MarketModuleRefines` is filled by the already-proved end-to-end
`*_exec` theorem of its module.

`withdraw` is refined by six proved tramos in `Spec.Perps` (there is no single
`withdraw_exec` theorem).  For that reason `MarketModuleRefines` records its
tramo theorem names in `withdraw_tramos`, and `withdrawProgram` is the
172-instruction literal reconstructed from those tramo prefixes/suffixes for
the module inventory.  No end-to-end `withdraw_exec` is claimed.

`MarketModule.framework_covered` and `MarketModule.call_frames_covered` list
the layer-4/layer-5 theorem names this module depends on for provenance.
-/

namespace Spec
open Kit

/-- The public `perps::market` entry points, refined pure helpers, and views. -/
inductive MarketEntry where
  | new_market
  | «open»
  | close
  | settle_close
  | liquidate
  | deposit
  | withdraw
  | add_liquidity
  | remove_liquidity
  | poke
  | set_paused
  | set_price
  | new_feed
  | notional
  | funding_delta
  | funding_owed
  | pnl
  | funding_rate
  | equity
  | price_checked
  | accrue
  | market_view (k : Nat)
  | feed_view (k : Nat)
  | acct_view (k : Nat)
  | bal_view (k : Nat)
  | share_view (k : Nat)
  | has_account
  | account_of
  deriving Repr, DecidableEq

/-- Move source name of each entry point/helper/view. -/
def MarketEntry.name : MarketEntry → String
  | .new_market => "new_market"
  | .«open» => "open"
  | .close => "close"
  | .settle_close => "settle_close"
  | .liquidate => "liquidate"
  | .deposit => "deposit"
  | .withdraw => "withdraw"
  | .add_liquidity => "add_liquidity"
  | .remove_liquidity => "remove_liquidity"
  | .poke => "poke"
  | .set_paused => "set_paused"
  | .set_price => "set_price"
  | .new_feed => "new_feed"
  | .notional => "notional_of"
  | .funding_delta => "funding_delta"
  | .funding_owed => "funding_owed_of"
  | .pnl => "pnl_of"
  | .funding_rate => "funding_rate_bps"
  | .equity => "equity_of"
  | .price_checked => "price_checked"
  | .accrue => "accrue"
  | .market_view k => s!"market_view[{k}]"
  | .feed_view k => s!"feed_view[{k}]"
  | .acct_view k => s!"acct_view[{k}]"
  | .bal_view k => s!"bal_view[{k}]"
  | .share_view k => s!"share_view[{k}]"
  | .has_account => "has_account"
  | .account_of => "account_of"

/-- Full `withdraw` literal (172 instructions), reconstructed from the six proved tramo literals.
The tramo files use `.ret` padding outside the tramo range; this drops the padding and keeps the
actual instructions at indices 0–171. -/
def withdrawProgram : List Ins :=
  withdrawGuardProgram.take 15 ++
  (withdrawGateProgram.drop 15).take 25 ++
  (withdrawLedgerProgram.drop 40).take 58 ++
  (withdrawAbort6Program.drop 98).take 6 ++
  (withdrawKeptProgram.drop 104).take 31 ++
  withdrawPayProgram.drop 135

/-- The actual bytecode literal refined for each entry point/helper/view. -/
def MarketEntry.program : MarketEntry → List Ins
  | .new_market => newMarketProgram
  | .«open» => openProgram
  | .close => closeProgram
  | .settle_close => settleCloseProgram
  | .liquidate => liquidateProgram
  | .deposit => depositProgram
  | .withdraw => withdrawProgram
  | .add_liquidity => addLiquidityProgram
  | .remove_liquidity => removeLiquidityProgram
  | .poke => pokeProgram
  | .set_paused => setPausedProgram
  | .set_price => setPriceProgram
  | .new_feed => newFeedProgram
  | .notional => notionalProgram
  | .funding_delta => fundingDeltaProgram
  | .funding_owed => fundingOwedProgram
  | .pnl => pnlProgram
  | .funding_rate => fundingRateProgram
  | .equity => equityProgram
  | .price_checked => priceCheckedProgram
  | .accrue => accrueProgram
  | .market_view k => marketReadProgram k
  | .feed_view k => feedReadProgram k
  | .acct_view k => acctReadProgram k
  | .bal_view k => balViewProgram k
  | .share_view k => shareReadProgram k
  | .has_account => hasAccountProgram
  | .account_of => accountOfProgram

set_option maxRecDepth 10000 in
/-- Exact instruction count of every refined program. -/
theorem MarketEntry.program_length (e : MarketEntry) :
    (MarketEntry.program e).length =
      (match e with
       | .new_market => 99
       | .«open» => 310
       | .close => 17
       | .settle_close => 246
       | .liquidate => 290
       | .deposit => 61
       | .withdraw => 172
       | .add_liquidity => 84
       | .remove_liquidity => 95
       | .poke => 10
       | .set_paused => 17
       | .set_price => 44
       | .new_feed => 44
       | .notional => 8
       | .funding_delta => 13
       | .funding_owed => 40
       | .pnl => 44
       | .funding_rate => 39
       | .equity => 38
       | .price_checked => 46
       | .accrue => 90
       | .market_view _ => 4
       | .feed_view _ => 4
       | .acct_view _ => 4
       | .bal_view _ => 4
       | .share_view _ => 4
       | .has_account => 5
       | .account_of => 6) := by
  cases e <;> first
    | decide
    | simp [MarketEntry.program, marketReadProgram, feedReadProgram, acctReadProgram,
        balViewProgram, shareReadProgram]

/-- End-to-end entry theorems available for `perps::market`. -/
structure MarketModuleRefines where
  new_market_exec : ∀ (mmr openFee maxLev maxSize funding now : UInt64),
    match newMarketModel mmr openFee maxLev maxSize funding now with
    | .ok s' =>
        ∃ m, exec newMarketProgram 130 (newMarketInit mmr openFee maxLev maxSize funding now) = .ok m ∧
          m.pc = 98 ∧ m.stack = [] ∧ m.mkt = s'
    | .error e => exec newMarketProgram 130 (newMarketInit mmr openFee maxLev maxSize funding now) = .err e
  open_exec : ∀ (s : MarketState) (a : AccountState) (present : Bool)
      (p ts ma now size : UInt64) (isLong : Bool),
    OpenExec (openInit s a present p ts ma now size isLong)
      (openModel s a present p ts ma now size isLong)
  close_exec : ∀ (s s' : MarketState) (a : AccountState) (p ts ma now : UInt64)
      (_hp : p ≠ 0) (_hts : ts ≤ now) (_hage : now - ts ≤ ma)
      (_hacc : accrueModel s p now = .ok s'),
    match settleCloseModel s' a p with
    | .ok (mkt', pay) =>
        match exec closeProgram 30 (closeInit s a p ts ma now) with
        | .ok m => m.pc = 16 ∧ m.stack = [.coin pay] ∧ m.mkt = mkt' ∧
            m.acct = settleCloseAcct a ∧
            m.locals[0]? = some .uninit ∧ m.locals[1]? = some .uninit ∧ m.locals[2]? = some .uninit ∧
            m.locals[3]? = some .uninit ∧ m.locals[4]? = some .uninit
        | .err _ => False
    | .error e => exec closeProgram 30 (closeInit s a p ts ma now) = .err e
  settleClose_exec : ∀ (s : MarketState) (a : AccountState) (price : UInt64),
    ExecOutcome a (scEntry s a true price) (settleCloseModel s a price)
  liquidate_exec : ∀ (s : MarketState) (a : AccountState) (present : Bool)
      (p ts ma now : UInt64)
      (_hmulMMR : ∀ s1, accrueModel s p now = .ok s1 →
        notionalResult a.size p = 0 ∨
          U128.div (U128.mul (notionalResult a.size p) (U128.ofU64 s1.mmrBps))
            (notionalResult a.size p) = U128.ofU64 s1.mmrBps)
      (_hmul100 : notionalResult a.size p = 0 ∨
        U128.div (U128.mul (notionalResult a.size p) (U128.ofU64 100))
          (notionalResult a.size p) = U128.ofU64 100),
    LiqExec (liquidateInit s a present p ts ma now)
      (liquidateModel s a present p ts ma now)
  deposit_exec : ∀ (s : MarketState) (a : AccountState) (present : Bool) (amount : UInt64),
    match depositModel s a present amount with
    | .ok (s', a') =>
        ∃ m, exec depositProgram 80 (depositInit s a present amount) = .ok m ∧
          m.pc = 60 ∧ m.stack = [] ∧ m.mkt = s' ∧ m.acct = a' ∧ m.acctPresent = true
    | .error e => exec depositProgram 80 (depositInit s a present amount) = .err e
  withdraw_tramos : List Lean.Name
  add_liquidity_exec : ∀ (s : MarketState) (amount : UInt64),
    match addLiquidityModel s amount with
    | .ok (s', sh) =>
        ∃ m, exec addLiquidityProgram 110 (addLiquidityInit s amount) = .ok m ∧
          m.pc = 83 ∧ m.stack = [.lpVal sh] ∧ m.mkt = s'
    | .error e => exec addLiquidityProgram 110 (addLiquidityInit s amount) = .err e
  remove_liquidity_exec : ∀ (s : MarketState) (shares : UInt64) (rightMarket : Bool),
    match removeLiquidityModel s shares rightMarket with
    | .ok (s', pay) =>
        ∃ m, exec removeLiquidityProgram 110 (removeLiquidityInit s shares rightMarket) = .ok m ∧
          m.pc = 94 ∧ m.stack = [.coin pay] ∧ m.mkt = s'
    | .error e => exec removeLiquidityProgram 110 (removeLiquidityInit s shares rightMarket) = .err e
  poke_exec : ∀ (s : MarketState) (p ts ma now : UInt64),
    match pokeModel s p ts ma now with
    | .ok s' =>
        ∃ m, exec pokeProgram 12 (pokeInit s p ts ma now) = .ok m ∧
          m.pc = 9 ∧ m.stack = [] ∧ m.mkt = s'
    | .error e => exec pokeProgram 12 (pokeInit s p ts ma now) = .err e
  set_paused_exec : ∀ (s : MarketState) (paused adminOK : Bool),
    match setPausedModel s paused adminOK with
    | .ok s' =>
        ∃ m, exec setPausedProgram 20 (setPausedInit s paused adminOK) = .ok m ∧
          m.pc = 16 ∧ m.stack = [] ∧ m.mkt = s'
    | .error e => exec setPausedProgram 20 (setPausedInit s paused adminOK) = .err e
  set_price_exec : ∀ (p ts ma price now : UInt64) (adminOK : Bool),
    match setPriceModel p ts ma price now adminOK with
    | .ok f =>
        ∃ m, exec setPriceProgram 50 (setPriceInit p ts ma price now adminOK) = .ok m ∧
          m.pc = 43 ∧ m.stack = [] ∧ m.feed = f
    | .error e => exec setPriceProgram 50 (setPriceInit p ts ma price now adminOK) = .err e
  new_feed_exec : ∀ (price ma now : UInt64),
    match newFeedModel price ma now with
    | .ok f =>
        ∃ m, exec newFeedProgram 50 (newFeedInit price ma now) = .ok m ∧
          m.pc = 43 ∧ m.stack = [] ∧ m.feed = f
    | .error e => exec newFeedProgram 50 (newFeedInit price ma now) = .err e

/-- The six proved `withdraw` tramos (no single `withdraw_exec` exists). -/
def withdraw_tramo_theorems : List Lean.Name :=
  [``withdrawGuard_exec, ``withdrawGate_exec, ``withdrawLedger_exec,
   ``withdrawAbort6_exec, ``withdrawKept_exec, ``withdrawPay_exec]

/-- Witness bundling every existing end-to-end entry theorem for `perps::market`. -/
def market_module_refines : MarketModuleRefines where
  new_market_exec := new_market_exec
  open_exec := open_exec
  close_exec := close_exec
  settleClose_exec := settleClose_exec
  liquidate_exec := liquidate_exec
  deposit_exec := deposit_exec
  withdraw_tramos := withdraw_tramo_theorems
  add_liquidity_exec := add_liquidity_exec
  remove_liquidity_exec := remove_liquidity_exec
  poke_exec := poke_exec
  set_paused_exec := set_paused_exec
  set_price_exec := set_price_exec
  new_feed_exec := new_feed_exec

end Spec

namespace MarketModule

/-- Layer-5 framework theorems referenced by the module composition. -/
def framework_covered : List Lean.Name :=
  [``Spec.balance_split_field_impl, ``Spec.balance_value_field_impl,
   ``Spec.balance_join_field_impl, ``Spec.balance_split_impl,
   ``Spec.balance_join_impl, ``Spec.balance_value_impl,
   ``Spec.balance_zero_impl, ``Spec.coin_value_impl,
   ``Spec.coin_into_balance_impl, ``Spec.coin_from_balance_impl,
   ``Spec.coin_take_impl, ``Spec.coin_take_liq_impl,
   ``Spec.table_contains_effect, ``Spec.table_borrow_effect,
   ``Spec.table_borrow_absent, ``Spec.table_add_effect,
   ``Spec.table_new_effect, ``Spec.table_contains_impl,
   ``Spec.table_borrow_impl, ``Spec.table_borrow_mut_impl,
   ``Spec.table_add_impl, ``Spec.table_new_impl,
   ``Spec.clock_timestamp_impl, ``Spec.tx_context_sender_impl,
   ``Spec.object_id_market_impl, ``Spec.object_id_feed_impl,
   ``Spec.object_new_impl, ``Spec.object_delete_impl,
   ``Spec.event_emit_impl, ``Spec.share_market_impl,
   ``Spec.share_feed_impl]

/-- Layer-4 call-frame theorems referenced by the module composition. -/
def call_frames_covered : List Lean.Name :=
  [``Spec.frameFor_callPnl, ``Spec.frameFor_callEquity,
   ``Spec.frameFor_callFundingRate, ``Spec.frameFor_callFundingOwed,
   ``Spec.frameFor_callFundingDelta, ``Spec.frameFor_callNotional,
   ``Spec.frameFor_callPriceChecked, ``Spec.frameFor_callAccrue,
   ``Spec.frameFor_callSettleClose]

end MarketModule
