import Spec.FrameworkBalance
import Spec.FrameworkTable
import Spec.FrameworkHost

/-!
# Layer 5: Sui framework specifications

This module aggregates the cross-module specs and implementation theorems for
the Sui framework functions used by the kit:

* `Spec.FrameworkBalance`: `balance::{split, join, value, zero}` and
  `coin::{value, into_balance, take, from_balance}`;
* `Spec.FrameworkTable`: `table::{contains, borrow, borrow_mut, add, new}` on
  `Market.accounts<address, Account>`;
* `Spec.FrameworkHost`: `clock::timestamp_ms`, `tx_context::sender`,
  `object::{id<Market>, id<PriceFeed>, new, delete}`, `event::emit`, and
  `transfer::share_object<Market|PriceFeed>`.

Each implementation theorem shows that the corresponding `Spec.step` arm
realizes its framework spec, including the exact abort codes and state/local
updates.
-/
