import Spec.MoveVM

/-!
# Layer 5: Sui framework balance and coin specifications

The kit's Move blocks use the Sui framework `balance` and `coin` modules on the `Balance<SUI>` fields of
`Market` (7 vault, 8 liquidity, 10 insurance) and on local balances. This file states, for each framework
operation the kit emits, its precondition and effect, and proves that the corresponding `Spec.step` arm
implements that specification for every machine state.

The framework-level semantics are separated from the machine shape: `balanceSplitSpec`, `balanceJoinSpec`
and `coinTakeSpec` give the amount transformation (or abort, with abort codes `0x2000b` for insufficient
balance and `.arithmeticOverflow` for `u64` overflow); the `*Spec` relations below add the operand-stack
shape, the state/local update, and the returned balance or coin amount.
-/

namespace Spec
open Kit

/-! ## Framework-level amount semantics -/

/-- `balance::split(b, amt)`: the remaining balance is `v - amt`; aborts `0x2000b` when `amt > v`. -/
def balanceSplitSpec (v amt : UInt64) : Except Err UInt64 :=
  if amt ≤ v then .ok (v - amt) else .error (.moveAbort 0x2000b)

/-- `balance::join(b, other)`: joins a balance of `amt` into `v`, returning the new total `v + amt`; aborts
`.arithmeticOverflow` when the sum does not fit in `u64`. -/
def balanceJoinSpec (v amt : UInt64) : Except Err UInt64 :=
  if v + amt < v then .error .arithmeticOverflow else .ok (v + amt)

/-- `coin::take(b, amt, ctx)` on a balance of `v`: leaves `v - amt` and returns a coin of `amt`; aborts
`0x2000b` when `amt > v`. -/
def coinTakeSpec (v amt : UInt64) : Except Err UInt64 :=
  if amt ≤ v then .ok (v - amt) else .error (.moveAbort 0x2000b)

/-- `coin::value(c)`: the amount is unchanged. -/
def coinValueSpec (amt : UInt64) : UInt64 := amt

/-- `coin::into_balance(c)`: the resulting balance has the coin's amount. -/
def coinIntoBalanceSpec (amt : UInt64) : UInt64 := amt

/-- `coin::from_balance(b, ctx)`: the resulting coin has the balance's amount. -/
def coinFromBalanceSpec (amt : UInt64) : UInt64 := amt

/-- `balance::value(b)`: the balance's amount is unchanged. -/
def balanceValueSpec (amt : UInt64) : UInt64 := amt

/-- `balance::zero()`: a balance of amount 0. -/
def balanceZeroSpec : UInt64 := 0

/-! ## Machine-level specifications -/

/-- `balance::split` on `Market` balance field `k` (7 vault, 8 liquidity, 10 insurance): with
`u64 amt :: marketField k :: t` on the stack and the field holding `v`, the field becomes `v - amt` and
the instruction yields `bal amt :: t` at `pc + 1`; it aborts `0x2000b` when the field is not a balance or
when `amt > v`. -/
def BalSplitFieldSpec (k : Nat) (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .u64 amt :: .marketField k :: t ∧
    match m.mkt.balOf k with
    | none => st = .err (.moveAbort 0x2000b)
    | some v =>
      match balanceSplitSpec v amt with
      | .error e => st = .err e
      | .ok v' =>
        match m.mkt.setBal k v' with
        | some s' => st = .yield { m with stack := .bal amt :: t, mkt := s', pc := m.pc + 1 }
        | none => st = .err (.moveAbort 0x2000b)

/-- `balance::value` on `Market` balance field `k`: with `marketField k :: t` on the stack, yields the
field's amount `v` as `u64 v :: t` at `pc + 1`; aborts `0x2000b` when the field is not a balance. -/
def BalValueFieldSpec (k : Nat) (m : M) (t : List Operand) (st : Step) : Prop :=
  m.stack = .marketField k :: t ∧
    match m.mkt.balOf k with
    | some v => st = .yield { m with stack := .u64 v :: t, pc := m.pc + 1 }
    | none => st = .err (.moveAbort 0x2000b)

/-- `balance::join` on `Market` balance field `k`: with `bal amt :: marketField k :: t` on the stack and
the field holding `v`, the field becomes `v + amt` and the instruction yields the new total `u64 (v + amt)`
at `pc + 1`; it aborts `.arithmeticOverflow` when `v + amt` overflows and `0x2000b` when the field is not
a balance. -/
def BalJoinFieldSpec (k : Nat) (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .bal amt :: .marketField k :: t ∧
    match m.mkt.balOf k with
    | none => st = .err (.moveAbort 0x2000b)
    | some v =>
      match balanceJoinSpec v amt with
      | .error e => st = .err e
      | .ok v' =>
        match m.mkt.setBal k v' with
        | some s' => st = .yield { m with stack := .u64 v' :: t, mkt := s', pc := m.pc + 1 }
        | none => st = .err (.moveAbort 0x2000b)

/-- `balance::split` on local `i`: with `u64 amt :: balLocRef i :: t` on the stack and local `i` holding
a balance of `a`, the local becomes a balance of `a - amt` and the instruction yields `bal amt :: t` at
`pc + 1`; it aborts `0x2000b` when local `i` is not a balance or when `amt > a`. -/
def BalSplitSpec (i : Nat) (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .u64 amt :: .balLocRef i :: t ∧
    match m.locals[i]? with
    | some (.bal a) =>
      match balanceSplitSpec a amt with
      | .error e => st = .err e
      | .ok a' =>
        st = .yield { m with stack := .bal amt :: t, locals := m.locals.set i (.bal a'), pc := m.pc + 1 }
    | _ => st = .err (.moveAbort 0x2000b)

/-- `balance::join` on local `i`: with `bal amt :: balLocRef i :: t` on the stack and local `i` holding a
balance of `a`, the local becomes a balance of `a + amt` and the instruction yields the new total
`u64 (a + amt)` at `pc + 1`; it aborts `.arithmeticOverflow` when `a + amt` overflows and `0x2000b` when
local `i` is not a balance. -/
def BalJoinSpec (i : Nat) (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .bal amt :: .balLocRef i :: t ∧
    match m.locals[i]? with
    | some (.bal a) =>
      match balanceJoinSpec a amt with
      | .error e => st = .err e
      | .ok a' =>
        st = .yield { m with stack := .u64 a' :: t, locals := m.locals.set i (.bal a'), pc := m.pc + 1 }
    | _ => st = .err (.moveAbort 0x2000b)

/-- `balance::value` on local `i`: with `balLocRef i :: t` on the stack and local `i` holding a balance
of `a`, yields `u64 a :: t` at `pc + 1`; aborts `0x2000b` when local `i` is not a balance. -/
def BalValueSpec (i : Nat) (m : M) (t : List Operand) (st : Step) : Prop :=
  m.stack = .balLocRef i :: t ∧
    match m.locals[i]? with
    | some (.bal a) => st = .yield { m with stack := .u64 a :: t, pc := m.pc + 1 }
    | _ => st = .err (.moveAbort 0x2000b)

/-- `balance::zero`: pushes a zero balance on the stack at `pc + 1`; it cannot abort and leaves locals,
the object and the market unchanged. -/
def BalZeroSpec (m : M) (st : Step) : Prop :=
  st = .yield { m with stack := .bal 0 :: m.stack, pc := m.pc + 1 }

/-- `coin::value` on a coin reference: with `coinRef amt :: t` on the stack, yields `u64 amt :: t` at
`pc + 1`. -/
def CoinValueSpec (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .coinRef amt :: t ∧
    st = .yield { m with stack := .u64 (coinValueSpec amt) :: t, pc := m.pc + 1 }

/-- `coin::into_balance`: with `coin amt :: t` on the stack, yields `bal amt :: t` at `pc + 1`. -/
def CoinIntoBalanceSpec (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .coin amt :: t ∧
    st = .yield { m with stack := .bal (coinIntoBalanceSpec amt) :: t, pc := m.pc + 1 }

/-- `coin::from_balance`: with `bal amt :: t` (or `ctxRef :: bal amt :: t`) on the stack, yields
`coin amt :: t` at `pc + 1`. -/
def CoinFromBalanceSpec (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  (m.stack = .bal amt :: t ∨ m.stack = .ctxRef :: .bal amt :: t) ∧
    st = .yield { m with stack := .coin (coinFromBalanceSpec amt) :: t, pc := m.pc + 1 }

/-- `coin::take` on `Market` balance field `k`: with `ctxRef :: u64 amt :: marketField k :: t` on the
stack and the field holding `v`, the field becomes `v - amt` and the instruction yields `coin amt :: t`
at `pc + 1`; it aborts `0x2000b` when the field is not a balance or when `amt > v`. -/
def CoinTakeFieldSpec (k : Nat) (m : M) (amt : UInt64) (t : List Operand) (st : Step) : Prop :=
  m.stack = .ctxRef :: .u64 amt :: .marketField k :: t ∧
    match m.mkt.balOf k with
    | none => st = .err (.moveAbort 0x2000b)
    | some v =>
      match coinTakeSpec v amt with
      | .error e => st = .err e
      | .ok v' =>
        match m.mkt.setBal k v' with
        | some s' => st = .yield { m with stack := .coin amt :: t, mkt := s', pc := m.pc + 1 }
        | none => st = .err (.moveAbort 0x2000b)

/-! ## Implementation theorems -/

/-- `Ins.balSplitField k` implements `balance::split` on `Market` balance field `k`. -/
theorem balance_split_field_impl (k : Nat) (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .u64 amt :: .marketField k :: t) :
    BalSplitFieldSpec k m amt t (step [.balSplitField k] m) := by
  unfold BalSplitFieldSpec
  simp only [hstack, true_and]
  cases hb : m.mkt.balOf k with
  | none => simp [step, hpc, hstack, hb]
  | some v =>
    unfold balanceSplitSpec
    by_cases h : amt ≤ v
    · simp only [h, ite_true]
      cases hs : m.mkt.setBal k (v - amt) with
      | none => simp [step, hpc, hstack, hb, hs, h]
      | some s' => simp [step, hpc, hstack, hb, hs, h]
    · simp [step, hpc, hstack, hb, h]

/-- `Ins.balValueField k` implements `balance::value` on `Market` balance field `k`. -/
theorem balance_value_field_impl (k : Nat) (m : M) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .marketField k :: t) :
    BalValueFieldSpec k m t (step [.balValueField k] m) := by
  unfold BalValueFieldSpec
  simp only [hstack, true_and]
  cases hb : m.mkt.balOf k with
  | some v => simp [step, hpc, hstack, hb]
  | none => simp [step, hpc, hstack, hb]

/-- `Ins.balJoinField k` implements `balance::join` on `Market` balance field `k`. -/
theorem balance_join_field_impl (k : Nat) (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .bal amt :: .marketField k :: t) :
    BalJoinFieldSpec k m amt t (step [.balJoinField k] m) := by
  unfold BalJoinFieldSpec
  simp only [hstack, true_and]
  cases hb : m.mkt.balOf k with
  | none => simp [step, hpc, hstack, hb]
  | some v =>
    unfold balanceJoinSpec
    by_cases h : v + amt < v
    · simp [step, hpc, hstack, hb, h]
    · simp only [h, ite_false]
      cases hs : m.mkt.setBal k (v + amt) with
      | none => simp [step, hpc, hstack, hb, hs, h]
      | some s' => simp [step, hpc, hstack, hb, hs, h]

/-- `Ins.balSplit` implements `balance::split` on a local balance. -/
theorem balance_split_impl (i : Nat) (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .u64 amt :: .balLocRef i :: t) :
    BalSplitSpec i m amt t (step [.balSplit] m) := by
  unfold BalSplitSpec
  simp only [hstack, true_and]
  unfold balanceSplitSpec
  cases hl : m.locals[i]? with
  | none => simp [step, hpc, hstack, hl]
  | some o =>
    cases o with
    | bal a =>
      by_cases h : amt ≤ a
      · simp [step, hpc, hstack, hl, h]
      · simp [step, hpc, hstack, hl, h]
    | _ => simp [step, hpc, hstack, hl]

/-- `Ins.balJoin` implements `balance::join` on a local balance. -/
theorem balance_join_impl (i : Nat) (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .bal amt :: .balLocRef i :: t) :
    BalJoinSpec i m amt t (step [.balJoin] m) := by
  unfold BalJoinSpec
  simp only [hstack, true_and]
  unfold balanceJoinSpec
  cases hl : m.locals[i]? with
  | none => simp [step, hpc, hstack, hl]
  | some o =>
    cases o with
    | bal a =>
      by_cases h : a + amt < a
      · simp [step, hpc, hstack, hl, h]
      · simp [step, hpc, hstack, hl, h]
    | _ => simp [step, hpc, hstack, hl]

/-- `Ins.balValue` implements `balance::value` on a local balance. -/
theorem balance_value_impl (i : Nat) (m : M) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .balLocRef i :: t) :
    BalValueSpec i m t (step [.balValue] m) := by
  unfold BalValueSpec
  simp only [hstack, true_and]
  cases hl : m.locals[i]? with
  | some o =>
    cases o with
    | bal a => simp [step, hpc, hstack, hl]
    | _ => simp [step, hpc, hstack, hl]
  | none => simp [step, hpc, hstack, hl]

/-- `Ins.balZero` implements `balance::zero`. -/
theorem balance_zero_impl (m : M) (hpc : m.pc = 0) :
    BalZeroSpec m (step [.balZero] m) := by
  unfold BalZeroSpec
  simp [step, hpc]

/-- `Ins.coinValue` implements `coin::value` on a coin reference. -/
theorem coin_value_impl (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .coinRef amt :: t) :
    CoinValueSpec m amt t (step [.coinValue] m) := by
  unfold CoinValueSpec
  simp [step, hpc, hstack, coinValueSpec]

/-- `Ins.coinIntoBalance` implements `coin::into_balance`. -/
theorem coin_into_balance_impl (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .coin amt :: t) :
    CoinIntoBalanceSpec m amt t (step [.coinIntoBalance] m) := by
  unfold CoinIntoBalanceSpec
  simp [step, hpc, hstack, coinIntoBalanceSpec]

/-- `Ins.coinFromBalance` implements `coin::from_balance`, both with and without the `&mut TxContext`. -/
theorem coin_from_balance_impl (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .bal amt :: t ∨ m.stack = .ctxRef :: .bal amt :: t) :
    CoinFromBalanceSpec m amt t (step [.coinFromBalance] m) := by
  unfold CoinFromBalanceSpec
  rcases hstack with h | h
  · simp [step, hpc, h, coinFromBalanceSpec]
  · simp [step, hpc, h, coinFromBalanceSpec]

/-- `Ins.coinTake` implements `coin::take` on `Market.vault` (field 7). -/
theorem coin_take_impl (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .ctxRef :: .u64 amt :: .marketField 7 :: t) :
    CoinTakeFieldSpec 7 m amt t (step [.coinTake] m) := by
  unfold CoinTakeFieldSpec
  simp only [hstack, true_and]
  cases hb : m.mkt.balOf 7 with
  | none => simp [step, hpc, hstack, hb]
  | some v =>
    unfold coinTakeSpec
    by_cases h : amt ≤ v
    · simp only [h, ite_true]
      cases hs : m.mkt.setBal 7 (v - amt) with
      | none => simp [step, hpc, hstack, hb, hs, h]
      | some s' => simp [step, hpc, hstack, hb, hs, h]
    · simp [step, hpc, hstack, hb, h]

/-- `Ins.coinTakeLiq` implements `coin::take` on `Market.liquidity` (field 8). -/
theorem coin_take_liq_impl (m : M) (amt : UInt64) (t : List Operand)
    (hpc : m.pc = 0) (hstack : m.stack = .ctxRef :: .u64 amt :: .marketField 8 :: t) :
    CoinTakeFieldSpec 8 m amt t (step [.coinTakeLiq] m) := by
  unfold CoinTakeFieldSpec
  simp only [hstack, true_and]
  cases hb : m.mkt.balOf 8 with
  | none => simp [step, hpc, hstack, hb]
  | some v =>
    unfold coinTakeSpec
    by_cases h : amt ≤ v
    · simp only [h, ite_true]
      cases hs : m.mkt.setBal 8 (v - amt) with
      | none => simp [step, hpc, hstack, hb, hs, h]
      | some s' => simp [step, hpc, hstack, hb, hs, h]
    · simp [step, hpc, hstack, hb, h]

end Spec
