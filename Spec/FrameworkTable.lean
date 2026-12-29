import Spec.MoveVM

/-!
# Layer 5: Sui framework `table` calls on `Market.accounts`

`perps::market` reaches `Market.accounts : Table<address, Account>` as field 6 of `Market` (the caller's
`immBorrowField 6` / `mutBorrowField 6` produces a `marketField 6` reference) and calls five `sui::table`
functions on it. The specs below are the one-instruction contracts on `Spec.M` for those calls:

* `table::contains<address, Account>(&Table, address): bool` — requires `addr :: marketField 6 :: t` on the
  stack and pushes `bool m.acctPresent` (the presence flag; it never aborts on a missing key);
* `table::borrow` and `table::borrow_mut` — require the same operands and an existing account
  (`m.acctPresent = true`), pushing `.acctRef`, the reference whose `readRef` yields `.acctVal`
  (`m.acct`); a missing account aborts `0x20005`. Both calls compile to the single `tableBorrow` arm:
  the machine carries one reference kind `.acctRef`, so mutability is not distinguished here;
* `table::add<address, Account>(&mut Table, address, Account)` — requires
  `acctNew a :: addr :: marketField 6 :: t`, stores `a` as `m.acct` and sets `m.acctPresent := true`.
  The Move-level precondition is that the key is absent (the caller guards with `table::contains` before
  the insert); the kit arm does not re-check `EALREADY_EXISTS`, it overwrites `m.acct` and re-sets the
  flag, and that unconditional effect is what `tableAddSpec` states;
* `table::new<address, Account>(&mut TxContext): Table` — pops `ctxRef` and pushes a fresh `.table`
  value; the model's table carries no keys, only `M.acct` / `M.acctPresent`.

Each `*_impl` theorem says `step [ins] m` (at `m.pc = 0`) is exactly the spec's transition; the `*_effect`
lemmas spell out the resulting state for a well-shaped stack.
-/

namespace Spec
open Kit

/-- Turn a one-instruction framework outcome into a `Step`: a call never returns from the frame, so a normal
return is `.yield` and an abort is `.err`. -/
def tableStep : Except Err M → Step
  | .ok m => .yield m
  | .error e => .err e

/-! ## Preconditions -/

/-- Argument shape of a `Table<address, Account>` lookup (`contains` / `borrow` / `borrow_mut`) on
`Market.accounts`: the key address on top of the `&Table` reference (field 6 of `Market`). -/
def TableLookupPre (m : M) : Prop :=
  ∃ t, m.stack = .addr :: .marketField 6 :: t

/-- Argument shape of `table::add` on `Market.accounts`: the packed `Account` on top of the key address on
top of the `&mut Table` reference (field 6 of `Market`). -/
def TableAddPre (m : M) : Prop :=
  ∃ (a : AccountState) (t : List Operand), m.stack = .acctNew a :: .addr :: .marketField 6 :: t

/-- Argument shape of `table::new`: the `&mut TxContext` reference on top of the stack. -/
def TableNewPre (m : M) : Prop :=
  ∃ t, m.stack = .ctxRef :: t

/-! ## Specs -/

/-- `sui::table::contains<address, Account>(&Table<address, Account>, address): bool` on `Market.accounts`.
On `TableLookupPre m` it pushes `bool m.acctPresent`; any other stack is a malformed call (abort `0x20002`,
the machine's operand-shape abort). The presence flag, the stored account and the market are unchanged. -/
def tableContainsSpec (m : M) : Except Err M :=
  match m.stack with
  | .addr :: .marketField 6 :: t =>
      .ok { m with stack := .bool m.acctPresent :: t, pc := m.pc + 1 }
  | _ => .error (.moveAbort 0x20002)

/-- `sui::table::borrow<address, Account>(&Table<address, Account>, address): &Account` on `Market.accounts`.
Requires `TableLookupPre m` and an existing account (`m.acctPresent = true`); pushes `.acctRef`, the
reference to the stored account (reading it through `readRef` yields `.acctVal`). A missing account aborts
`0x20005`; a malformed stack aborts `0x20002`. -/
def tableBorrowSpec (m : M) : Except Err M :=
  match m.stack with
  | .addr :: .marketField 6 :: t =>
      if m.acctPresent then .ok { m with stack := .acctRef :: t, pc := m.pc + 1 }
      else .error (.moveAbort 0x20005)
  | _ => .error (.moveAbort 0x20002)

/-- `sui::table::borrow_mut<address, Account>(&mut Table<address, Account>, address): &mut Account`.
The kit compiles `borrow` and `borrow_mut` to the same `tableBorrow` arm and models both by the same
`.acctRef` operand, so the spec is `tableBorrowSpec` (the presence check and the pushed reference are
identical; only Move's static mutability differs, which the machine does not track). -/
def tableBorrowMutSpec (m : M) : Except Err M :=
  tableBorrowSpec m

/-- `sui::table::add<address, Account>(&mut Table<address, Account>, address, Account)` on `Market.accounts`.
On `TableAddPre m` with packed account `a` it consumes the three operands, stores `a` in `m.acct` and sets
`m.acctPresent := true`. The Move source requires the key to be absent; the arm performs the insert
unconditionally (the caller's `table::contains` guard is what enforces absence). A malformed stack aborts
`0x20002`. -/
def tableAddSpec (m : M) : Except Err M :=
  match m.stack with
  | .acctNew a :: .addr :: .marketField 6 :: t =>
      .ok { m with stack := t, acct := a, acctPresent := true, pc := m.pc + 1 }
  | _ => .error (.moveAbort 0x20002)

/-- `sui::table::new<address, Account>(&mut TxContext): Table<address, Account>`: pops the context
reference and pushes a fresh (empty) table value `.table`. The model's table holds no keys of its own,
so `M.acct` / `M.acctPresent` are untouched. A malformed stack aborts `0x20002`. -/
def tableNewSpec (m : M) : Except Err M :=
  match m.stack with
  | .ctxRef :: t => .ok { m with stack := .table :: t, pc := m.pc + 1 }
  | _ => .error (.moveAbort 0x20002)

/-! ## Effect lemmas -/

theorem table_contains_effect (m : M) (t : List Operand)
    (h : m.stack = .addr :: .marketField 6 :: t) :
    tableContainsSpec m = .ok { m with stack := .bool m.acctPresent :: t, pc := m.pc + 1 } := by
  simp [tableContainsSpec, h]

theorem table_borrow_effect (m : M) (t : List Operand)
    (h : m.stack = .addr :: .marketField 6 :: t) (hp : m.acctPresent = true) :
    tableBorrowSpec m = .ok { m with stack := .acctRef :: t, pc := m.pc + 1 } := by
  simp [tableBorrowSpec, h, hp]

theorem table_borrow_absent (m : M) (t : List Operand)
    (h : m.stack = .addr :: .marketField 6 :: t) (hp : m.acctPresent = false) :
    tableBorrowSpec m = .error (.moveAbort 0x20005) := by
  simp [tableBorrowSpec, h, hp]

theorem table_add_effect (m : M) (a : AccountState) (t : List Operand)
    (h : m.stack = .acctNew a :: .addr :: .marketField 6 :: t) :
    tableAddSpec m = .ok { m with stack := t, acct := a, acctPresent := true, pc := m.pc + 1 } := by
  simp [tableAddSpec, h]

theorem table_new_effect (m : M) (t : List Operand) (h : m.stack = .ctxRef :: t) :
    tableNewSpec m = .ok { m with stack := .table :: t, pc := m.pc + 1 } := by
  simp [tableNewSpec, h]

/-! ## Implementation theorems: `step [ins] m` is the spec's transition -/

theorem table_contains_impl (m : M) (hpc : m.pc = 0) :
    step [.tableContains] m = tableStep (tableContainsSpec m) := by
  unfold tableStep tableContainsSpec
  cases h : m.stack with
  | nil => simp [step, hpc, h]
  | cons op rest =>
    cases op with
    | addr =>
      cases rest with
      | nil => simp [step, hpc, h]
      | cons op2 rest2 =>
        cases op2 with
        | marketField k =>
          by_cases hk : k = 6
          · subst hk; simp [step, hpc, h]
          · simp [step, hpc, h, hk]
        | _ => simp [step, hpc, h]
    | _ => simp [step, hpc, h]

theorem table_borrow_impl (m : M) (hpc : m.pc = 0) :
    step [.tableBorrow] m = tableStep (tableBorrowSpec m) := by
  unfold tableStep tableBorrowSpec
  cases h : m.stack with
  | nil => simp [step, hpc, h]
  | cons op rest =>
    cases op with
    | addr =>
      cases rest with
      | nil => simp [step, hpc, h]
      | cons op2 rest2 =>
        cases op2 with
        | marketField k =>
          by_cases hk : k = 6
          · subst hk
            by_cases hp : m.acctPresent
            · simp [step, hpc, h, hp]
            · simp [step, hpc, h, hp]
          · simp [step, hpc, h, hk]
        | _ => simp [step, hpc, h]
    | _ => simp [step, hpc, h]

/-- `table::borrow_mut` is the `tableBorrow` arm (the kit has one arm for both borrow and borrow_mut):
the implementation theorem is `table_borrow_impl` against `tableBorrowMutSpec = tableBorrowSpec`. -/
theorem table_borrow_mut_impl (m : M) (hpc : m.pc = 0) :
    step [.tableBorrow] m = tableStep (tableBorrowMutSpec m) :=
  table_borrow_impl m hpc

theorem table_add_impl (m : M) (hpc : m.pc = 0) :
    step [.tableAdd] m = tableStep (tableAddSpec m) := by
  unfold tableStep tableAddSpec
  cases h : m.stack with
  | nil => simp [step, hpc, h]
  | cons op rest =>
    cases op with
    | acctNew a =>
      cases rest with
      | nil => simp [step, hpc, h]
      | cons op2 rest2 =>
        cases op2 with
        | addr =>
          cases rest2 with
          | nil => simp [step, hpc, h]
          | cons op3 rest3 =>
            cases op3 with
            | marketField k =>
              by_cases hk : k = 6
              · subst hk; simp [step, hpc, h]
              · simp [step, hpc, h, hk]
            | _ => simp [step, hpc, h]
        | _ => simp [step, hpc, h]
    | _ => simp [step, hpc, h]

theorem table_new_impl (m : M) (hpc : m.pc = 0) :
    step [.tableNew] m = tableStep (tableNewSpec m) := by
  unfold tableStep tableNewSpec
  cases h : m.stack with
  | nil => simp [step, hpc, h]
  | cons op rest =>
    cases op with
    | ctxRef => simp [step, hpc, h]
    | _ => simp [step, hpc, h]

end Spec
