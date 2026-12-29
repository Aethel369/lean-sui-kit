import Spec.MoveVM

/-!
# Layer 5: Sui framework (host) function specs for the kit

`Spec.MoveVM` gives every framework call made by the kit a `step` arm: the effect the kit relies on
when it executes an instruction such as `callTsMs`, `callSender`, `objectIdMarket`, `shareMarket`,
and so on. This file isolates those arms into explicit contracts and proves that the machine's
`step [ins] m` implements each contract.

A `HostSpec` is a precondition on the machine (the program counter is at the start of the
one-instruction program and the expected operand is on top of the stack) together with a
postcondition relating the machine before and after the call. The postcondition spells out the
whole effect: the operand the call pops, the operand it pushes, and the `M` fields the call writes
(clock time, market state, feed fields), with every other field of `M` left unchanged.

The framework functions covered are the Sui framework calls used by the kit:

* `clock::timestamp_ms` (`callTsMs`): consumes the `.clockRef` operand and pushes `M.now`;
* `tx_context::sender` (`callSender`): consumes the `.ctxRef` operand and pushes the abstract
  caller address `.addr`;
* `object::id<Market>` (`objectIdMarket`) and `object::id<PriceFeed>` (`objectIdFeed`): consume the
  corresponding object reference and push its `.addr`;
* `object::new` (`callObjectNew`): consumes `.ctxRef` and pushes a fresh `.uid`;
* `object::delete` (`objectDelete`): consumes a `.uid` and drops it;
* `event::emit<Closed>` (`emitClosed`): consumes the `.event` operand, leaving the state untouched;
* `transfer::share_object<Market>` (`shareMarket`): consumes `.marketVal s` and installs `s` as
  `M.mkt`;
* `transfer::share_object<PriceFeed>` (`shareFeed`): consumes `.feedVal p ts ma` and installs
  `[p, ts, ma]` as `M.feed`.
-/

namespace Spec
open Kit

/-- The contract of one Sui framework (host) function on the kit machine.

`pre` is the condition under which the call is valid: the machine is at the start of the
one-instruction program (`pc = 0`) and the arguments are on top of the stack. `post` is the effect
of the call on the machine, including the operand it replaces on the stack and the `M` fields it
updates; because `post` names the resulting state as `{ m with ... }`, every unmentioned field of
`M` is unchanged. -/
structure HostSpec where
  /-- The qualified Move framework function described by this spec. -/
  name : String
  /-- Precondition on the machine, its stack and its operands. -/
  pre : M → Prop
  /-- Postcondition relating the machine before and after the call. -/
  post : M → M → Prop

/-- `spec` is realized by the one-instruction program `ins`: from every state satisfying `spec.pre`,
`step [ins] m` yields a state satisfying `spec.post`. -/
def HostSpec.Realizes (spec : HostSpec) (ins : Ins) : Prop :=
  ∀ m, spec.pre m → ∃ m', step [ins] m = .yield m' ∧ spec.post m m'

/-! ## The framework specs -/

/-- `clock::timestamp_ms(&Clock): u64` pops the `&Clock` reference and pushes the timestamp held by
the clock, `M.now`. -/
def clockTimestampSpec : HostSpec where
  name := "0x2::clock::timestamp_ms"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .clockRef :: t
  post := fun m m' =>
    ∃ t, m.stack = .clockRef :: t ∧
      m' = { m with stack := .u64 m.now :: t, pc := m.pc + 1 }

/-- `tx_context::sender(&TxContext): address` pops the `&TxContext` reference and pushes the
caller's address, represented by the abstract operand `.addr`. -/
def txContextSenderSpec : HostSpec where
  name := "0x2::tx_context::sender"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .ctxRef :: t
  post := fun m m' =>
    ∃ t, m.stack = .ctxRef :: t ∧
      m' = { m with stack := .addr :: t, pc := m.pc + 1 }

/-- `object::id<Market>(&Market): ID` pops the `&Market` reference and pushes its identifier as an
abstract `.addr`. -/
def objectIdMarketSpec : HostSpec where
  name := "0x2::object::id<Market>"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .marketRef :: t
  post := fun m m' =>
    ∃ t, m.stack = .marketRef :: t ∧
      m' = { m with stack := .addr :: t, pc := m.pc + 1 }

/-- `object::id<PriceFeed>(&PriceFeed): ID` pops the `&PriceFeed` reference and pushes its identifier
as an abstract `.addr`. -/
def objectIdFeedSpec : HostSpec where
  name := "0x2::object::id<PriceFeed>"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .feedRef :: t
  post := fun m m' =>
    ∃ t, m.stack = .feedRef :: t ∧
      m' = { m with stack := .addr :: t, pc := m.pc + 1 }

/-- `object::new(&mut TxContext): UID` consumes the `TxContext` reference `.ctxRef` and returns a
fresh object identifier `.uid`; no `M` field changes. -/
def objectNewSpec : HostSpec where
  name := "0x2::object::new"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .ctxRef :: t
  post := fun m m' =>
    ∃ t, m.stack = .ctxRef :: t ∧
      m' = { m with stack := .uid :: t, pc := m.pc + 1 }

/-- `object::delete(UID)` consumes the `.uid` operand and drops it; no `M` field changes. -/
def objectDeleteSpec : HostSpec where
  name := "0x2::object::delete"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .uid :: t
  post := fun m m' =>
    ∃ t, m.stack = .uid :: t ∧
      m' = { m with stack := t, pc := m.pc + 1 }

/-- `event::emit<Closed>(&Closed)` consumes the `.event` operand produced by packing the event value
and leaves the machine state untouched; only the stack and the program counter change. -/
def eventEmitClosedSpec : HostSpec where
  name := "0x2::event::emit<Closed>"
  pre := fun m => m.pc = 0 ∧ ∃ t, m.stack = .event :: t
  post := fun m m' =>
    ∃ t, m.stack = .event :: t ∧
      m' = { m with stack := t, pc := m.pc + 1 }

/-- `transfer::share_object<Market>(Market)` consumes the constructed market value `.marketVal s`
and installs it as the current market state `M.mkt`. -/
def shareMarketSpec : HostSpec where
  name := "0x2::transfer::share_object<Market>"
  pre := fun m => m.pc = 0 ∧ ∃ s t, m.stack = .marketVal s :: t
  post := fun m m' =>
    ∃ s t, m.stack = .marketVal s :: t ∧
      m' = { m with stack := t, mkt := s, pc := m.pc + 1 }

/-- `transfer::share_object<PriceFeed>(PriceFeed)` consumes the constructed feed value
`.feedVal p ts ma` and installs the feed fields `[p, ts, ma]` (price, timestamp, max age) as
`M.feed`. -/
def shareFeedSpec : HostSpec where
  name := "0x2::transfer::share_object<PriceFeed>"
  pre := fun m => m.pc = 0 ∧ ∃ p ts ma t, m.stack = .feedVal p ts ma :: t
  post := fun m m' =>
    ∃ p ts ma t, m.stack = .feedVal p ts ma :: t ∧
      m' = { m with stack := t, feed := [p, ts, ma], pc := m.pc + 1 }

/-! ## Implementation theorems: the `step` arms realize the specs -/

/-- `clock::timestamp_ms`: `callTsMs` pops `.clockRef` and pushes `M.now`, changing only the stack
and the program counter. -/
theorem clock_timestamp_impl (m : M) (h : clockTimestampSpec.pre m) :
    ∃ m', step [Ins.callTsMs] m = .yield m' ∧ clockTimestampSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := .u64 m.now :: t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `tx_context::sender`: `callSender` pops `.ctxRef` and pushes the abstract `.addr`, changing only
the stack and the program counter. -/
theorem tx_context_sender_impl (m : M) (h : txContextSenderSpec.pre m) :
    ∃ m', step [Ins.callSender] m = .yield m' ∧ txContextSenderSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := .addr :: t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `object::id<Market>`: `objectIdMarket` pops `.marketRef` and pushes its `.addr`, changing only
the stack and the program counter. -/
theorem object_id_market_impl (m : M) (h : objectIdMarketSpec.pre m) :
    ∃ m', step [Ins.objectIdMarket] m = .yield m' ∧ objectIdMarketSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := .addr :: t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `object::id<PriceFeed>`: `objectIdFeed` pops `.feedRef` and pushes its `.addr`, changing only
the stack and the program counter. -/
theorem object_id_feed_impl (m : M) (h : objectIdFeedSpec.pre m) :
    ∃ m', step [Ins.objectIdFeed] m = .yield m' ∧ objectIdFeedSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := .addr :: t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `object::new`: `callObjectNew` consumes `.ctxRef` and pushes `.uid`, changing only the stack
and the program counter. -/
theorem object_new_impl (m : M) (h : objectNewSpec.pre m) :
    ∃ m', step [Ins.callObjectNew] m = .yield m' ∧ objectNewSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := .uid :: t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `object::delete`: `objectDelete` consumes `.uid` and drops it, changing only the stack and the
program counter. -/
theorem object_delete_impl (m : M) (h : objectDeleteSpec.pre m) :
    ∃ m', step [Ins.objectDelete] m = .yield m' ∧ objectDeleteSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `event::emit<Closed>`: `emitClosed` consumes the `.event` operand and leaves all state fields
untouched, changing only the stack and the program counter. -/
theorem event_emit_impl (m : M) (h : eventEmitClosedSpec.pre m) :
    ∃ m', step [Ins.emitClosed] m = .yield m' ∧ eventEmitClosedSpec.post m m' := by
  rcases h with ⟨hpc, t, hstk⟩
  refine ⟨{ m with stack := t, pc := m.pc + 1 }, ?_, ⟨t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `transfer::share_object<Market>`: `shareMarket` consumes `.marketVal s` and sets `M.mkt := s`,
changing only the stack, `mkt`, and the program counter. -/
theorem share_market_impl (m : M) (h : shareMarketSpec.pre m) :
    ∃ m', step [Ins.shareMarket] m = .yield m' ∧ shareMarketSpec.post m m' := by
  rcases h with ⟨hpc, s, t, hstk⟩
  refine ⟨{ m with stack := t, mkt := s, pc := m.pc + 1 }, ?_, ⟨s, t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

/-- `transfer::share_object<PriceFeed>`: `shareFeed` consumes `.feedVal p ts ma` and sets
`M.feed := [p, ts, ma]`, changing only the stack, `feed`, and the program counter. -/
theorem share_feed_impl (m : M) (h : shareFeedSpec.pre m) :
    ∃ m', step [Ins.shareFeed] m = .yield m' ∧ shareFeedSpec.post m m' := by
  rcases h with ⟨hpc, p, ts, ma, t, hstk⟩
  refine ⟨{ m with stack := t, feed := [p, ts, ma], pc := m.pc + 1 }, ?_, ⟨p, ts, ma, t, hstk, rfl⟩⟩
  simp [step, hpc, hstk]

end Spec
