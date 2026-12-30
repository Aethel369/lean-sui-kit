import Spec.MoveVM

/-!
# A verified type checker for `Spec.Ins` with locals, control flow and a borrow fragment

This file extends the straight-line checker of `Spec.MoveTypeCheck` to a fragment of
`Spec.Ins` with locals, branches/joins, and a modeled reference/borrow discipline, and proves
its soundness against `Spec.MoveVM.step` / `Spec.MoveVM.exec`.

## Checker shape

An abstract state `AbsState` is a stack type list (top first) plus a local environment
`Env = List (Option Loc)`.  `none` means the local is uninitialized or moved out; `some l`
means it is available with type `l.ty` and borrow status `l.br ∈ {free, shared, excl}`.
`OpHas` relates concrete operands to abstract `Ty`s (primitives, opaque borrowable value
kinds `bal`/`acct`/`feed`/`market`/`coin`, and references `ref Mut Ty`); `StackHas` and
`LocalsHas` lift it pointwise to stacks and environments, and `MatchAbs m a` is the concrete
state matching an abstract state.

`stepAbs : Ins → AbsState → Option AbsState` is the abstract transformer of ordinary
instructions.  Program checking is annotation-based: `check p Γ0 ann` requires `ann` to have
one `AbsState` per instruction, `ann[0] = Γ0`, and every instruction to be locally accepted
with consistent successor annotations.  Control flow is handled by `checkAt`:

* `ret` and `abort c` are accepted with no successor;
* `branch t` requires `t < p.length` and `ann[t]? = ann[pc]?` (jump target agrees);
* `brTrue t` / `brFalse t` (`brCheck`) pop a `bool` and require the fall-through `pc + 1`
  and the target `t` to carry the *same* annotation — the join condition at merge points;
* ordinary instructions require `pc + 1 < p.length` and `ann[pc+1]? = some (stepAbs ins a)`.

The checker is plain computable Lean (no `native_decide`); annotations are supplied by the
caller, so there is no fixpoint/liveness synthesis.

## Supported instruction subset

* constants / casts / stack admin / arithmetic / comparisons:
  `ldU64`, `ldConst128`, `ldU128`, `ldTrue`, `ldFalse`, `castU128`, `castU64`, `not`, `pop`,
  `add`, `sub`, `mul`, `div`, `lt`, `le`, `gt`, `ge`, `eq` (on `u64`/`u128`, `eq` also `bool`);
* locals: `copyLoc`, `moveLoc`, `stLoc`;
* references: `immBorrowLoc`, `mutBorrowLoc`, `immBorrowField`, `mutBorrowField`, `readRef`,
  `writeRef`, `freezeRef`;
* control: `brTrue`, `brFalse`, `branch`, `ret`, `abort`.

All other `Spec.Ins` constructors are rejected (`stepAbs` returns `none`).

## Typing rules of the borrow fragment

* `copyLoc i`: local `i` available, its type copyable (`u64`/`u128`/`bool`, or a reference,
  reflecting the machine's ability to copy references), and not exclusively borrowed;
* `moveLoc i`: local `i` available and unborrowed; the local becomes `none`;
* `stLoc i`: index `i` in the environment and unborrowed; the old entry may be `none`
  (reinitialization) or an unborrowed available local; writes the stack head's type;
* `immBorrowLoc i`: local `i` available with a borrowable type (`bal`/`acct`/`feed`/`market`/
  `coin`, exactly the machine's accepted kinds) and not exclusively borrowed; pushes
  `ref .imm t` and marks `i` shared;
* `mutBorrowLoc i`: local `i` available with type `bal` and unborrowed (the only kind the
  machine accepts); pushes `ref .mut .bal` and marks `i` exclusive;
* `immBorrowField k`: `ref m .obj → ref .imm .u64`; `mutBorrowField k`: `ref .mut .obj →
  ref .mut .u64`;
* `readRef`: `ref m t` with `t ∈ {u64, acct} → t`; `writeRef`: `ref .mut .u64 :: u64 :: ts →
  ts`; `freezeRef`: `ref .mut t` with `t ∈ {obj, acct, feed, market} → ref .imm t`.

Conflicts rejected: mutable borrow while any borrow is active, immutable borrow while an
exclusive borrow is active, reading/copying an exclusively borrowed local, moving/storing a
borrowed local, using a moved/uninitialized local.  Borrows are released by `release` once
the local's type no longer occurs as a reference target on the stack or in an available
local; this models the end of a borrow lifetime approximately.

## What is proved

* `step_sound`: from a state matching annotation `a` at `pc`, an accepted instruction either
  finishes `.done` at a `ret`, yields a state matching the successor annotation at an
  in-range `pc'`, or fails with an `AllowedErr`;
* `exec_sound` / `check_sound`: a checked program from a matching entry state with `Γ0`
  (and any fuel) either returns `.ok` at an in-range `ret` with a state matching the
  annotation there, or returns an allowed error: arithmetic overflow, an explicit `abort`
  code occurring in the program, `0x20005` (runtime field-reference index out of range of
  the modeled object), or `0xf0001` (fuel exhaustion);
* `check_no_abort` / `check_no_local_error`: in particular a checked program never fails
  with the stack-underflow code `0x20002`, the uninitialized-local code `0x20003`, or the
  balance code `0x2000b`, unless it explicitly aborts with that code;
* `addProgram_checks`: the `counter::add` bytecode of `Spec.addProgram` checks under an
  explicit annotation; `mutBorrowLoc_after_immBorrow_rejected`, `copyLoc_bal_rejected`,
  `copyLoc_after_moveLoc_rejected` are concrete rejection examples.

## Not modeled (limitations)

This is not the full Move bytecode verifier or borrow checker.  It does not model structs,
generics, abilities, visibility, object/table/framework calls, PTBs, loops' fixpoint
inference, or a real borrow graph with liveness and alias analysis.  Borrow state is a
per-local flag plus a type-occurrence-based release; `OpHas` deliberately lets `.obj` and
`.field k` (and other object-like operands) match references of either mutability because
the machine has no static mutability bit, and the `Copy` ability of references (including
mutable ones) follows `Spec.MoveVM`'s `CopyLoc` rather than source-level Move.  Field-index
validity is a runtime check (`0x20005`) rather than part of the type.  The soundness
theorem only excludes the listed error codes; it does not state termination (loops can run
out of fuel) nor memory/aliasing properties.
-/

namespace Spec
namespace CF

open Kit

/-! ## Types and abstract states -/

/-- Mutability of a modeled reference. -/
inductive Mut where
  | imm
  | mut
  deriving Repr, DecidableEq, Inhabited

/-- Abstract types of the modeled fragment: primitives, opaque borrowable value kinds,
the object reference target, and references. -/
inductive Ty where
  | u64
  | u128
  | bool
  | obj
  | bal
  | acct
  | feed
  | market
  | coin
  | ref (m : Mut) (t : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- Borrow status of a local. -/
inductive BState where
  | free
  | shared
  | excl
  deriving Repr, DecidableEq, Inhabited

/-- An available local: its type and its borrow status. -/
structure Loc where
  ty : Ty
  br : BState
  deriving Repr, DecidableEq, Inhabited

/-- A local environment: `none` = uninitialized (or moved out); `some l` = available. -/
abbrev Env := List (Option Loc)

/-- Abstract state before/after an instruction. -/
structure AbsState where
  stack : List Ty
  locals : Env
  deriving Repr, DecidableEq, Inhabited

/-! ## Concrete-to-abstract matching relations -/

/-- Operand typing relation. Several concrete operands are deliberately compatible with
both mutabilities of a reference (the machine has no static mutability bit); the
annotation, checked per program point, fixes the mutability the checker assumes. -/
inductive OpHas : Operand → Ty → Prop where
  | u64 (v) : OpHas (.u64 v) .u64
  | u128 (v) : OpHas (.u128 v) .u128
  | bool (b) : OpHas (.bool b) .bool
  | bal (x) : OpHas (.bal x) .bal
  | acctVal : OpHas .acctVal .acct
  | feedVal (p ts ma) : OpHas (.feedVal p ts ma) .feed
  | marketVal (s) : OpHas (.marketVal s) .market
  | coin (amt) : OpHas (.coin amt) .coin
  | objMut : OpHas .obj (.ref .mut .obj)
  | objImm : OpHas .obj (.ref .imm .obj)
  | fieldMut (k) : OpHas (.field k) (.ref .mut .u64)
  | fieldImm (k) : OpHas (.field k) (.ref .imm .u64)
  | balLocRefMut (i) : OpHas (.balLocRef i) (.ref .mut .bal)
  | balLocRefImm (i) : OpHas (.balLocRef i) (.ref .imm .bal)
  | acctRefMut : OpHas .acctRef (.ref .mut .acct)
  | acctRefImm : OpHas .acctRef (.ref .imm .acct)
  | feedRefMut : OpHas .feedRef (.ref .mut .feed)
  | feedRefImm : OpHas .feedRef (.ref .imm .feed)
  | marketRefMut : OpHas .marketRef (.ref .mut .market)
  | marketRefImm : OpHas .marketRef (.ref .imm .market)
  | coinRefMut (amt) : OpHas (.coinRef amt) (.ref .mut .coin)
  | coinRefImm (amt) : OpHas (.coinRef amt) (.ref .imm .coin)

/-- A concrete operand stack matches a list of abstract types (top first). -/
inductive StackHas : List Operand → List Ty → Prop
  | nil : StackHas [] []
  | cons {o t ty ts} : OpHas o ty → StackHas t ts → StackHas (o :: t) (ty :: ts)

/-- A concrete local list matches an abstract environment (same length; `none` accepts any
operand because an unavailable local may hold anything, including `.uninit`). -/
inductive LocalsHas : List Operand → Env → Prop
  | nil : LocalsHas [] []
  | unavail {o t ts} : LocalsHas t ts → LocalsHas (o :: t) (Option.none :: ts)
  | avail {o t ts ty br} : OpHas o ty → LocalsHas t ts → LocalsHas (o :: t) (Option.some ⟨ty, br⟩ :: ts)

/-- One concrete state matches an abstract state. Borrow flags are a checker-side discipline
and are not part of the semantic matching relation. -/
def MatchAbs (m : M) (a : AbsState) : Prop :=
  StackHas m.stack a.stack ∧ LocalsHas m.locals a.locals

/-! ## Inversion lemmas for `OpHas` -/

theorem OpHas.u64_inv {o : Operand} (h : OpHas o .u64) : ∃ v, o = .u64 v := by
  cases h with | u64 v => exact ⟨v, rfl⟩

theorem OpHas.u128_inv {o : Operand} (h : OpHas o .u128) : ∃ v, o = .u128 v := by
  cases h with | u128 v => exact ⟨v, rfl⟩

theorem OpHas.bool_inv {o : Operand} (h : OpHas o .bool) : ∃ v, o = .bool v := by
  cases h with | bool v => exact ⟨v, rfl⟩

theorem OpHas.bal_inv {o : Operand} (h : OpHas o .bal) : ∃ v, o = .bal v := by
  cases h with | bal v => exact ⟨v, rfl⟩

theorem OpHas.acct_inv {o : Operand} (h : OpHas o .acct) : o = .acctVal := by
  cases h; rfl

theorem OpHas.feed_inv {o : Operand} (h : OpHas o .feed) :
    ∃ p ts ma, o = .feedVal p ts ma := by
  cases h with | feedVal p ts ma => exact ⟨p, ts, ma, rfl⟩

theorem OpHas.market_inv {o : Operand} (h : OpHas o .market) :
    ∃ s, o = .marketVal s := by
  cases h with | marketVal s => exact ⟨s, rfl⟩

theorem OpHas.coin_inv {o : Operand} (h : OpHas o .coin) : ∃ amt, o = .coin amt := by
  cases h with | coin amt => exact ⟨amt, rfl⟩

theorem OpHas.obj_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .obj)) : o = .obj := by
  cases m <;> cases h <;> rfl

theorem OpHas.field_u64_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .u64)) :
    ∃ k, o = .field k := by
  cases m <;> cases h <;> exact ⟨_, rfl⟩

theorem OpHas.acctRef_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .acct)) :
    o = .acctRef := by
  cases m <;> cases h <;> rfl

theorem OpHas.feedRef_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .feed)) :
    o = .feedRef := by
  cases m <;> cases h <;> rfl

theorem OpHas.marketRef_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .market)) :
    o = .marketRef := by
  cases m <;> cases h <;> rfl

theorem OpHas.balRef_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .bal)) :
    ∃ j, o = .balLocRef j := by
  cases m <;> cases h <;> exact ⟨_, rfl⟩

theorem OpHas.coinRef_inv {o : Operand} {m : Mut} (h : OpHas o (.ref m .coin)) :
    ∃ a, o = .coinRef a := by
  cases m <;> cases h <;> exact ⟨_, rfl⟩

/-- No operand with a type is `.uninit`. -/
theorem OpHas.not_uninit {o : Operand} {ty : Ty} (h : OpHas o ty) : o ≠ .uninit := by
  intro he
  subst he
  cases h

theorem StackHas.head_inv {s : List Operand} {ty : Ty} {ts : List Ty}
    (h : StackHas s (ty :: ts)) :
    ∃ o t, s = o :: t ∧ OpHas o ty ∧ StackHas t ts := by
  cases h with
  | cons ho ht => exact ⟨_, _, rfl, ho, ht⟩

/-! ## Local environment lemmas -/

theorem LocalsHas.length {ml : List Operand} {al : Env} (h : LocalsHas ml al) :
    ml.length = al.length := by
  induction h with
  | nil => rfl
  | unavail _ ih => simp [ih]
  | avail _ _ ih => simp [ih]

theorem LocalsHas.get?_none {ml : List Operand} {al : Env} {i : Nat} (h : LocalsHas ml al)
    (he : al[i]? = some Option.none) : ∃ o, ml[i]? = some o := by
  induction h generalizing i with
  | nil => simp at he
  | unavail h ih =>
      rename_i o t ts
      cases i with
      | zero => exact ⟨o, rfl⟩
      | succ i => exact ih (by simpa using he)
  | avail ho h ih =>
      cases i with
      | zero => simp at he
      | succ i => exact ih (by simpa using he)

theorem LocalsHas.get?_some {ml : List Operand} {al : Env} {i : Nat} {ty : Ty} {br : BState}
    (h : LocalsHas ml al) (he : al[i]? = some (some ⟨ty, br⟩)) :
    ∃ o, ml[i]? = some o ∧ OpHas o ty := by
  induction h generalizing i with
  | nil => simp at he
  | unavail h ih =>
      rename_i o t ts
      cases i with
      | zero => simp at he
      | succ i =>
          simp only [List.getElem?_cons_succ] at he
          obtain ⟨o', ho', hty⟩ := ih he
          exact ⟨o', by simpa using ho', hty⟩
  | avail ho h ih =>
      rename_i o t ts ty0 br0
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          injection he with hty hbr
          subst hty
          exact ⟨o, rfl, ho⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at he
          obtain ⟨o', ho', hty⟩ := ih he
          exact ⟨o', by simpa using ho', hty⟩

theorem LocalsHas.set_none {ml : List Operand} {al : Env} {i : Nat} (h : LocalsHas ml al) :
    LocalsHas (ml.set i .uninit) (al.set i Option.none) := by
  induction h generalizing i with
  | nil => exact LocalsHas.nil
  | unavail h ih =>
      rename_i o t ts
      cases i with
      | zero => simp only [List.set_cons_zero]; exact LocalsHas.unavail h
      | succ i => simp only [List.set_cons_succ]; exact LocalsHas.unavail (ih (i := i))
  | avail ho h ih =>
      rename_i o t ts ty br
      cases i with
      | zero => simp only [List.set_cons_zero]; exact LocalsHas.unavail h
      | succ i => simp only [List.set_cons_succ]; exact LocalsHas.avail (o := o) (ty := ty) (br := br) ho (ih (i := i))

theorem LocalsHas.set_some {ml : List Operand} {al : Env} {i : Nat} {ty : Ty} {br : BState}
    {v : Operand} (h : LocalsHas ml al) (hv : OpHas v ty) :
    LocalsHas (ml.set i v) (al.set i (some ⟨ty, br⟩)) := by
  induction h generalizing i with
  | nil => exact LocalsHas.nil
  | unavail h ih =>
      rename_i o t ts
      cases i with
      | zero => simp only [List.set_cons_zero]; exact LocalsHas.avail (ty := ty) (br := br) hv h
      | succ i => simp only [List.set_cons_succ]; exact LocalsHas.unavail (ih (i := i))
  | avail ho h ih =>
      rename_i o t ts ty0 br0
      cases i with
      | zero => simp only [List.set_cons_zero]; exact LocalsHas.avail (ty := ty) (br := br) hv h
      | succ i => simp only [List.set_cons_succ]; exact LocalsHas.avail (o := o) (ty := ty0) (br := br0) ho (ih (i := i))

theorem LocalsHas.set_avail {ml : List Operand} {al : Env} {ty : Ty} {br : BState}
    {o : Operand} {i : Nat} (h : LocalsHas ml al) (hl : ∃ l : Loc, al[i]? = some (some l))
    (hm : ml[i]? = some o) (ho : OpHas o ty) :
    LocalsHas ml (al.set i (some ⟨ty, br⟩)) := by
  induction al generalizing ml i o ty br with
  | nil =>
      cases h
      obtain ⟨l, hl'⟩ := hl
      simp only [List.getElem?_nil] at hl'
      cases hl'
  | cons e ts ih =>
      cases h with
      | unavail h =>
          cases i with
          | zero =>
              obtain ⟨l, hl'⟩ := hl
              simp only [List.getElem?_cons_zero] at hl'
              cases hl'
          | succ i =>
              obtain ⟨l, hl'⟩ := hl
              simp only [List.getElem?_cons_succ] at hl' hm
              simp only [List.set_cons_succ]
              exact LocalsHas.unavail (ih h ⟨l, hl'⟩ hm ho)
      | avail ho0 h =>
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
              subst hm
              simp only [List.set_cons_zero]
              exact LocalsHas.avail (ty := ty) (br := br) ho h
          | succ i =>
              obtain ⟨l, hl'⟩ := hl
              simp only [List.getElem?_cons_succ] at hl' hm
              simp only [List.set_cons_succ]
              exact LocalsHas.avail ho0 (ih h ⟨l, hl'⟩ hm ho)

/-! ## Borrow state: predicates and release -/

/-- Copyable types: primitives and references (the machine copies references with `copyLoc`),
while the opaque resource-like value types are not copyable. -/
def isCopy : Ty → Bool
  | .u64 | .u128 | .bool => true
  | .ref _ _ => true
  | _ => false

/-- Types a local may have to be the target of `immBorrowLoc` (mirrors the machine). -/
def borrowable : Ty → Bool
  | .bal | .acct | .feed | .market | .coin => true
  | _ => false

/-- Reference target types `readRef` can read soundly (`u64` field refs and `.acctRef`). -/
def readable : Ty → Bool
  | .u64 | .acct => true
  | _ => false

/-- Reference target types `freezeRef` can freeze soundly. -/
def freezable : Ty → Bool
  | .obj | .acct | .feed | .market => true
  | _ => false

/-- Numeric operand types for arithmetic and comparisons. -/
def numTy : Ty → Bool
  | .u64 | .u128 => true
  | _ => false

/-- Primitive operand types for `eq`. -/
def primTy : Ty → Bool
  | .u64 | .u128 | .bool => true
  | _ => false

/-- Whether type `t` is a reference to `target`. -/
def tyHasRef (t : Ty) (target : Ty) : Bool :=
  match t with
  | .ref _ t' => decide (t' = target)
  | _ => false

/-- No reference to `target` occurs on the stack or in an available local. -/
def noRefTo (stk : List Ty) (env : Env) (target : Ty) : Bool :=
  stk.all (fun t => !tyHasRef t target) &&
  env.all (fun e => match e with
    | some l => !tyHasRef l.ty target
    | none => true)

/-- Borrow status of a local after dropping borrows that are no longer backed by a
reference of the local's type anywhere in the state. -/
def releaseBr (stk : List Ty) (env : Env) (l : Loc) : BState :=
  if l.br ≠ .free ∧ noRefTo stk env l.ty = true then .free else l.br

/-- Release one local entry against the full state. -/
def releaseEntry (stk : List Ty) (env : Env) : Option Loc → Option Loc
  | none => none
  | some l => some ⟨l.ty, releaseBr stk env l⟩

/-- Drop borrows whose type no longer appears as a reference type in the state. This models
the end of a borrow's lifetime once every reference to it has been consumed or overwritten. -/
def releaseEnv (stk : List Ty) (env : Env) : Env :=
  env.map (releaseEntry stk env)

/-- Release expired borrows from a state. -/
def release (a : AbsState) : AbsState :=
  { a with locals := releaseEnv a.stack a.locals }

theorem LocalsHas.mapReleaseEntry {ml : List Operand} {env : Env} {stk : List Ty} {env0 : Env}
    (h : LocalsHas ml env) : LocalsHas ml (env.map (releaseEntry stk env0)) := by
  induction h with
  | nil => exact LocalsHas.nil
  | unavail _ ih =>
      simp only [List.map]
      exact LocalsHas.unavail ih
  | avail ho _ ih =>
      simp only [List.map, releaseEntry]
      exact LocalsHas.avail ho ih

theorem LocalsHas.release {ml : List Operand} {a : AbsState} (h : LocalsHas ml a.locals) :
    LocalsHas ml (release a).locals :=
  LocalsHas.mapReleaseEntry (stk := a.stack) (env0 := a.locals) h

theorem MatchAbs.release {m : M} {a : AbsState} (h : MatchAbs m a) : MatchAbs m (release a) := by
  obtain ⟨hs, hl⟩ := h
  exact ⟨hs, LocalsHas.release hl⟩

/-! ## Abstract transformers -/

/-- Push a constant of type `t`. -/
def stepLd (t : Ty) (a : AbsState) : Option AbsState :=
  some (release { a with stack := t :: a.stack })

/-- Unary type-changing instruction (casts and `not`). -/
def stepCast (src dst : Ty) (a : AbsState) : Option AbsState :=
  match a.stack with
  | t :: ts => if t = src then some (release { a with stack := dst :: ts }) else none
  | [] => none

/-- `pop`. -/
def stepPop (a : AbsState) : Option AbsState :=
  match a.stack with
  | _ :: ts => some (release { a with stack := ts })
  | [] => none

/-- Binary homogeneous instruction: two equal types accepted by `allowed`, result `res t`. -/
def stepBinG (allowed : Ty → Bool) (res : Ty → Ty) (a : AbsState) : Option AbsState :=
  match a.stack with
  | t :: t2 :: ts =>
      if t = t2 ∧ allowed t = true then some (release { a with stack := res t :: ts }) else none
  | _ => none

/-- Borrow status of a local entry as seen by `stLoc`. -/
def envBr : Option Loc → BState
  | none => .free
  | some l => l.br

def stepCopyLoc (i : Nat) (a : AbsState) : Option AbsState :=
  match a.locals[i]? with
  | some (some l) =>
      if isCopy l.ty = true ∧ l.br ≠ .excl then
        some (release { a with stack := l.ty :: a.stack })
      else none
  | _ => none

def stepMoveLoc (i : Nat) (a : AbsState) : Option AbsState :=
  match a.locals[i]? with
  | some (some l) =>
      if l.br = .free then
        some (release { a with stack := l.ty :: a.stack, locals := a.locals.set i Option.none })
      else none
  | _ => none

def stepStLoc (i : Nat) (a : AbsState) : Option AbsState :=
  match a.stack, a.locals[i]? with
  | t :: ts, some e =>
      if envBr e = .free then
        some (release { a with stack := ts, locals := a.locals.set i (some ⟨t, .free⟩) })
      else none
  | _, _ => none

def stepImmBorrowLoc (i : Nat) (a : AbsState) : Option AbsState :=
  match a.locals[i]? with
  | some (some l) =>
      if borrowable l.ty = true ∧ l.br ≠ .excl then
        some (release { a with stack := .ref .imm l.ty :: a.stack,
                                locals := a.locals.set i (some ⟨l.ty, .shared⟩) })
      else none
  | _ => none

def stepMutBorrowLoc (i : Nat) (a : AbsState) : Option AbsState :=
  match a.locals[i]? with
  | some (some l) =>
      if l.ty = .bal ∧ l.br = .free then
        some (release { a with stack := .ref .mut .bal :: a.stack,
                                locals := a.locals.set i (some ⟨.bal, .excl⟩) })
      else none
  | _ => none

def stepImmBorrowField (_k : Nat) (a : AbsState) : Option AbsState :=
  match a.stack with
  | .ref _ .obj :: ts => some (release { a with stack := .ref .imm .u64 :: ts })
  | _ => none

def stepMutBorrowField (_k : Nat) (a : AbsState) : Option AbsState :=
  match a.stack with
  | .ref .mut .obj :: ts => some (release { a with stack := .ref .mut .u64 :: ts })
  | _ => none

def stepReadRef (a : AbsState) : Option AbsState :=
  match a.stack with
  | .ref _ t :: ts => if readable t = true then some (release { a with stack := t :: ts }) else none
  | _ => none

def stepWriteRef (a : AbsState) : Option AbsState :=
  match a.stack with
  | .ref .mut .u64 :: .u64 :: ts => some (release { a with stack := ts })
  | _ => none

def stepFreezeRef (a : AbsState) : Option AbsState :=
  match a.stack with
  | .ref .mut t :: ts =>
      if freezable t = true then some (release { a with stack := .ref .imm t :: ts }) else none
  | _ => none

/-- The abstract transformer of a non-control instruction. `none` means the instruction is
not accepted at this abstract state (or is a control instruction handled by `checkAt`). -/
def stepAbs : Ins → AbsState → Option AbsState
  | .ldU64 _ => stepLd .u64
  | .ldConst128 _ => stepLd .u128
  | .ldU128 _ => stepLd .u128
  | .ldTrue => stepLd .bool
  | .ldFalse => stepLd .bool
  | .castU128 => stepCast .u64 .u128
  | .castU64 => stepCast .u128 .u64
  | .not => stepCast .bool .bool
  | .pop => stepPop
  | .add => stepBinG numTy (fun t => t)
  | .sub => stepBinG numTy (fun t => t)
  | .mul => stepBinG numTy (fun t => t)
  | .div => stepBinG numTy (fun t => t)
  | .lt => stepBinG numTy (fun _ => .bool)
  | .le => stepBinG numTy (fun _ => .bool)
  | .gt => stepBinG numTy (fun _ => .bool)
  | .ge => stepBinG numTy (fun _ => .bool)
  | .eq => stepBinG primTy (fun _ => .bool)
  | .copyLoc i => stepCopyLoc i
  | .moveLoc i => stepMoveLoc i
  | .stLoc i => stepStLoc i
  | .immBorrowLoc i => stepImmBorrowLoc i
  | .mutBorrowLoc i => stepMutBorrowLoc i
  | .immBorrowField k => stepImmBorrowField k
  | .mutBorrowField k => stepMutBorrowField k
  | .readRef => stepReadRef
  | .writeRef => stepWriteRef
  | .freezeRef => stepFreezeRef
  | _ => fun _ => none

/-! ## Characterizations of the transformers -/

theorem stepCast_char {src dst : Ty} {a a'} (h : stepCast src dst a = some a') :
    ∃ ts, a.stack = src :: ts ∧ a' = release { a with stack := dst :: ts } := by
  simp only [stepCast] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · simp only [hstk] at h
    by_cases hc : t = src
    · rw [ite_eq_left hc] at h
      injection h with hh
      exact ⟨ts, by rw [hc], hh.symm⟩
    · rw [ite_eq_right hc] at h; cases h

theorem stepPop_char {a a'} (h : stepPop a = some a') :
    ∃ ty ts, a.stack = ty :: ts ∧ a' = release { a with stack := ts } := by
  simp only [stepPop] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · simp only [hstk] at h
    injection h with hh
    exact ⟨t, ts, rfl, hh.symm⟩

theorem stepBinG_char {allowed : Ty → Bool} {res : Ty → Ty} {a a'}
    (h : stepBinG allowed res a = some a') :
    ∃ t ts, a.stack = t :: t :: ts ∧ allowed t = true ∧
      a' = release { a with stack := res t :: ts } := by
  simp only [stepBinG] at h
  rcases hstk : a.stack with _ | ⟨t1, ts1⟩
  · simp only [hstk] at h; cases h
  · rcases hts : ts1 with _ | ⟨t2, ts2⟩
    · simp only [hstk, hts] at h; cases h
    · simp only [hstk, hts] at h
      by_cases hc : t1 = t2 ∧ allowed t1 = true
      · rw [ite_eq_left hc] at h
        injection h with hh
        exact ⟨t1, ts2, by rw [← hc.1], hc.2, hh.symm⟩
      · rw [ite_eq_right hc] at h; cases h

theorem stepCopyLoc_char {i : Nat} {a a'} (h : stepCopyLoc i a = some a') :
    ∃ l : Loc, a.locals[i]? = some (some l) ∧ isCopy l.ty = true ∧ l.br ≠ .excl ∧
      a' = release { a with stack := l.ty :: a.stack } := by
  simp only [stepCopyLoc] at h
  rcases hl : a.locals[i]? with _ | e
  · simp only [hl] at h; cases h
  · rcases e with _ | l
    · simp only [hl] at h; cases h
    · simp only [hl] at h
      by_cases hc : isCopy l.ty = true ∧ l.br ≠ .excl
      · rw [ite_eq_left hc] at h
        injection h with hh
        exact ⟨l, rfl, hc.1, hc.2, hh.symm⟩
      · rw [ite_eq_right hc] at h; cases h

theorem stepMoveLoc_char {i : Nat} {a a'} (h : stepMoveLoc i a = some a') :
    ∃ l : Loc, a.locals[i]? = some (some l) ∧ l.br = .free ∧
      a' = release { a with stack := l.ty :: a.stack, locals := a.locals.set i Option.none } := by
  simp only [stepMoveLoc] at h
  rcases hl : a.locals[i]? with _ | e
  · simp only [hl] at h; cases h
  · rcases e with _ | l
    · simp only [hl] at h; cases h
    · simp only [hl] at h
      by_cases hc : l.br = .free
      · rw [ite_eq_left hc] at h
        injection h with hh
        exact ⟨l, rfl, hc, hh.symm⟩
      · rw [ite_eq_right hc] at h; cases h

theorem stepStLoc_char {i : Nat} {a a'} (h : stepStLoc i a = some a') :
    ∃ t ts e, a.stack = t :: ts ∧ a.locals[i]? = some e ∧ envBr e = .free ∧
      a' = release { a with stack := ts, locals := a.locals.set i (some ⟨t, .free⟩) } := by
  simp only [stepStLoc] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · rcases hl : a.locals[i]? with _ | e
    · simp only [hstk, hl] at h; cases h
    · simp only [hstk, hl] at h
      by_cases hc : envBr e = .free
      · rw [ite_eq_left hc] at h
        injection h with hh
        exact ⟨t, ts, e, rfl, rfl, hc, hh.symm⟩
      · rw [ite_eq_right hc] at h; cases h

theorem stepImmBorrowLoc_char {i : Nat} {a a'}
    (h : stepImmBorrowLoc i a = some a') :
    ∃ l : Loc, a.locals[i]? = some (some l) ∧ borrowable l.ty = true ∧ l.br ≠ .excl ∧
      a' = release { a with stack := .ref .imm l.ty :: a.stack,
                             locals := a.locals.set i (some ⟨l.ty, .shared⟩) } := by
  simp only [stepImmBorrowLoc] at h
  rcases hl : a.locals[i]? with _ | e
  · simp only [hl] at h; cases h
  · rcases e with _ | l
    · simp only [hl] at h; cases h
    · simp only [hl] at h
      by_cases hc : borrowable l.ty = true ∧ l.br ≠ .excl
      · rw [ite_eq_left hc] at h
        injection h with hh
        exact ⟨l, rfl, hc.1, hc.2, hh.symm⟩
      · rw [ite_eq_right hc] at h; cases h

theorem stepMutBorrowLoc_char {i : Nat} {a a'}
    (h : stepMutBorrowLoc i a = some a') :
    ∃ l : Loc, a.locals[i]? = some (some l) ∧ l.ty = .bal ∧ l.br = .free ∧
      a' = release { a with stack := .ref .mut .bal :: a.stack,
                             locals := a.locals.set i (some ⟨.bal, .excl⟩) } := by
  simp only [stepMutBorrowLoc] at h
  rcases hl : a.locals[i]? with _ | e
  · simp only [hl] at h; cases h
  · rcases e with _ | l
    · simp only [hl] at h; cases h
    · simp only [hl] at h
      by_cases hc : l.ty = .bal ∧ l.br = .free
      · rw [ite_eq_left hc] at h
        injection h with hh
        exact ⟨l, rfl, hc.1, hc.2, hh.symm⟩
      · rw [ite_eq_right hc] at h; cases h

theorem stepImmBorrowField_char {k : Nat} {a a'}
    (h : stepImmBorrowField k a = some a') :
    ∃ m ts, a.stack = .ref m .obj :: ts ∧
      a' = release { a with stack := .ref .imm .u64 :: ts } := by
  simp only [stepImmBorrowField] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · cases t with
    | ref m t' =>
        cases t' with
        | obj =>
            simp only [hstk] at h
            injection h with hh
            exact ⟨m, ts, rfl, hh.symm⟩
        | _ => simp only [hstk] at h; cases h
    | _ => simp only [hstk] at h; cases h

theorem stepMutBorrowField_char {k : Nat} {a a'}
    (h : stepMutBorrowField k a = some a') :
    ∃ ts, a.stack = .ref .mut .obj :: ts ∧
      a' = release { a with stack := .ref .mut .u64 :: ts } := by
  simp only [stepMutBorrowField] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · cases t with
    | ref m t' =>
        cases m with
        | imm => cases t' <;> (simp only [hstk] at h; cases h)
        | «mut» =>
            cases t' with
            | obj =>
                simp only [hstk] at h
                injection h with hh
                exact ⟨ts, rfl, hh.symm⟩
            | _ => simp only [hstk] at h; cases h
    | _ => simp only [hstk] at h; cases h

theorem stepReadRef_char {a a'} (h : stepReadRef a = some a') :
    ∃ m t ts, a.stack = .ref m t :: ts ∧ readable t = true ∧
      a' = release { a with stack := t :: ts } := by
  simp only [stepReadRef] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · cases t with
    | ref m t' =>
        simp only [hstk] at h
        by_cases hc : readable t' = true
        · rw [ite_eq_left hc] at h
          injection h with hh
          exact ⟨m, t', ts, rfl, hc, hh.symm⟩
        · rw [ite_eq_right hc] at h; cases h
    | _ => simp only [hstk] at h; cases h

theorem stepWriteRef_char {a a'} (h : stepWriteRef a = some a') :
    ∃ ts, a.stack = .ref .mut .u64 :: .u64 :: ts ∧
      a' = release { a with stack := ts } := by
  simp only [stepWriteRef] at h
  rcases hstk : a.stack with _ | ⟨t1, ts1⟩
  · simp only [hstk] at h; cases h
  · rcases hts1 : ts1 with _ | ⟨t2, ts2⟩
    · simp only [hstk, hts1] at h; cases h
    · cases t1 with
      | ref m t' =>
          cases m with
          | imm => cases t' <;> (simp only [hstk, hts1] at h; cases h)
          | «mut» =>
              cases t' with
              | u64 =>
                  cases t2 with
                  | u64 =>
                      simp only [hstk, hts1] at h
                      injection h with hh
                      exact ⟨ts2, rfl, hh.symm⟩
                  | _ => simp only [hstk, hts1] at h; cases h
              | _ => simp only [hstk, hts1] at h; cases h
      | _ => simp only [hstk, hts1] at h; cases h

theorem stepFreezeRef_char {a a'} (h : stepFreezeRef a = some a') :
    ∃ t ts, a.stack = .ref .mut t :: ts ∧ freezable t = true ∧
      a' = release { a with stack := .ref .imm t :: ts } := by
  simp only [stepFreezeRef] at h
  rcases hstk : a.stack with _ | ⟨t, ts⟩
  · simp only [hstk] at h; cases h
  · cases t with
    | ref m t' =>
        cases m with
        | imm => simp only [hstk] at h; cases h
        | «mut» =>
            simp only [hstk] at h
            by_cases hc : freezable t' = true
            · rw [ite_eq_left hc] at h
              injection h with hh
              exact ⟨t', ts, rfl, hc, hh.symm⟩
            · rw [ite_eq_right hc] at h; cases h
    | _ => simp only [hstk] at h; cases h

/-! ## The control-flow-aware checker -/

/-- Typing rule for `brTrue`/`brFalse`: pop a `bool`; the fall-through and the branch target
must both carry the same annotated state (join consistency). -/
def brCheck (p : List Ins) (ann : List AbsState) (pc t : Nat) : Bool :=
  match ann[pc]? with
  | none => false
  | some a =>
      match a.stack with
      | .bool :: ts =>
          let a' := release { a with stack := ts }
          decide (t < p.length) && decide (pc + 1 < p.length) &&
            decide (ann[t]? = some a') && decide (ann[pc + 1]? = some a')
      | _ => false

/-- Check the instruction at `pc` against the annotation list `ann`. -/
def checkAt (p : List Ins) (ann : List AbsState) (pc : Nat) : Bool :=
  match p[pc]? with
  | none => true
  | some ins =>
      match ins with
      | .ret => true
      | .abort _ => true
      | .branch t => decide (t < p.length) && decide (ann[t]? = ann[pc]?)
      | .brTrue t => brCheck p ann pc t
      | .brFalse t => brCheck p ann pc t
      | ins =>
          match ann[pc]? with
          | none => false
          | some a =>
              match stepAbs ins a with
              | none => false
              | some a' => decide (pc + 1 < p.length) && decide (ann[pc + 1]? = some a')

/-- The whole-program checker: `ann` must have one state per instruction, start at `Γ0`,
and every instruction must be locally accepted with consistent successor annotations. -/
def check (p : List Ins) (Γ0 : AbsState) (ann : List AbsState) : Bool :=
  decide (ann.length = p.length) && decide (ann[0]? = some Γ0) &&
    (List.range p.length).all (fun pc => checkAt p ann pc)

/-! ## Soundness of one step -/

/-- Errors a well-typed run may produce: arithmetic overflow, an explicit `abort` code that
occurs in the program, the runtime field-reference-out-of-range code `0x20005`, or fuel
exhaustion `0xf0001`. -/
def AllowedErr (p : List Ins) (e : Err) : Prop :=
  e = .arithmeticOverflow ∨
  (∃ c, (.abort c) ∈ p ∧ e = .moveAbort c) ∨
  e = .moveAbort 0x20005 ∨
  e = .moveAbort 0xf0001

/-- One-step soundness conclusion. -/
def StepGood (p : List Ins) (ann : List AbsState) (pc : Nat) (a : AbsState) (m : M) : Prop :=
  (∃ m', step p m = .done m' ∧ m'.pc = pc ∧ p[pc]? = some .ret ∧ MatchAbs m' a) ∨
  (∃ m', step p m = .yield m' ∧ m'.pc < p.length ∧
        ∃ a', ann[m'.pc]? = some a' ∧ MatchAbs m' a') ∨
  (∃ e, step p m = .err e ∧ AllowedErr p e)

theorem err_good {p : List Ins} {ann : List AbsState} {pc : Nat} {a : AbsState} {m : M} {e : Err}
    (hstep : step p m = .err e) (h : AllowedErr p e) : StepGood p ann pc a m :=
  Or.inr (Or.inr ⟨e, hstep, h⟩)

/-- Package a regular yield step: the concrete successor matches the release-normalised
transformer output. -/
theorem yield_good {p : List Ins} {ann : List AbsState} {pc : Nat} {a : AbsState} {m m' : M}
    {raw : AbsState}
    (hstep : step p m = .yield m') (hmpc' : m'.pc = pc + 1)
    (hnext : pc + 1 < p.length) (hann : ann[pc + 1]? = some (release raw))
    (hst : StackHas m'.stack raw.stack) (hloc : LocalsHas m'.locals raw.locals) :
    StepGood p ann pc a m := by
  refine Or.inr (Or.inl ⟨m', hstep, ?_, release raw, ?_, ?_⟩)
  · rw [hmpc']; exact hnext
  · rw [hmpc']; exact hann
  · exact ⟨hst, LocalsHas.release hloc⟩

theorem numTy_cases {t : Ty} (h : numTy t = true) : t = .u64 ∨ t = .u128 := by
  cases t <;> simp_all [numTy]

theorem primTy_cases {t : Ty} (h : primTy t = true) : t = .u64 ∨ t = .u128 ∨ t = .bool := by
  cases t <;> simp_all [primTy]

theorem readable_cases {t : Ty} (h : readable t = true) : t = .u64 ∨ t = .acct := by
  cases t <;> simp_all [readable]

theorem freezable_cases {t : Ty} (h : freezable t = true) :
    t = .obj ∨ t = .acct ∨ t = .feed ∨ t = .market := by
  cases t <;> simp_all [freezable]

theorem borrowable_cases {t : Ty} (h : borrowable t = true) :
    t = .bal ∨ t = .acct ∨ t = .feed ∨ t = .market ∨ t = .coin := by
  cases t <;> simp_all [borrowable]

/-- Concrete step of `copyLoc` on a non-uninitialized local. -/
theorem copyLoc_step {p : List Ins} {m : M} {i : Nat} {o : Operand}
    (hlook : p[m.pc]? = some (.copyLoc i)) (hml : m.locals[i]? = some o) (hne : o ≠ .uninit) :
    step p m = .yield { m with stack := o :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hlook]
  rw [hml]
  split
  · rename_i heq
    cases heq
  · rename_i _ b
    injection b with h
    exact absurd h hne
  · rename_i _ a _ c
    injection c with h
    subst h
    rfl

/-- Concrete step of `moveLoc` on a non-uninitialized local. -/
theorem moveLoc_step {p : List Ins} {m : M} {i : Nat} {o : Operand}
    (hlook : p[m.pc]? = some (.moveLoc i)) (hml : m.locals[i]? = some o) (hne : o ≠ .uninit) :
    step p m = .yield { m with stack := o :: m.stack, locals := m.locals.set i .uninit,
                               pc := m.pc + 1 } := by
  simp only [step, hlook]
  rw [hml]
  split
  · rename_i heq
    cases heq
  · rename_i _ b
    injection b with h
    exact absurd h hne
  · rename_i _ a _ c
    injection c with h
    subst h
    rfl

theorem stepAbs_ldU64 (v : UInt64) (a : AbsState) :
    stepAbs (.ldU64 v) a = some (release { a with stack := .u64 :: a.stack }) := rfl

theorem stepAbs_ldConst128 (v : U128) (a : AbsState) :
    stepAbs (.ldConst128 v) a = some (release { a with stack := .u128 :: a.stack }) := rfl

theorem stepAbs_ldU128 (v : U128) (a : AbsState) :
    stepAbs (.ldU128 v) a = some (release { a with stack := .u128 :: a.stack }) := rfl

theorem stepAbs_ldTrue (a : AbsState) :
    stepAbs .ldTrue a = some (release { a with stack := .bool :: a.stack }) := rfl

theorem stepAbs_ldFalse (a : AbsState) :
    stepAbs .ldFalse a = some (release { a with stack := .bool :: a.stack }) := rfl

theorem stepAbs_castU128 (a : AbsState) : stepAbs .castU128 a = stepCast .u64 .u128 a := rfl
theorem stepAbs_castU64 (a : AbsState) : stepAbs .castU64 a = stepCast .u128 .u64 a := rfl
theorem stepAbs_not (a : AbsState) : stepAbs .not a = stepCast .bool .bool a := rfl
theorem stepAbs_pop (a : AbsState) : stepAbs .pop a = stepPop a := rfl
theorem stepAbs_add (a : AbsState) : stepAbs .add a = stepBinG numTy (fun t => t) a := rfl
theorem stepAbs_sub (a : AbsState) : stepAbs .sub a = stepBinG numTy (fun t => t) a := rfl
theorem stepAbs_mul (a : AbsState) : stepAbs .mul a = stepBinG numTy (fun t => t) a := rfl
theorem stepAbs_div (a : AbsState) : stepAbs .div a = stepBinG numTy (fun t => t) a := rfl
theorem stepAbs_lt (a : AbsState) : stepAbs .lt a = stepBinG numTy (fun _ => .bool) a := rfl
theorem stepAbs_le (a : AbsState) : stepAbs .le a = stepBinG numTy (fun _ => .bool) a := rfl
theorem stepAbs_gt (a : AbsState) : stepAbs .gt a = stepBinG numTy (fun _ => .bool) a := rfl
theorem stepAbs_ge (a : AbsState) : stepAbs .ge a = stepBinG numTy (fun _ => .bool) a := rfl
theorem stepAbs_eq (a : AbsState) : stepAbs .eq a = stepBinG primTy (fun _ => .bool) a := rfl
theorem stepAbs_copyLoc (i : Nat) (a : AbsState) : stepAbs (.copyLoc i) a = stepCopyLoc i a := rfl
theorem stepAbs_moveLoc (i : Nat) (a : AbsState) : stepAbs (.moveLoc i) a = stepMoveLoc i a := rfl
theorem stepAbs_stLoc (i : Nat) (a : AbsState) : stepAbs (.stLoc i) a = stepStLoc i a := rfl
theorem stepAbs_immBorrowLoc (i : Nat) (a : AbsState) :
    stepAbs (.immBorrowLoc i) a = stepImmBorrowLoc i a := rfl
theorem stepAbs_mutBorrowLoc (i : Nat) (a : AbsState) :
    stepAbs (.mutBorrowLoc i) a = stepMutBorrowLoc i a := rfl
theorem stepAbs_immBorrowField (k : Nat) (a : AbsState) :
    stepAbs (.immBorrowField k) a = stepImmBorrowField k a := rfl
theorem stepAbs_mutBorrowField (k : Nat) (a : AbsState) :
    stepAbs (.mutBorrowField k) a = stepMutBorrowField k a := rfl
theorem stepAbs_readRef (a : AbsState) : stepAbs .readRef a = stepReadRef a := rfl
theorem stepAbs_writeRef (a : AbsState) : stepAbs .writeRef a = stepWriteRef a := rfl
theorem stepAbs_freezeRef (a : AbsState) : stepAbs .freezeRef a = stepFreezeRef a := rfl

theorem step_sound (p : List Ins) (ann : List AbsState) (pc : Nat) (ins : Ins) (a : AbsState)
    (m : M) (hlook : p[pc]? = some ins) (hcheck : checkAt p ann pc = true)
    (hann : ann[pc]? = some a) (hmpc : m.pc = pc) (hm : MatchAbs m a) :
    StepGood p ann pc a m := by
  obtain ⟨hst, hloc⟩ := hm
  cases ins with
  | ret =>
      refine Or.inl ⟨m, ?_, hmpc, hlook, ⟨hst, hloc⟩⟩
      simp only [step, hmpc, hlook]
  | abort c =>
      refine Or.inr (Or.inr ⟨.moveAbort c, ?_, Or.inr (Or.inl ⟨c, List.mem_of_getElem? hlook, rfl⟩)⟩)
      simp only [step, hmpc, hlook]
  | branch t =>
      simp only [checkAt, hlook, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨ht, hannT⟩ := hcheck
      refine Or.inr (Or.inl ⟨{ m with pc := t }, ?_, ht, ⟨a, by rw [hannT, hann], ⟨hst, hloc⟩⟩⟩)
      simp only [step, hmpc, hlook]
  | brTrue t =>
      simp only [checkAt, hlook, brCheck, hann] at hcheck
      rcases hstk : a.stack with _ | ⟨ty, ts⟩
      · simp [hstk] at hcheck
      · cases ty with
        | bool =>
            simp only [hstk, Bool.and_eq_true, decide_eq_true_eq] at hcheck
            obtain ⟨⟨⟨ht, hnext⟩, hannT⟩, hannF⟩ := hcheck
            rw [hstk] at hst
            obtain ⟨o, rest, hms, ho, htS⟩ := StackHas.head_inv hst
            obtain ⟨b, rfl⟩ := OpHas.bool_inv ho
            cases b with
            | true =>
                refine Or.inr (Or.inl ⟨{ m with stack := rest, pc := t }, ?_, ht,
                  ⟨release { a with stack := ts }, hannT,
                   ⟨htS, LocalsHas.mapReleaseEntry (stk := ts) (env0 := a.locals) hloc⟩⟩⟩)
                simp [step, hmpc, hlook, hms]
            | false =>
                refine Or.inr (Or.inl ⟨{ m with stack := rest, pc := m.pc + 1 }, ?_, ?_,
                  ⟨release { a with stack := ts }, ?_,
                   ⟨htS, LocalsHas.mapReleaseEntry (stk := ts) (env0 := a.locals) hloc⟩⟩⟩)
                · simp [step, hmpc, hlook, hms]
                · simp only [hmpc]; exact hnext
                · simp only [hmpc]; exact hannF
        | _ => simp [hstk] at hcheck
  | brFalse t =>
      simp only [checkAt, hlook, brCheck, hann] at hcheck
      rcases hstk : a.stack with _ | ⟨ty, ts⟩
      · simp [hstk] at hcheck
      · cases ty with
        | bool =>
            simp only [hstk, Bool.and_eq_true, decide_eq_true_eq] at hcheck
            obtain ⟨⟨⟨ht, hnext⟩, hannT⟩, hannF⟩ := hcheck
            rw [hstk] at hst
            obtain ⟨o, rest, hms, ho, htS⟩ := StackHas.head_inv hst
            obtain ⟨b, rfl⟩ := OpHas.bool_inv ho
            cases b with
            | false =>
                refine Or.inr (Or.inl ⟨{ m with stack := rest, pc := t }, ?_, ht,
                  ⟨release { a with stack := ts }, hannT,
                   ⟨htS, LocalsHas.mapReleaseEntry (stk := ts) (env0 := a.locals) hloc⟩⟩⟩)
                simp [step, hmpc, hlook, hms]
            | true =>
                refine Or.inr (Or.inl ⟨{ m with stack := rest, pc := m.pc + 1 }, ?_, ?_,
                  ⟨release { a with stack := ts }, ?_,
                   ⟨htS, LocalsHas.mapReleaseEntry (stk := ts) (env0 := a.locals) hloc⟩⟩⟩)
                · simp [step, hmpc, hlook, hms]
                · simp only [hmpc]; exact hnext
                · simp only [hmpc]; exact hannF
        | _ => simp [hstk] at hcheck
  | ldU64 v =>
      simp only [checkAt, hlook, hann] at hcheck
      rw [stepAbs_ldU64] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨hnext, hannNext⟩ := hcheck
      apply yield_good (a := a) (raw := { a with stack := .u64 :: a.stack })
        (m' := { m with stack := .u64 v :: m.stack, pc := m.pc + 1 })
      · simp only [step, hmpc, hlook]
      · simp only [hmpc]
      · exact hnext
      · exact hannNext
      · exact StackHas.cons (OpHas.u64 _) hst
      · exact hloc
  | ldConst128 v =>
      simp only [checkAt, hlook, hann] at hcheck
      rw [stepAbs_ldConst128] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨hnext, hannNext⟩ := hcheck
      apply yield_good (a := a) (raw := { a with stack := .u128 :: a.stack })
        (m' := { m with stack := .u128 v :: m.stack, pc := m.pc + 1 })
      · simp only [step, hmpc, hlook]
      · simp only [hmpc]
      · exact hnext
      · exact hannNext
      · exact StackHas.cons (OpHas.u128 _) hst
      · exact hloc
  | ldU128 v =>
      simp only [checkAt, hlook, hann] at hcheck
      rw [stepAbs_ldU128] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨hnext, hannNext⟩ := hcheck
      apply yield_good (a := a) (raw := { a with stack := .u128 :: a.stack })
        (m' := { m with stack := .u128 v :: m.stack, pc := m.pc + 1 })
      · simp only [step, hmpc, hlook]
      · simp only [hmpc]
      · exact hnext
      · exact hannNext
      · exact StackHas.cons (OpHas.u128 _) hst
      · exact hloc
  | ldTrue =>
      simp only [checkAt, hlook, hann] at hcheck
      rw [stepAbs_ldTrue] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨hnext, hannNext⟩ := hcheck
      apply yield_good (a := a) (raw := { a with stack := .bool :: a.stack })
        (m' := { m with stack := .bool true :: m.stack, pc := m.pc + 1 })
      · simp only [step, hmpc, hlook]
      · simp only [hmpc]
      · exact hnext
      · exact hannNext
      · exact StackHas.cons (OpHas.bool _) hst
      · exact hloc
  | ldFalse =>
      simp only [checkAt, hlook, hann] at hcheck
      rw [stepAbs_ldFalse] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨hnext, hannNext⟩ := hcheck
      apply yield_good (a := a) (raw := { a with stack := .bool :: a.stack })
        (m' := { m with stack := .bool false :: m.stack, pc := m.pc + 1 })
      · simp only [step, hmpc, hlook]
      · simp only [hmpc]
      · exact hnext
      · exact hannNext
      · exact StackHas.cons (OpHas.bool _) hst
      · exact hloc
  | castU128 =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .castU128 a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_castU128] at hs
          obtain ⟨ts, hstk, ha'⟩ := stepCast_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, t, hms, ho, ht⟩ := StackHas.head_inv hst
          obtain ⟨x, rfl⟩ := OpHas.u64_inv ho
          apply yield_good (a := a) (raw := { a with stack := .u128 :: ts })
            (m' := { m with stack := .u128 (U128.ofU64 x) :: t, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons (OpHas.u128 _) ht
          · exact hloc
  | castU64 =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .castU64 a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_castU64] at hs
          obtain ⟨ts, hstk, ha'⟩ := stepCast_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, t, hms, ho, ht⟩ := StackHas.head_inv hst
          obtain ⟨x, rfl⟩ := OpHas.u128_inv ho
          apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
            (m' := { m with stack := .u64 (U128.toU64 x) :: t, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons (OpHas.u64 _) ht
          · exact hloc
  | not =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .not a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_not] at hs
          obtain ⟨ts, hstk, ha'⟩ := stepCast_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, t, hms, ho, ht⟩ := StackHas.head_inv hst
          obtain ⟨x, rfl⟩ := OpHas.bool_inv ho
          apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
            (m' := { m with stack := .bool (!x) :: t, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons (OpHas.bool _) ht
          · exact hloc
  | pop =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .pop a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_pop] at hs
          obtain ⟨_, ts, hstk, ha'⟩ := stepPop_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, t, hms, _, ht⟩ := StackHas.head_inv hst
          apply yield_good (a := a) (raw := { a with stack := ts })
            (m' := { m with stack := t, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact ht
          · exact hloc
  | add =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .add a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_add] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            by_cases hov : x + b < x
            · refine err_good ?_ (Or.inl rfl)
              simp only [step, hmpc, hlook, hms, ite_eq_left hov]
            · apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
                (m' := { m with stack := .u64 (x + b) :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_right hov]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u64 _) ht
              · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            by_cases hov : U128.addOverflow x b = true
            · refine err_good ?_ (Or.inl rfl)
              simp only [step, hmpc, hlook, hms, ite_eq_left hov]
            · apply yield_good (a := a) (raw := { a with stack := .u128 :: ts })
                (m' := { m with stack := .u128 (U128.add x b) :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_right hov]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u128 _) ht
              · exact hloc
  | sub =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .sub a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_sub] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            by_cases hov : x < b
            · refine err_good ?_ (Or.inl rfl)
              simp only [step, hmpc, hlook, hms, ite_eq_left hov]
            · apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
                (m' := { m with stack := .u64 (x - b) :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_right hov]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u64 _) ht
              · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            by_cases hov : U128.subOverflow x b = true
            · refine err_good ?_ (Or.inl rfl)
              simp only [step, hmpc, hlook, hms, ite_eq_left hov]
            · apply yield_good (a := a) (raw := { a with stack := .u128 :: ts })
                (m' := { m with stack := .u128 (U128.sub x b) :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_right hov]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u128 _) ht
              · exact hloc
  | mul =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .mul a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_mul] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            cases h0 : (x == 0) with
            | true =>
                apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
                  (m' := { m with stack := .u64 0 :: rest, pc := m.pc + 1 })
                · simp only [step, hmpc, hlook, hms, ite_eq_left h0]
                · simp only [hmpc]
                · exact hnext
                · exact hannNext
                · exact StackHas.cons (OpHas.u64 _) ht
                · exact hloc
            | false =>
                have h0' : ¬ ((x == 0) = true) := by simp [h0]
                cases hq : ((x * b) / x == b) with
                | true =>
                    apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
                      (m' := { m with stack := .u64 (x * b) :: rest, pc := m.pc + 1 })
                    · simp only [step, hmpc, hlook, hms, ite_eq_right h0', ite_eq_left hq]
                    · simp only [hmpc]
                    · exact hnext
                    · exact hannNext
                    · exact StackHas.cons (OpHas.u64 _) ht
                    · exact hloc
                | false =>
                    have hq' : ¬ (((x * b) / x == b) = true) := by simp [hq]
                    refine err_good ?_ (Or.inl rfl)
                    simp only [step, hmpc, hlook, hms, ite_eq_right h0', ite_eq_right hq']
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            by_cases h0 : x = 0
            · apply yield_good (a := a) (raw := { a with stack := .u128 :: ts })
                (m' := { m with stack := .u128 0 :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_left h0]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u128 _) ht
              · exact hloc
            · by_cases hq : U128.div (U128.mul x b) x = b
              · apply yield_good (a := a) (raw := { a with stack := .u128 :: ts })
                  (m' := { m with stack := .u128 (U128.mul x b) :: rest, pc := m.pc + 1 })
                · simp only [step, hmpc, hlook, hms, ite_eq_right h0, ite_eq_left hq]
                · simp only [hmpc]
                · exact hnext
                · exact hannNext
                · exact StackHas.cons (OpHas.u128 _) ht
                · exact hloc
              · refine err_good ?_ (Or.inl rfl)
                simp only [step, hmpc, hlook, hms, ite_eq_right h0, ite_eq_right hq]
  | div =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .div a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_div] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            by_cases hz : b = 0
            · refine err_good ?_ (Or.inl rfl)
              simp only [step, hmpc, hlook, hms, ite_eq_left hz]
            · apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
                (m' := { m with stack := .u64 (x / b) :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_right hz]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u64 _) ht
              · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            by_cases hz : b = 0
            · refine err_good ?_ (Or.inl rfl)
              simp only [step, hmpc, hlook, hms, ite_eq_left hz]
            · apply yield_good (a := a) (raw := { a with stack := .u128 :: ts })
                (m' := { m with stack := .u128 (U128.div x b) :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, ite_eq_right hz]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u128 _) ht
              · exact hloc
  | lt =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .lt a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_lt] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (x < b) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (x < b) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
  | le =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .le a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_le] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (x ≤ b) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (x ≤ b) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
  | gt =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .gt a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_gt] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (b < x) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (b < x) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
  | ge =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .ge a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_ge] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases numTy_cases hty with rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (b ≤ x) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (b ≤ x) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
  | eq =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .eq a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_eq] at hs
          obtain ⟨t, ts, hstk, hty, ha'⟩ := stepBinG_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          rcases primTy_cases hty with rfl | rfl | rfl
          · obtain ⟨b, rfl⟩ := OpHas.u64_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (x == b) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.u128_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.u128_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (decide (x = b)) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
          · obtain ⟨b, rfl⟩ := OpHas.bool_inv ho1
            obtain ⟨x, rfl⟩ := OpHas.bool_inv ho2
            apply yield_good (a := a) (raw := { a with stack := .bool :: ts })
              (m' := { m with stack := .bool (x == b) :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.bool _) ht
            · exact hloc
  | copyLoc i =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.copyLoc i) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_copyLoc] at hs
          obtain ⟨l, hl, hcopy, hbr, ha'⟩ := stepCopyLoc_char hs
          rw [ha'] at hannNext
          obtain ⟨o, hml, ho⟩ := LocalsHas.get?_some hloc hl
          have hne : o ≠ .uninit := OpHas.not_uninit ho
          apply yield_good (a := a) (raw := { a with stack := l.ty :: a.stack })
            (m' := { m with stack := o :: m.stack, pc := m.pc + 1 })
          · exact copyLoc_step (by rw [hmpc]; exact hlook) hml hne
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons ho hst
          · exact hloc
  | moveLoc i =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.moveLoc i) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_moveLoc] at hs
          obtain ⟨l, hl, hfree, ha'⟩ := stepMoveLoc_char hs
          rw [ha'] at hannNext
          obtain ⟨o, hml, ho⟩ := LocalsHas.get?_some hloc hl
          have hne : o ≠ .uninit := OpHas.not_uninit ho
          apply yield_good (a := a)
            (raw := { a with stack := l.ty :: a.stack, locals := a.locals.set i Option.none })
            (m' := { m with stack := o :: m.stack, locals := m.locals.set i .uninit, pc := m.pc + 1 })
          · exact moveLoc_step (by rw [hmpc]; exact hlook) hml hne
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons ho hst
          · exact LocalsHas.set_none hloc
  | stLoc i =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.stLoc i) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_stLoc] at hs
          obtain ⟨t, ts, e, hstk, hl, _, ha'⟩ := stepStLoc_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, rest, hms, ho, ht⟩ := StackHas.head_inv hst
          apply yield_good (a := a)
            (raw := { a with stack := ts, locals := a.locals.set i (some ⟨t, .free⟩) })
            (m' := { m with stack := rest, locals := m.locals.set i o, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact ht
          · exact LocalsHas.set_some hloc ho
  | immBorrowLoc i =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.immBorrowLoc i) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_immBorrowLoc] at hs
          obtain ⟨l, hl, hb, _, ha'⟩ := stepImmBorrowLoc_char hs
          rw [ha'] at hannNext
          obtain ⟨o, hml, ho⟩ := LocalsHas.get?_some hloc hl
          rcases borrowable_cases hb with h | h | h | h | h
          · rw [h] at ho hannNext
            obtain ⟨x, rfl⟩ := OpHas.bal_inv ho
            apply yield_good (a := a)
              (raw := { a with stack := .ref .imm .bal :: a.stack,
                                locals := a.locals.set i (some ⟨.bal, .shared⟩) })
              (m' := { m with stack := .balLocRef i :: m.stack, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hml]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.balLocRefImm i) hst
            · exact LocalsHas.set_avail hloc ⟨l, hl⟩ hml ho
          · rw [h] at ho hannNext
            obtain rfl := OpHas.acct_inv ho
            apply yield_good (a := a)
              (raw := { a with stack := .ref .imm .acct :: a.stack,
                                locals := a.locals.set i (some ⟨.acct, .shared⟩) })
              (m' := { m with stack := .acctRef :: m.stack, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hml]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons OpHas.acctRefImm hst
            · exact LocalsHas.set_avail hloc ⟨l, hl⟩ hml ho
          · rw [h] at ho hannNext
            obtain ⟨p, ts, ma, rfl⟩ := OpHas.feed_inv ho
            apply yield_good (a := a)
              (raw := { a with stack := .ref .imm .feed :: a.stack,
                                locals := a.locals.set i (some ⟨.feed, .shared⟩) })
              (m' := { m with stack := .feedRef :: m.stack, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hml]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons OpHas.feedRefImm hst
            · exact LocalsHas.set_avail hloc ⟨l, hl⟩ hml ho
          · rw [h] at ho hannNext
            obtain ⟨s, rfl⟩ := OpHas.market_inv ho
            apply yield_good (a := a)
              (raw := { a with stack := .ref .imm .market :: a.stack,
                                locals := a.locals.set i (some ⟨.market, .shared⟩) })
              (m' := { m with stack := .marketRef :: m.stack, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hml]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons OpHas.marketRefImm hst
            · exact LocalsHas.set_avail hloc ⟨l, hl⟩ hml ho
          · rw [h] at ho hannNext
            obtain ⟨amt, rfl⟩ := OpHas.coin_inv ho
            apply yield_good (a := a)
              (raw := { a with stack := .ref .imm .coin :: a.stack,
                                locals := a.locals.set i (some ⟨.coin, .shared⟩) })
              (m' := { m with stack := .coinRef amt :: m.stack, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hml]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons (OpHas.coinRefImm amt) hst
            · exact LocalsHas.set_avail hloc ⟨l, hl⟩ hml ho
  | mutBorrowLoc i =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.mutBorrowLoc i) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_mutBorrowLoc] at hs
          obtain ⟨l, hl, hty, hfree, ha'⟩ := stepMutBorrowLoc_char hs
          rw [ha'] at hannNext
          obtain ⟨o, hml, ho⟩ := LocalsHas.get?_some hloc hl
          rw [hty] at ho
          obtain ⟨x, rfl⟩ := OpHas.bal_inv ho
          apply yield_good (a := a)
            (raw := { a with stack := .ref .mut .bal :: a.stack,
                              locals := a.locals.set i (some ⟨.bal, .excl⟩) })
            (m' := { m with stack := .balLocRef i :: m.stack, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hml]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons (OpHas.balLocRefMut i) hst
          · exact LocalsHas.set_avail hloc ⟨l, hl⟩ hml ho
  | immBorrowField k =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.immBorrowField k) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_immBorrowField] at hs
          obtain ⟨mm, ts, hstk, ha'⟩ := stepImmBorrowField_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, rest, hms, ho, ht⟩ := StackHas.head_inv hst
          obtain rfl := OpHas.obj_inv ho
          apply yield_good (a := a) (raw := { a with stack := .ref .imm .u64 :: ts })
            (m' := { m with stack := .field k :: rest, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons (OpHas.fieldImm k) ht
          · exact hloc
  | mutBorrowField k =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs (.mutBorrowField k) a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_mutBorrowField] at hs
          obtain ⟨ts, hstk, ha'⟩ := stepMutBorrowField_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, rest, hms, ho, ht⟩ := StackHas.head_inv hst
          obtain rfl := OpHas.obj_inv ho
          apply yield_good (a := a) (raw := { a with stack := .ref .mut .u64 :: ts })
            (m' := { m with stack := .field k :: rest, pc := m.pc + 1 })
          · simp only [step, hmpc, hlook, hms]
          · simp only [hmpc]
          · exact hnext
          · exact hannNext
          · exact StackHas.cons (OpHas.fieldMut k) ht
          · exact hloc
  | readRef =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .readRef a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_readRef] at hs
          obtain ⟨mm, t, ts, hstk, hread, ha'⟩ := stepReadRef_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, rest, hms, ho, ht⟩ := StackHas.head_inv hst
          rcases readable_cases hread with rfl | rfl
          · obtain ⟨k, rfl⟩ := OpHas.field_u64_inv ho
            rcases hobj : m.obj[k]? with _ | v
            · refine err_good ?_ (Or.inr (Or.inr (Or.inl rfl)))
              simp only [step, hmpc, hlook, hms, hobj]
            · apply yield_good (a := a) (raw := { a with stack := .u64 :: ts })
                (m' := { m with stack := .u64 v :: rest, pc := m.pc + 1 })
              · simp only [step, hmpc, hlook, hms, hobj]
              · simp only [hmpc]
              · exact hnext
              · exact hannNext
              · exact StackHas.cons (OpHas.u64 _) ht
              · exact hloc
          · obtain rfl := OpHas.acctRef_inv ho
            apply yield_good (a := a) (raw := { a with stack := .acct :: ts })
              (m' := { m with stack := .acctVal :: rest, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact StackHas.cons OpHas.acctVal ht
            · exact hloc
  | writeRef =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .writeRef a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_writeRef] at hs
          obtain ⟨ts, hstk, ha'⟩ := stepWriteRef_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o1, t1, hms1, ho1, hst1⟩ := StackHas.head_inv hst
          obtain ⟨o2, rest, hms2, ho2, ht⟩ := StackHas.head_inv hst1
          have hms : m.stack = o1 :: o2 :: rest := by rw [hms1, hms2]
          obtain ⟨k, rfl⟩ := OpHas.field_u64_inv ho1
          obtain ⟨x, rfl⟩ := OpHas.u64_inv ho2
          rcases hobj : m.obj[k]? with _ | v
          · refine err_good ?_ (Or.inr (Or.inr (Or.inl rfl)))
            simp only [step, hmpc, hlook, hms, hobj]
          · apply yield_good (a := a) (raw := { a with stack := ts })
              (m' := { m with stack := rest, obj := m.obj.set k x, pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms, hobj]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · exact ht
            · exact hloc
  | freezeRef =>
      simp only [checkAt, hlook, hann] at hcheck
      cases hs : stepAbs .freezeRef a with
      | none => simp [hs] at hcheck
      | some a' =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hnext, hannNext⟩ := hcheck
          rw [stepAbs_freezeRef] at hs
          obtain ⟨t, ts, hstk, hfz, ha'⟩ := stepFreezeRef_char hs
          rw [ha'] at hannNext
          rw [hstk] at hst
          obtain ⟨o, rest, hms, ho, ht⟩ := StackHas.head_inv hst
          rcases freezable_cases hfz with rfl | rfl | rfl | rfl
          · obtain rfl := OpHas.obj_inv ho
            apply yield_good (a := a) (raw := { a with stack := .ref .imm .obj :: ts })
              (m' := { m with pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · rw [hms]; exact StackHas.cons OpHas.objImm ht
            · exact hloc
          · obtain rfl := OpHas.acctRef_inv ho
            apply yield_good (a := a) (raw := { a with stack := .ref .imm .acct :: ts })
              (m' := { m with pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · rw [hms]; exact StackHas.cons OpHas.acctRefImm ht
            · exact hloc
          · obtain rfl := OpHas.feedRef_inv ho
            apply yield_good (a := a) (raw := { a with stack := .ref .imm .feed :: ts })
              (m' := { m with pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · rw [hms]; exact StackHas.cons OpHas.feedRefImm ht
            · exact hloc
          · obtain rfl := OpHas.marketRef_inv ho
            apply yield_good (a := a) (raw := { a with stack := .ref .imm .market :: ts })
              (m' := { m with pc := m.pc + 1 })
            · simp only [step, hmpc, hlook, hms]
            · simp only [hmpc]
            · exact hnext
            · exact hannNext
            · rw [hms]; exact StackHas.cons OpHas.marketRefImm ht
            · exact hloc
  | _ =>
      simp only [checkAt, hlook, hann] at hcheck
      dsimp only [stepAbs] at hcheck
      cases hcheck


/-! ## Whole-program soundness -/

theorem exec_sound (p : List Ins) (ann : List AbsState) (fuel : Nat) :
    ∀ (pc : Nat) (m : M) (a : AbsState),
      m.pc = pc → pc < p.length →
      (List.range p.length).all (fun pc => checkAt p ann pc) = true →
      ann[pc]? = some a → MatchAbs m a →
      (∃ m' a', exec p fuel m = .ok m' ∧ m'.pc < p.length ∧
          p[m'.pc]? = some .ret ∧ ann[m'.pc]? = some a' ∧ MatchAbs m' a') ∨
      (∃ e, exec p fuel m = .err e ∧ AllowedErr p e) := by
  induction fuel with
  | zero =>
      intro pc m a hmpc hpc hall hann hm
      right
      exact ⟨.moveAbort 0xf0001, rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  | succ f ih =>
      intro pc m a hmpc hpc hall hann hm
      have hca : checkAt p ann pc = true := by
        exact (List.all_eq_true.mp hall) pc (List.mem_range.mpr hpc)
      rcases hlook : p[pc]? with _ | ins
      · exfalso
        have hle : p.length ≤ pc := List.getElem?_eq_none_iff.mp hlook
        omega
      have hgood := step_sound p ann pc ins a m hlook hca hann hmpc hm
      simp only [StepGood] at hgood
      rcases hgood with ⟨m', hdone, hpc', hret, hm'⟩ | ⟨m', hyield, hlt, a', hann', hm'⟩ |
        ⟨e, herr, halle⟩
      · left
        refine ⟨m', a, by simp only [exec, hdone], ?_, ?_, ?_, hm'⟩
        · rw [hpc']; exact hpc
        · rw [hpc']; exact hret
        · rw [hpc']; exact hann
      · rcases ih m'.pc m' a' rfl hlt hall hann' hm' with
          ⟨m'', a'', hok, hlt', hret', hann'', hm''⟩ | ⟨e, herr', halle'⟩
        · left
          refine ⟨m'', a'', ?_, hlt', hret', hann'', hm''⟩
          simp only [exec, hyield, hok]
        · right
          refine ⟨e, ?_, halle'⟩
          simp only [exec, hyield, herr']
      · right
        refine ⟨e, ?_, halle⟩
        simp only [exec, herr]

/-- Soundness of `check`: a checked program from a state matching its entry annotation
runs to `.ok` at a `ret` (with a state matching the annotation there), or stops on an
allowed error. -/
theorem check_sound (p : List Ins) (Γ0 : AbsState) (ann : List AbsState)
    (hcheck : check p Γ0 ann = true) (m : M) (hpc0 : m.pc = 0) (hm : MatchAbs m Γ0)
    (fuel : Nat) :
    (∃ m' a', exec p fuel m = .ok m' ∧ m'.pc < p.length ∧
        p[m'.pc]? = some .ret ∧ ann[m'.pc]? = some a' ∧ MatchAbs m' a') ∨
    (∃ e, exec p fuel m = .err e ∧ AllowedErr p e) := by
  unfold check at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hLen, h0⟩, hall⟩ := hcheck
  have hpos : 0 < p.length := by
    apply Nat.pos_of_ne_zero
    intro hp0
    have hann0 : ann = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hann0] at h0
    simp at h0
  exact exec_sound p ann fuel 0 m Γ0 hpc0 hpos hall h0 hm

/-! ## No stack-underflow or empty-local errors -/

theorem moveAbort_ne {c d : UInt64} (h : c ≠ d) :
    Out.err (Err.moveAbort c) ≠ Out.err (Err.moveAbort d) := by
  intro he
  injection he with he'
  injection he' with he''
  exact h he''

theorem err_ne_moveAbort {e : Err} {bad : UInt64} (hne : e ≠ .moveAbort bad) :
    Out.err e ≠ Out.err (.moveAbort bad) := by
  intro h
  injection h with h'
  exact hne h'

theorem not_moveAbort_of_allowed {p : List Ins} {e : Err} {bad : UInt64}
    (h : AllowedErr p e) (hno : ∀ c, (.abort c) ∈ p → c ≠ bad)
    (h5 : bad ≠ 0x20005) (hf : bad ≠ 0xf0001) : e ≠ .moveAbort bad := by
  rcases h with he | ⟨c, hmem, rfl⟩ | he | he
  · subst he; simp
  · intro hc; injection hc with h'; exact hno c hmem h'
  · subst he; intro hc; injection hc with h'; exact h5 h'.symm
  · subst he; intro hc; injection hc with h'; exact hf h'.symm

/-- A checked program never fails with a chosen abort code `bad` (different from the runtime
field error `0x20005` and fuel exhaustion `0xf0001`), unless the program explicitly contains
`abort bad`. -/
theorem check_no_abort (p : List Ins) (Γ0 : AbsState) (ann : List AbsState)
    (hcheck : check p Γ0 ann = true) (m : M) (hpc0 : m.pc = 0) (hm : MatchAbs m Γ0)
    (fuel : Nat) (bad : UInt64) (hno : ∀ c, (.abort c) ∈ p → c ≠ bad)
    (h5 : bad ≠ 0x20005) (hf : bad ≠ 0xf0001) :
    exec p fuel m ≠ .err (.moveAbort bad) := by
  rcases check_sound p Γ0 ann hcheck m hpc0 hm fuel with
    ⟨m', a', hok, _⟩ | ⟨e, herr, halle⟩
  · simp [hok]
  · rw [herr]
    exact err_ne_moveAbort (not_moveAbort_of_allowed halle hno h5 hf)

/-- In particular, a checked program never hits the Move stack-underflow code `0x20002`
or the empty/uninitialized-local code `0x20003` (nor the balance error `0x2000b`), unless it
explicitly aborts with that code. -/
theorem check_no_local_error (p : List Ins) (Γ0 : AbsState) (ann : List AbsState)
    (hcheck : check p Γ0 ann = true) (m : M) (hpc0 : m.pc = 0) (hm : MatchAbs m Γ0)
    (fuel : Nat)
    (hno : ∀ c, (.abort c) ∈ p → c ≠ 0x20002 ∧ c ≠ 0x20003 ∧ c ≠ 0x2000b) :
    exec p fuel m ≠ .err (.moveAbort 0x20002) ∧
    exec p fuel m ≠ .err (.moveAbort 0x20003) ∧
    exec p fuel m ≠ .err (.moveAbort 0x2000b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact check_no_abort p Γ0 ann hcheck m hpc0 hm fuel 0x20002
      (fun c hc => (hno c hc).1) (by decide) (by decide)
  · exact check_no_abort p Γ0 ann hcheck m hpc0 hm fuel 0x20003
      (fun c hc => (hno c hc).2.1) (by decide) (by decide)
  · exact check_no_abort p Γ0 ann hcheck m hpc0 hm fuel 0x2000b
      (fun c hc => (hno c hc).2.2) (by decide) (by decide)

/-! ## Concrete checks -/

/-- Entry state of `counter::add`: local 0 holds the mutable object reference, local 1 the
`u64` argument. -/
def Γ0add : AbsState :=
  { stack := [], locals := [some ⟨.ref .mut .obj, .free⟩, some ⟨.u64, .free⟩] }

/-- Annotation for `addProgram` produced by the transformer. -/
def addAnn : List AbsState :=
  [ Γ0add,
    { stack := [.ref .mut .obj],
      locals := [some ⟨.ref .mut .obj, .free⟩, some ⟨.u64, .free⟩] },
    { stack := [.ref .imm .u64],
      locals := [some ⟨.ref .mut .obj, .free⟩, some ⟨.u64, .free⟩] },
    { stack := [.u64],
      locals := [some ⟨.ref .mut .obj, .free⟩, some ⟨.u64, .free⟩] },
    { stack := [.u64, .u64],
      locals := [some ⟨.ref .mut .obj, .free⟩, none] },
    { stack := [.u64],
      locals := [some ⟨.ref .mut .obj, .free⟩, none] },
    { stack := [.ref .mut .obj, .u64],
      locals := [none, none] },
    { stack := [.ref .mut .u64, .u64],
      locals := [none, none] },
    { stack := [], locals := [none, none] } ]

/-- The `counter::add` bytecode of `Spec.addProgram` checks under the annotated checker. -/
theorem addProgram_checks : check addProgram Γ0add addAnn = true := by decide

/-- Entry state with one `bal` local. -/
def Γ0bal : AbsState :=
  { stack := [], locals := [some ⟨.bal, .free⟩] }

/-- State after an immutable borrow of local 0. -/
def afterImmBorrowBal : AbsState :=
  { stack := [.ref .imm .bal], locals := [some ⟨.bal, .shared⟩] }

theorem immBorrowLoc_bal :
    stepAbs (.immBorrowLoc 0) Γ0bal = some afterImmBorrowBal := rfl

/-- An immutable borrow of a `bal` local cannot be followed by a mutable borrow of the same
local. -/
theorem mutBorrowLoc_after_immBorrow_rejected :
    stepAbs (.mutBorrowLoc 0) afterImmBorrowBal = none := rfl

/-- A `bal` local is a non-Copy resource, so `copyLoc` is rejected by the checker. -/
theorem copyLoc_bal_rejected : stepAbs (.copyLoc 0) Γ0bal = none := rfl

/-- A mutable borrow of a `bal` local is accepted (exclusive borrow). -/
theorem mutBorrowLoc_bal_accepted :
    stepAbs (.mutBorrowLoc 0) Γ0bal =
      some (release { stack := .ref .mut .bal :: [], locals := [some ⟨.bal, .excl⟩] }) := rfl

/-- State after moving local 0 out. -/
def afterMoveBal : AbsState :=
  { stack := [.bal], locals := [none] }

theorem moveLoc_bal : stepAbs (.moveLoc 0) Γ0bal = some afterMoveBal := rfl

/-- After a `moveLoc`, the local is unavailable, so `copyLoc` on it is rejected. -/
theorem copyLoc_after_moveLoc_rejected : stepAbs (.copyLoc 0) afterMoveBal = none := rfl

end CF
end Spec

#print axioms Spec.CF.check_sound
