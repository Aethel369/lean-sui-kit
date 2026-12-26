/-!
# The PTB model

A programmable transaction block (PTB) as a state monad over typed objects. `PTBM α` either gives a value and a new
state or fails with an `Err`; as on chain, a block that fails has no effect (`PTBM.run` returns no state).

What the model keeps: each object's version, digest, owner, whether the block may mutate it, and its contents.
What it leaves out: gas, and the new versions and digests the network assigns when the block commits.
`tests/Diff.lean` runs the native commands of this model against leansui's PTB executor.
-/

namespace Kit

/-! Addresses, ids and digests are natural numbers below `2^256`. (Notations rather than definitions, so that `omega`
sees numbers.) -/
scoped notation "Address" => Nat
scoped notation "ObjectId" => Nat
scoped notation "Digest" => Nat

/-- Where a command finds an object: a transaction input, or result `sub` of command `cmd`. -/
inductive Arg where
  | input (idx : Nat)
  | result (cmd sub : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Owner where
  | address (a : Address)
  | shared (initialVersion : Nat)
  | immutable
  /-- Made by a command of this block and not yet given to anyone. -/
  | inFlight
  deriving Repr, DecidableEq, Inhabited

/-- An object's contents without its `UID`: a `Coin<ty>`, or a struct whose other fields are `u64`s. -/
inductive Data where
  | coin (ty : String) (balance : UInt64)
  | struct (ty : String) (fields : List UInt64)
  deriving Repr, DecidableEq, Inhabited

structure Obj where
  version : Nat
  digest : Digest
  owner : Owner
  /-- The block may take the object by `&mut` or by value: true of owned objects and of shared ones declared
  mutable, false of immutable ones. -/
  mutable : Bool
  /-- The type has `store`, so `TransferObjects` accepts it. -/
  hasStore : Bool
  data : Data
  arg : Arg
  deriving Repr, DecidableEq, Inhabited

inductive Err where
  | objectNotFound
  | objectVersionMismatch
  | objectNotMutable
  | objectOwnerMismatch
  | invalidReceivingObject
  | notACoin
  | coinTypeMismatch
  | insufficientCoinBalance
  | coinBalanceOverflow
  | invalidTransferObject
  | sharedObjectOperationNotAllowed
  | cannotMoveBorrowedValue
  | arithmeticOverflow
  | divisionByZero
  | unexpectedSplitResult
  | unusedValueWithoutDrop
  | typeMismatch
  | moveAbort (code : UInt64)
  /-- The Move code failed without an abort code: an arithmetic error. -/
  | moveArithmetic
  deriving Repr, DecidableEq, Inhabited

/-- The commands a block has run, as they go in the transaction. -/
inductive Cmd where
  | splitCoins (coin : Arg) (amounts : List UInt64)
  | mergeCoins (dst : Arg) (sources : List Arg)
  | transferObjects (objs : List Arg) (recipient : Address)
  | moveCall (module function : String) (obj : Arg) (args : List UInt64)
  deriving Repr, DecidableEq, Inhabited

structure PTBState where
  sender : Address
  objs : List (ObjectId × Obj)
  /-- The next fresh object id. On chain an id is a hash of the transaction digest and a counter; that a fresh one
  is not in use is `Fresh` here. -/
  nextId : ObjectId
  cmds : List Cmd := []
  deriving Repr, DecidableEq, Inhabited

/-! ## The object table -/

def find (id : ObjectId) : List (ObjectId × Obj) → Option Obj
  | [] => none
  | (i, o) :: t => if i = id then some o else find id t

def put (id : ObjectId) (o : Obj) : List (ObjectId × Obj) → List (ObjectId × Obj)
  | [] => []
  | (i, x) :: t => if i = id then (i, o) :: t else (i, x) :: put id o t

def drop (id : ObjectId) : List (ObjectId × Obj) → List (ObjectId × Obj)
  | [] => []
  | (i, x) :: t => if i = id then t else (i, x) :: drop id t

def PTBState.lookup (s : PTBState) (id : ObjectId) : Option Obj := find id s.objs

/-- Every id at or past `nextId` is unused, and no id is listed twice. -/
structure PTBState.WF (s : PTBState) : Prop where
  fresh : ∀ p ∈ s.objs, p.1 < s.nextId
  nodup : (s.objs.map (·.1)).Nodup

theorem find_put_same {id : ObjectId} {o x : Obj} {l : List (ObjectId × Obj)} (h : find id l = some x) :
    find id (put id o l) = some o := by
  induction l with
  | nil => simp [find] at h
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp [put, find, hi]
    · simp only [find, hi, ite_false] at h; simp [put, find, hi, ih h]

theorem find_put_other {id j : ObjectId} {o : Obj} {l : List (ObjectId × Obj)} (h : j ≠ id) :
    find j (put id o l) = find j l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · have : i ≠ j := fun e => h (e ▸ hi)
      simp [put, find, hi, Ne.symm h]
    · by_cases hj : i = j <;> simp [put, find, hi, hj, ih]
      subst hj; simp [hi, find]

theorem find_drop_other {id j : ObjectId} {l : List (ObjectId × Obj)} (h : j ≠ id) :
    find j (drop id l) = find j l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp [drop, find, hi, Ne.symm h]
    · by_cases hj : i = j <;> simp [drop, find, hi, hj, ih]
      subst hj; simp [hi, find]

theorem map_fst_put (id : ObjectId) (o : Obj) (l : List (ObjectId × Obj)) :
    (put id o l).map (·.1) = l.map (·.1) := by
  induction l with
  | nil => rfl
  | cons p t ih => obtain ⟨i, y⟩ := p; by_cases hi : i = id <;> simp [put, hi, ih]

theorem drop_sublist (id : ObjectId) (l : List (ObjectId × Obj)) : (drop id l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp [drop, hi]
    · simpa [drop, hi] using ih

theorem find_none_of_fresh {id : ObjectId} {l : List (ObjectId × Obj)} (h : ∀ p ∈ l, p.1 < id) :
    find id l = none := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    have : i ≠ id := Nat.ne_of_lt (h _ (List.mem_cons_self ..))
    simp [find, this, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem find_append_none {id : ObjectId} {l r : List (ObjectId × Obj)} (h : find id l = none) :
    find id (l ++ r) = find id r := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp [find, hi] at h
    · simp only [find, hi, ite_false] at h; simp [find, hi, ih h]

theorem find_append_some {id : ObjectId} {o : Obj} {l r : List (ObjectId × Obj)} (h : find id l = some o) :
    find id (l ++ r) = some o := by
  induction l with
  | nil => simp [find] at h
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simpa [find, hi] using h
    · simp only [find, hi, ite_false] at h; simp [find, hi, ih h]

theorem mem_of_find {id : ObjectId} {o : Obj} {l : List (ObjectId × Obj)} (h : find id l = some o) :
    (id, o) ∈ l := by
  induction l with
  | nil => simp [find] at h
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp only [find, hi, ite_true, Option.some.injEq] at h; simp [hi, h]
    · simp only [find, hi, ite_false] at h; exact List.mem_cons_of_mem _ (ih h)

/-! ## The monad -/

inductive Res (α : Type) where
  | ok (a : α) (s : PTBState)
  | err (e : Err)
  deriving Repr, DecidableEq, Inhabited

def PTBM (α : Type) := PTBState → Res α

namespace PTBM

protected def pure {α : Type} (a : α) : PTBM α := fun s => .ok a s

protected def bind {α β : Type} (m : PTBM α) (f : α → PTBM β) : PTBM β := fun s =>
  match m s with
  | .ok a s' => f a s'
  | .err e => .err e

instance : Monad PTBM where
  pure := PTBM.pure
  bind := PTBM.bind

def fail {α : Type} (e : Err) : PTBM α := fun _ => .err e
def require (c : Bool) (e : Err) : PTBM Unit := fun s => if c then .ok () s else .err e
def get : PTBM PTBState := fun s => .ok s s
def set (s : PTBState) : PTBM Unit := fun _ => .ok () s
def getObj (id : ObjectId) : PTBM Obj := fun s =>
  match s.lookup id with
  | some o => .ok o s
  | none => .err .objectNotFound

/-- Run a whole block: it must end with nothing in flight, as on chain. -/
def run {α : Type} (m : PTBM α) (s : PTBState) : Res α :=
  match m s with
  | .ok a s' => if s'.objs.all (fun p => p.2.owner != .inFlight) then .ok a s' else .err .unusedValueWithoutDrop
  | .err e => .err e

@[simp] theorem bind_apply {α β : Type} (m : PTBM α) (f : α → PTBM β) (s : PTBState) :
    (m >>= f) s = match m s with | .ok a s' => f a s' | .err e => .err e := rfl
@[simp] theorem pure_apply {α : Type} (a : α) (s : PTBState) : (pure a : PTBM α) s = .ok a s := rfl
@[simp] theorem require_apply (c : Bool) (e : Err) (s : PTBState) :
    require c e s = if c then .ok () s else .err e := rfl
@[simp] theorem fail_apply {α : Type} (e : Err) (s : PTBState) : (fail e : PTBM α) s = .err e := rfl
@[simp] theorem get_apply (s : PTBState) : get s = .ok s s := rfl
@[simp] theorem set_apply (t s : PTBState) : set t s = .ok () t := rfl

/-! What a success says of each step: the form a proof about a block uses. -/

theorem bind_ok {α β : Type} {m : PTBM α} {f : α → PTBM β} {s s' : PTBState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  rw [bind_apply] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err e => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : Err} {s s' : PTBState} {u : Unit} (h : require c e s = .ok u s') :
    c = true ∧ s' = s := by
  rw [require_apply] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem pure_ok {α : Type} {a b : α} {s s' : PTBState} (h : (pure a : PTBM α) s = .ok b s') : b = a ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

theorem getObj_ok {id : ObjectId} {o : Obj} {s s' : PTBState} (h : getObj id s = .ok o s') :
    s.lookup id = some o ∧ s' = s := by
  unfold getObj at h
  split at h <;> cases h
  exact ⟨by assumption, rfl⟩

theorem run_ok {α : Type} {m : PTBM α} {a : α} {s s' : PTBState} (h : run m s = .ok a s') :
    m s = .ok a s' ∧ ∀ p ∈ s'.objs, p.2.owner ≠ .inFlight := by
  unfold run at h
  split at h
  · split at h
    · rename_i hall; cases h
      refine ⟨by assumption, fun p hp => ?_⟩
      simpa using List.all_eq_true.mp hall p hp
    · cases h
  · cases h

end PTBM
end Kit
