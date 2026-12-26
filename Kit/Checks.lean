import Kit.Step

/-!
# Object checks

The checks a block makes of its inputs. Each `_ok` theorem says what a success means of the state the check ran in,
and that the check changed nothing.
-/

namespace Kit

/-- The object is at version `v` with digest `d`: the reference an owned input declares. -/
def requireObjectVersion (id : ObjectId) (v : Nat) (d : Digest) : PTBM Unit := do
  let o ← PTBM.getObj id
  PTBM.require (o.version == v && o.digest == d) .objectVersionMismatch

/-- The block may mutate the object. -/
def requireMutable (id : ObjectId) : PTBM Unit := do
  let o ← PTBM.getObj id
  PTBM.require o.mutable .objectNotMutable

/-- The object belongs to address `a`. -/
def requireOwner (id : ObjectId) (a : Address) : PTBM Unit := do
  let o ← PTBM.getObj id
  PTBM.require (o.owner == .address a) .objectOwnerMismatch

/-- The object was sent to the object `parent` (its owner is the parent's id used as an address), so a block can
receive it through that parent. -/
def requireReceiving (id parent : ObjectId) : PTBM Unit := do
  let o ← PTBM.getObj id
  PTBM.require (o.owner == .address parent) .invalidReceivingObject

theorem requireObjectVersion_ok {id : ObjectId} {v : Nat} {d : Digest} {s s' : PTBState} {u : Unit}
    (h : requireObjectVersion id v d s = .ok u s') :
    (∃ o, s.lookup id = some o ∧ o.version = v ∧ o.digest = d) ∧ s' = s := by
  obtain ⟨o, s1, h1, h2⟩ := PTBM.bind_ok h
  obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨hc, rfl⟩ := PTBM.require_ok h2
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨⟨o, ho, hc.1, hc.2⟩, rfl⟩

theorem requireMutable_ok {id : ObjectId} {s s' : PTBState} {u : Unit} (h : requireMutable id s = .ok u s') :
    (∃ o, s.lookup id = some o ∧ o.mutable = true) ∧ s' = s := by
  obtain ⟨o, s1, h1, h2⟩ := PTBM.bind_ok h
  obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨hc, rfl⟩ := PTBM.require_ok h2
  exact ⟨⟨o, ho, hc⟩, rfl⟩

theorem requireOwner_ok {id : ObjectId} {a : Address} {s s' : PTBState} {u : Unit}
    (h : requireOwner id a s = .ok u s') :
    (∃ o, s.lookup id = some o ∧ o.owner = .address a) ∧ s' = s := by
  obtain ⟨o, s1, h1, h2⟩ := PTBM.bind_ok h
  obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨hc, rfl⟩ := PTBM.require_ok h2
  exact ⟨⟨o, ho, by simpa using hc⟩, rfl⟩

theorem requireReceiving_ok {id parent : ObjectId} {s s' : PTBState} {u : Unit}
    (h : requireReceiving id parent s = .ok u s') :
    (∃ o, s.lookup id = some o ∧ o.owner = .address parent) ∧ s' = s := by
  obtain ⟨o, s1, h1, h2⟩ := PTBM.bind_ok h
  obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨hc, rfl⟩ := PTBM.require_ok h2
  exact ⟨⟨o, ho, by simpa using hc⟩, rfl⟩

end Kit
