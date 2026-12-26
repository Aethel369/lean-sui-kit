import Kit.Math

/-!
# Coins

The native coin commands, `SplitCoins`, `MergeCoins` and `TransferObjects`, each with its exact effect and with the
fact that it creates and destroys no money: `supply ty`, the sum of every `Coin<ty>` balance, is unchanged.
-/

namespace Kit

def Data.balance? : Data → Option (String × UInt64)
  | .coin ty b => some (ty, b)
  | .struct .. => none

def balanceOf (id : ObjectId) (s : PTBState) : Option UInt64 :=
  match s.lookup id with
  | some { data := .coin _ b, .. } => some b
  | _ => none

def worth (ty : String) : Data → Nat
  | .coin t b => if t = ty then b.toNat else 0
  | .struct .. => 0

def worths (ty : String) (l : List (ObjectId × Obj)) : Nat := (l.map fun p => worth ty p.2.data).sum

/-- All the money of coin type `ty` the block can see. -/
def supply (ty : String) (s : PTBState) : Nat := worths ty s.objs

def sumAmounts (l : List UInt64) : Nat := (l.map UInt64.toNat).sum

def coinObj (ty : String) (cmd sub : Nat) (amt : UInt64) : Obj :=
  { version := 0, digest := 0, owner := .inFlight, mutable := true, hasStore := true, data := .coin ty amt,
    arg := .result cmd sub }

/-- One new coin per amount, with consecutive fresh ids. -/
def mintAll (ty : String) (cmd : Nat) : (id sub : Nat) → List UInt64 → List (ObjectId × Obj)
  | _, _, [] => []
  | id, sub, a :: t => (id, coinObj ty cmd sub a) :: mintAll ty cmd (id + 1) (sub + 1) t

/-- `SplitCoins`: take `amounts` out of `coin`, one new coin each. The new coins are in flight: the block must
transfer or merge them before it ends. -/
def splitCoin (coin : ObjectId) (amounts : List UInt64) : PTBM (List ObjectId) := do
  let o ← PTBM.getObj coin
  PTBM.require o.mutable .objectNotMutable
  match o.data with
  | .struct .. => PTBM.fail .notACoin
  | .coin ty b =>
    PTBM.require (decide (sumAmounts amounts < 2 ^ 64)) .coinBalanceOverflow
    PTBM.require (decide (sumAmounts amounts ≤ b.toNat)) .insufficientCoinBalance
    let s ← PTBM.get
    PTBM.set { s with
      objs := put coin { o with data := .coin ty (UInt64.ofNat (b.toNat - sumAmounts amounts)) } s.objs ++
        mintAll ty s.cmds.length s.nextId 0 amounts
      nextId := s.nextId + amounts.length
      cmds := s.cmds ++ [.splitCoins o.arg amounts] }
    return List.range' s.nextId amounts.length

/-- Take the coins `ids` (of type `ty`, none of them `dst`) out of the block; gives their arguments and their sum. -/
def takeCoins (dst : ObjectId) (ty : String) : List ObjectId → PTBM (List Arg × Nat)
  | [] => return ([], 0)
  | id :: t => do
    PTBM.require (id != dst) .cannotMoveBorrowedValue
    let o ← PTBM.getObj id
    PTBM.require o.mutable .objectNotMutable
    match o.data with
    | .struct .. => PTBM.fail .notACoin
    | .coin ty' b =>
      PTBM.require (ty' == ty) .coinTypeMismatch
      let s ← PTBM.get
      PTBM.set { s with objs := drop id s.objs }
      let r ← takeCoins dst ty t
      return (o.arg :: r.1, b.toNat + r.2)

/-- `MergeCoins`: add `sources` to `dst`; the sources cease to exist. -/
def mergeCoins (dst : ObjectId) (sources : List ObjectId) : PTBM Unit := do
  let o ← PTBM.getObj dst
  PTBM.require o.mutable .objectNotMutable
  match o.data with
  | .struct .. => PTBM.fail .notACoin
  | .coin ty b =>
    let r ← takeCoins dst ty sources
    PTBM.require (decide (b.toNat + r.2 < 2 ^ 64)) .coinBalanceOverflow
    let s ← PTBM.get
    PTBM.set { s with
      objs := put dst { o with data := .coin ty (UInt64.ofNat (b.toNat + r.2)) } s.objs
      cmds := s.cmds ++ [.mergeCoins o.arg r.1] }

/-- `TransferObjects` of one object. The block no longer holds it afterwards, so no later command can use it. -/
def transferObject (id : ObjectId) (recipient : Address) : PTBM Unit := do
  let o ← PTBM.getObj id
  PTBM.require o.mutable .objectNotMutable
  PTBM.require o.hasStore .invalidTransferObject
  PTBM.require (match o.owner with | .shared _ => false | _ => true) .sharedObjectOperationNotAllowed
  let s ← PTBM.get
  PTBM.set { s with
    objs := put id { o with owner := .address recipient, mutable := false } s.objs
    cmds := s.cmds ++ [.transferObjects [o.arg] recipient] }

/-! ## Sums over the object table -/

theorem worths_append (ty : String) (l r : List (ObjectId × Obj)) : worths ty (l ++ r) = worths ty l + worths ty r := by
  simp [worths]

theorem worths_put {ty : String} {id : ObjectId} {o x : Obj} {l : List (ObjectId × Obj)} (h : find id l = some x) :
    worths ty (put id o l) + worth ty x.data = worths ty l + worth ty o.data := by
  induction l with
  | nil => simp [find] at h
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp only [find, hi, ite_true, Option.some.injEq] at h
      subst h; simp only [put, hi, ite_true, worths, List.map_cons, List.sum_cons]; omega
    · simp only [find, hi, ite_false] at h
      have := ih h
      simp only [put, hi, ite_false, worths, List.map_cons, List.sum_cons] at this ⊢; omega

theorem worths_drop {ty : String} {id : ObjectId} {x : Obj} {l : List (ObjectId × Obj)} (h : find id l = some x) :
    worths ty (drop id l) + worth ty x.data = worths ty l := by
  induction l with
  | nil => simp [find] at h
  | cons p t ih =>
    obtain ⟨i, y⟩ := p
    by_cases hi : i = id
    · simp only [find, hi, ite_true, Option.some.injEq] at h
      subst h; simp only [drop, hi, ite_true, worths, List.map_cons, List.sum_cons]; omega
    · simp only [find, hi, ite_false] at h
      have := ih h
      simp only [drop, hi, ite_false, worths, List.map_cons, List.sum_cons] at this ⊢; omega

theorem worths_mintAll (ty ty' : String) (cmd : Nat) (l : List UInt64) (id sub : Nat) :
    worths ty (mintAll ty' cmd id sub l) = if ty' = ty then sumAmounts l else 0 := by
  induction l generalizing id sub with
  | nil => simp [mintAll, worths, sumAmounts]
  | cons a t ih =>
    have := ih (id + 1) (sub + 1)
    simp only [worths, mintAll, List.map_cons, List.sum_cons, coinObj, worth, sumAmounts] at this ⊢
    rw [this]; split <;> simp

theorem mintAll_ids (ty : String) (cmd : Nat) (l : List UInt64) (id sub : Nat) :
    (mintAll ty cmd id sub l).map (·.1) = List.range' id l.length := by
  induction l generalizing id sub with
  | nil => rfl
  | cons a t ih => simp [mintAll, ih, List.range'_succ]

theorem find_mintAll_ge {ty : String} {cmd : Nat} {l : List UInt64} {id sub j : Nat} (h : j < id) :
    find j (mintAll ty cmd id sub l) = none := by
  induction l generalizing id sub with
  | nil => rfl
  | cons a t ih =>
    have : id ≠ j := by omega
    simp [mintAll, find, this, ih (Nat.lt_succ_of_lt h)]

theorem find_mintAll {ty : String} {cmd : Nat} {l : List UInt64} {id sub : Nat} :
    (List.range' id l.length).map (fun j => (find j (mintAll ty cmd id sub l)).map (·.data)) =
      l.map fun a => some (.coin ty a) := by
  induction l generalizing id sub with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons, mintAll, find, ite_true, Option.map_some, coinObj]
    congr 1
    rw [← ih (id := id + 1) (sub := sub + 1)]
    apply List.map_congr_left
    intro j hj
    have : id ≠ j := by have := (List.mem_range'_1.mp hj).1; omega
    simp [this]

/-! ## `SplitCoins` -/

/-- The whole effect of a successful `SplitCoins`, for a block whose ids are in order (`WF`). -/
theorem splitCoin_ok {coin : ObjectId} {amounts : List UInt64} {outs : List ObjectId} {s s' : PTBState}
    (wf : s.WF) (h : splitCoin coin amounts s = .ok outs s') :
    ∃ b b', balanceOf coin s = some b ∧ balanceOf coin s' = some b' ∧
      b'.toNat + sumAmounts amounts = b.toNat ∧
      outs.map (balanceOf · s') = amounts.map some ∧
      (∀ i ∈ outs, s.lookup i = none) ∧ coin ∉ outs ∧
      (∀ j, j ≠ coin → j ∉ outs → s'.lookup j = s.lookup j) ∧ s'.WF ∧
      ∀ ty, supply ty s' = supply ty s := by
  obtain ⟨o, s, h1, h2⟩ := PTBM.bind_ok h; obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨_, s, h3, h4⟩ := PTBM.bind_ok h2; obtain ⟨_, rfl⟩ := PTBM.require_ok h3
  cases hd : o.data with
  | struct => rw [hd] at h4; cases h4
  | coin ty b =>
    rw [hd] at h4
    obtain ⟨_, s, h5, h6⟩ := PTBM.bind_ok h4; obtain ⟨_, rfl⟩ := PTBM.require_ok h5
    obtain ⟨_, s, h7, h8⟩ := PTBM.bind_ok h6; obtain ⟨hle, rfl⟩ := PTBM.require_ok h7
    replace hle := of_decide_eq_true hle
    cases h8
    have hb := b.toNat_lt
    have hnat : (UInt64.ofNat (b.toNat - sumAmounts amounts)).toNat = b.toNat - sumAmounts amounts := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hlt : coin < s.nextId := wf.fresh _ (mem_of_find ho)
    have hnone : ∀ j, s.nextId ≤ j → ∀ o', find j (put coin o' s.objs) = none := fun j hj o' => by
      rw [find_put_other (by omega)]
      exact find_none_of_fresh fun p hp => Nat.lt_of_lt_of_le (wf.fresh p hp) hj
    refine ⟨b, UInt64.ofNat (b.toNat - sumAmounts amounts), ?_, ?_, by omega, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _⟩ := o; cases hd; simp [balanceOf, ho]
    · simp only [balanceOf, PTBState.lookup]
      rw [find_append_some (find_put_same ho)]
    · have hm := find_mintAll (ty := ty) (cmd := s.cmds.length) (l := amounts) (id := s.nextId) (sub := 0)
      have : amounts.map some = (amounts.map fun a => some (Data.coin ty a)).map
          (fun d => match d with | some (.coin _ b) => some b | _ => none) := by simp
      rw [this, ← hm, List.map_map]
      apply List.map_congr_left
      intro j hj
      simp only [balanceOf, PTBState.lookup, Function.comp]
      rw [find_append_none (hnone j (List.mem_range'_1.mp hj).1 _)]
      cases find j (mintAll ty s.cmds.length s.nextId 0 amounts) with
      | none => rfl
      | some x => obtain ⟨_, _, _, _, _, d, _⟩ := x; cases d <;> rfl
    · intro i hi
      exact find_none_of_fresh fun p hp => Nat.lt_of_lt_of_le (wf.fresh p hp) (List.mem_range'_1.mp hi).1
    · intro hi; have := (List.mem_range'_1.mp hi).1; omega
    · intro j hj hjo
      simp only [PTBState.lookup]
      cases hf : find j s.objs with
      | some x => exact find_append_some (by rw [find_put_other hj, hf])
      | none =>
        rw [find_append_none (by rw [find_put_other hj, hf])]
        by_cases hjn : j < s.nextId
        · exact find_mintAll_ge hjn
        · have hge : ∀ (l : List UInt64) (id sub : Nat), id + l.length ≤ j →
              find j (mintAll ty s.cmds.length id sub l) = none := by
            intro l
            induction l with
            | nil => intros; rfl
            | cons a t ih =>
              intro id sub hle
              simp only [List.length_cons] at hle
              have : id ≠ j := by omega
              simp [mintAll, find, this, ih (id + 1) (sub + 1) (by omega)]
          refine hge _ _ _ (Nat.le_of_not_lt fun hlt' => hjo (List.mem_range'_1.mpr ⟨by omega, hlt'⟩))
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · have : p.1 ∈ (put coin _ s.objs).map (·.1) := List.mem_map_of_mem hp
        rw [map_fst_put] at this
        obtain ⟨q, hq, he⟩ := List.mem_map.mp this
        have := wf.fresh q hq
        simp only at he ⊢; omega
      · have : p.1 ∈ (mintAll ty s.cmds.length s.nextId 0 amounts).map (·.1) := List.mem_map_of_mem hp
        rw [mintAll_ids] at this
        exact (List.mem_range'_1.mp this).2
    · rw [List.map_append, map_fst_put, mintAll_ids]
      refine List.nodup_append.mpr ⟨wf.nodup, List.nodup_range', ?_⟩
      intro a ha c hc hac
      obtain ⟨q, hq, he⟩ := List.mem_map.mp ha
      have h1 := wf.fresh q hq
      have h2 := (List.mem_range'_1.mp hc).1
      omega
    · intro ty'
      have hp := worths_put (ty := ty') (o := { o with data := .coin ty (UInt64.ofNat (b.toNat - sumAmounts amounts)) }) ho
      simp only [supply, worths_append, worths_mintAll]
      rw [hd] at hp
      simp only [worth, hnat] at hp
      split at hp <;> simp_all <;> omega

/-- When the amounts add up to the whole balance, the new coins hold exactly what the coin held. -/
theorem splitCoin_balance_conserved {coin : ObjectId} {amounts : List UInt64} {outs : List ObjectId}
    {s s' : PTBState} {b : UInt64} (wf : s.WF) (h : splitCoin coin amounts s = .ok outs s')
    (hbal : balanceOf coin s = some b) (hsum : sumAmounts amounts = b.toNat) :
    (outs.map fun i => ((balanceOf i s').getD 0).toNat).sum = b.toNat ∧ balanceOf coin s' = some 0 := by
  obtain ⟨b0, b', h1, h2, h3, h4, _⟩ := splitCoin_ok wf h
  rw [hbal] at h1; cases h1
  constructor
  · have : (outs.map fun i => ((balanceOf i s').getD 0).toNat) =
        (outs.map (balanceOf · s')).map fun x => (x.getD 0).toNat := by simp
    rw [this, h4, ← hsum]; simp [sumAmounts, Function.comp_def]
  · rw [h2]; congr 1; apply UInt64.toNat_inj.mp; simp; omega

/-! ## `MergeCoins` -/

theorem takeCoins_ok {dst : ObjectId} {ty : String} {ids : List ObjectId} {r : List Arg × Nat} {s s' : PTBState}
    (h : takeCoins dst ty ids s = .ok r s') :
    s'.lookup dst = s.lookup dst ∧ (∀ j, j ∉ ids → s'.lookup j = s.lookup j) ∧
      s'.nextId = s.nextId ∧ s'.objs.Sublist s.objs ∧
      ∀ t, supply t s' + (if ty = t then r.2 else 0) = supply t s := by
  induction ids generalizing s r with
  | nil => cases h; exact ⟨rfl, fun _ _ => rfl, rfl, List.Sublist.refl _, fun t => by simp⟩
  | cons id t ih =>
    obtain ⟨_, s, h1, h2⟩ := PTBM.bind_ok h; obtain ⟨hne, rfl⟩ := PTBM.require_ok h1
    obtain ⟨o, s, h3, h4⟩ := PTBM.bind_ok h2; obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h3
    obtain ⟨_, s, h5, h6⟩ := PTBM.bind_ok h4; obtain ⟨_, rfl⟩ := PTBM.require_ok h5
    cases hd : o.data with
    | struct => rw [hd] at h6; cases h6
    | coin ty' b =>
      rw [hd] at h6
      obtain ⟨_, s, h7, h8⟩ := PTBM.bind_ok h6; obtain ⟨hty, rfl⟩ := PTBM.require_ok h7
      obtain ⟨_, _, h9, h10⟩ := PTBM.bind_ok h8; cases h9
      obtain ⟨_, _, h11, h12⟩ := PTBM.bind_ok h10; cases h11
      obtain ⟨r', _, h13, h14⟩ := PTBM.bind_ok h12
      obtain ⟨rfl, rfl⟩ := PTBM.pure_ok h14
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih h13
      have hne : dst ≠ id := fun e => by simp [e] at hne
      have hty : ty' = ty := by simpa using hty
      subst hty
      refine ⟨a1.trans (find_drop_other hne), fun j hj => ?_, a3, a4.trans (drop_sublist ..), fun t' => ?_⟩
      · simp only [List.mem_cons, not_or] at hj
        exact (a2 j hj.2).trans (find_drop_other hj.1)
      · have hw := worths_drop (ty := t') ho
        have := a5 t'
        rw [hd] at hw
        simp only [supply, worth] at hw this ⊢
        split at this <;> simp_all <;> omega

/-- The whole effect of a successful `MergeCoins`. -/
theorem mergeCoins_ok {dst : ObjectId} {sources : List ObjectId} {s s' : PTBState} {u : Unit}
    (wf : s.WF) (h : mergeCoins dst sources s = .ok u s') :
    (∃ b b', balanceOf dst s = some b ∧ balanceOf dst s' = some b' ∧ b.toNat ≤ b'.toNat) ∧
      (∀ j, j ≠ dst → j ∉ sources → s'.lookup j = s.lookup j) ∧ s'.WF ∧
      ∀ ty, supply ty s' = supply ty s := by
  obtain ⟨o, s, h1, h2⟩ := PTBM.bind_ok h; obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨_, s, h3, h4⟩ := PTBM.bind_ok h2; obtain ⟨_, rfl⟩ := PTBM.require_ok h3
  cases hd : o.data with
  | struct => rw [hd] at h4; cases h4
  | coin ty b =>
    rw [hd] at h4
    obtain ⟨r, s1, h5, h6⟩ := PTBM.bind_ok h4
    obtain ⟨_, s1, h7, h8⟩ := PTBM.bind_ok h6; obtain ⟨hlt, rfl⟩ := PTBM.require_ok h7
    replace hlt := of_decide_eq_true hlt
    cases h8
    obtain ⟨a1, a2, a3, a4, a5⟩ := takeCoins_ok h5
    have ho1 : find dst s1.objs = some o := a1.trans ho
    have hnat : (UInt64.ofNat (b.toNat + r.2)).toNat = b.toNat + r.2 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    refine ⟨⟨b, UInt64.ofNat (b.toNat + r.2), ?_, ?_, by omega⟩, fun j hj hjs => ?_, ⟨?_, ?_⟩, fun t => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _⟩ := o; cases hd; simp [balanceOf, ho]
    · simp only [balanceOf, PTBState.lookup]; rw [find_put_same ho1]
    · exact (find_put_other hj).trans (a2 j hjs)
    · intro p hp
      have : p.1 ∈ (put dst _ s1.objs).map (·.1) := List.mem_map_of_mem hp
      rw [map_fst_put] at this
      obtain ⟨q, hq, he⟩ := List.mem_map.mp this
      have := wf.fresh q (a4.subset hq)
      simp only [a3] at he ⊢; omega
    · rw [map_fst_put]; exact wf.nodup.sublist (a4.map _)
    · have hp := worths_put (ty := t) (o := { o with data := .coin ty (UInt64.ofNat (b.toNat + r.2)) }) ho1
      have := a5 t
      rw [hd] at hp
      simp only [supply, worth, hnat] at hp this ⊢
      split at this <;> simp_all <;> omega

/-! ## `TransferObjects` -/

/-- The object goes to `recipient` with its contents unchanged; nothing else changes. -/
theorem transferObject_ok {id : ObjectId} {recipient : Address} {s s' : PTBState} {u : Unit}
    (wf : s.WF) (h : transferObject id recipient s = .ok u s') :
    (∃ o o', s.lookup id = some o ∧ s'.lookup id = some o' ∧ o'.owner = .address recipient ∧ o'.data = o.data) ∧
      (∀ j, j ≠ id → s'.lookup j = s.lookup j) ∧ (∀ j, balanceOf j s' = balanceOf j s) ∧ s'.WF ∧
      ∀ ty, supply ty s' = supply ty s := by
  obtain ⟨o, s, h1, h2⟩ := PTBM.bind_ok h; obtain ⟨ho, rfl⟩ := PTBM.getObj_ok h1
  obtain ⟨_, s, h3, h4⟩ := PTBM.bind_ok h2; obtain ⟨_, rfl⟩ := PTBM.require_ok h3
  obtain ⟨_, s, h5, h6⟩ := PTBM.bind_ok h4; obtain ⟨_, rfl⟩ := PTBM.require_ok h5
  obtain ⟨_, s, h7, h8⟩ := PTBM.bind_ok h6; obtain ⟨_, rfl⟩ := PTBM.require_ok h7
  cases h8
  have hother : ∀ j, j ≠ id →
      find j (put id { o with owner := .address recipient, mutable := false } s.objs) = find j s.objs :=
    fun j hj => find_put_other hj
  refine ⟨⟨o, _, ho, find_put_same ho, rfl, rfl⟩, hother, fun j => ?_, ⟨?_, ?_⟩, fun ty => ?_⟩
  · by_cases hj : j = id
    · subst hj
      simp only [balanceOf, PTBState.lookup]
      rw [find_put_same ho, show find j s.objs = some o from ho]
      obtain ⟨_, _, _, _, _, d, _⟩ := o; cases d <;> rfl
    · simp only [balanceOf, PTBState.lookup]; rw [hother j hj]
  · intro p hp
    have : p.1 ∈ (put id _ s.objs).map (·.1) := List.mem_map_of_mem hp
    rw [map_fst_put] at this
    obtain ⟨q, hq, he⟩ := List.mem_map.mp this
    have := wf.fresh q hq
    simp only at he ⊢; omega
  · rw [map_fst_put]; exact wf.nodup
  · have := worths_put (ty := ty) (o := { o with owner := .address recipient, mutable := false }) ho
    simp only [supply] at this ⊢; omega

end Kit
