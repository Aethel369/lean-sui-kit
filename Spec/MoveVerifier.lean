/-!
# A formal verifier model for Move static checks (structs, generics, abilities,
# visibility and PTB object/resource rules)

This file is a self-contained Lean 4 model and checker for Move-specific static
checks beyond expression typing (which is covered by `Spec/MoveTypeCheck.lean`).
It defines a clean typed IR (`MTy`, `StructDef`, `FunctionDef`, `Instr`), an
ability/type-argument checker, a visibility/entry checker, a small linear
function-body checker, and a PTB object/resource state machine with ownership,
mutability, version and supply rules. Every checker returns `Except VErr _`
(and some predicate helpers return `Bool`), and the main results are
machine-checked soundness/preservation theorems for the modelled checks.

## Modelled subset (exact)

* **Abilities.** `Abilities` is a four-bit record for `copy`, `drop`, `store`
  and `key`; `hasCopy`, `hasDrop`, `hasStore`, `hasKey` are its Bool
  projections and `Abilities.contains` is ability-wise subset.
* **Types and generics.** `MTy` has base/scalar names (`u64`, `bool`, `UID`,
  ...), references, type parameters by de Bruijn index, and struct
  instantiations `struct module name args`. Generic parameters carry declared
  ability constraints (the model's form of `T: copy + drop`) and a phantom bit.
  Ability checking (`typeAbilitiesWith`) resolves struct declarations, requires
  type arguments to satisfy the declared constraints (`checkArgsWith`), and
  returns the struct's declared abilities. A bounded fuel prevents cyclic type
  expansion; structs are also checked in declaration order so a field can only
  mention an earlier local struct, which rules out recursive struct types in
  this fragment.
* **Struct checks.** `checkStruct` checks: unique names in the order list;
  phantom parameters are unused in fields; no references in fields and only
  earlier local struct references; a struct with `key` has first field
  `id : UID`; and every field's abilities contain the abilities required by the
  struct (`copy`→`copy`, `drop`→`drop`, `store` or `key`→`store`, and no
  `key` requirement on fields). The last check is also the type-parameter
  ability-constraint check at field positions, because a field that is a type
  parameter only gets the abilities declared as its constraints.
* **Visibility and entry.** `Visibility` is `private | public | publicFriend |
  entry | publicEntry`; `canCall` allows a PTB (`Origin.ptb`) call only to
  `public`, `entry` or `publicEntry` functions, a same-module call to any
  function, and a cross-module call to `public`, `publicEntry`, or
  `publicFriend` when the caller is listed in the callee module's `friends`.
  Entry functions must have no type parameters, no results and no reference
  parameters (the entry-signature fragment). `checkCall` also enforces the
  callee's type-argument constraints and checks that instantiated parameter and
  result types are well formed.
* **Function bodies (small linear IR).** `Instr` has `moveLoc`, `copyLoc`,
  `stLoc`, `drop`, `pack`, `unpack` and `call`. The checker tracks typed
  locals and a typed operand stack. Copying requires `copy`, dropping requires
  `drop`, `pack`/`unpack`/`call` check the struct/function exists, its type
  arguments satisfy generic constraints, and the operand stack matches the
  instantiated field/parameter/result types. At function return the stack must
  equal the declared results and every remaining local must be uninitialized or
  hold a type with `drop` (no linear value is silently discarded).
* **PTB objects and resources.** `PState` holds objects (`id`, `version`,
  `owner`, `mutable`, `ty`, `balance`), the sender, and an `inflight` value for
  values consumed by a `MoveCall` and not yet represented as objects.
  `splitCoin`, `mergeCoins`, `transferObject`, `shareObject`, `freezeObject`
  and `moveCall` check: object existence, declared version equality, coin type
  and balance, ownership (`address sender` vs shared vs immutable), mutability,
  fresh split output ids, and PTB call visibility/type arguments plus
  per-argument object rules (by-value args must be owned+consumed; `&mut` args
  must be mutable and owned or shared; `&` args must be non-mutable-required;
  argument object ids must be distinct). `totalValue = sum balances + inflight`
  is proven invariant under every accepted PTB command, `Nodup` object ids are
  preserved, and per-command ownership/mutability/version effects are proven.

## What is proved (machine-checked, no sorry / new axioms)

* `checkArgsWith_sound` / `typeAbilitiesWith_struct_args`: accepted type
  arguments satisfy the declared generic ability constraints.
* `checkCall_sound`: an accepted call satisfies visibility, entry signature,
  callee type-argument constraints and instantiated signature well-formedness.
* `checkInstr_copy_legal`, `checkInstr_drop_legal`,
  `checkInstr_pack_legal`, `checkInstr_call_legal`: use-site copy/drop ability
  rules and pack/call type-argument constraints.
* `runInstrs_sound`: every accepted instruction run preserves the
  well-formedness invariant on all local and stack types.
* `checkFunction_sound`: accepted functions satisfy entry signature, signature
  well-formedness, the body run, final stack typing and the no-non-drop-local
  return condition (linearity).
* `checkStructOK` / `checkProgram_sound`: accepted structs satisfy key-field,
  field requirement and type-parameter constraints; accepted modules pass all
  struct and function checks.
* `ptbStep_sound` (and per-command lemmas): every accepted PTB command
  preserves total value (supply/balance), object-id uniqueness where the input
  state has unique ids, and obeys the modelled ownership/mutability/version
  checks (no object is mutated unless owned by the sender or shared and
  mutable; transfer requires sender ownership and clears mutability; split
  creates a sender-owned coin whose balance is deducted from the target with
  unchanged total value; merge keeps the sum; moveCall removes moved objects
  and adds their balance to inflight).
* `ptbRun_sound`: accepted sequences of PTB commands preserve total value,
  uniqueness and the ownership/mutability discipline step by step.

## Honest TCB / limitations (what is outside this model)

This is **not** the full Sui Move bytecode verifier nor the full PTB runtime.
It does not model: the full reference/borrow checker or NLL borrow checker,
control flow / branch join typing, full local/stack type inference, function
body refinement against bytecode, Move's full conditional-ability inference for
unbounded type parameters (here parameter bounds are explicit constraints),
full cross-module struct recursion, the real Move bytecode format, actual
`MoveCall` body effects (coin/balance operations inside a callee are abstracted
by `inflight`; object creation/transfer inside a callee is outside), gas,
digests, real transaction hashing, epoch/consensus commit versions, dynamic
fields, and full Sui entry signature rules beyond the modelled no-type-param /
no-result / no-reference fragment. The proofs use only Lean's core library;
`#print axioms` of the main theorems is `[propext, Classical.choice,
Quot.sound]` (or a subset thereof).
-/

namespace Spec
namespace MoveVerifier

/-- Module/struct/function names use Lean names. -/
abbrev Name := Lean.Name

/-! ## Abilities -/

structure Abilities where
  copy : Bool
  drop : Bool
  store : Bool
  key : Bool
  deriving Repr, DecidableEq

/-- The empty ability set. -/
def Abilities.none : Abilities := ⟨false, false, false, false⟩

/-- Ability-wise union. -/
def Abilities.union (a b : Abilities) : Abilities :=
  ⟨a.copy || b.copy, a.drop || b.drop, a.store || b.store, a.key || b.key⟩

/-- `haveAb.contains need` means `haveAb` has every ability that `need` requires. -/
def Abilities.contains (haveAb need : Abilities) : Bool :=
  (!need.copy || haveAb.copy) && (!need.drop || haveAb.drop) &&
  (!need.store || haveAb.store) && (!need.key || haveAb.key)

/-- Ability predicates requested by the task. -/
def hasCopy (a : Abilities) : Bool := a.copy
def hasDrop (a : Abilities) : Bool := a.drop
def hasStore (a : Abilities) : Bool := a.store
def hasKey (a : Abilities) : Bool := a.key

/-- Abilities of the scalar/base types used by the modelled fragment. -/
def scalarAbilities : Name → Abilities
  | `u64 => ⟨true, true, true, false⟩
  | `u128 => ⟨true, true, true, false⟩
  | `u256 => ⟨true, true, true, false⟩
  | `bool => ⟨true, true, true, false⟩
  | `address => ⟨true, true, true, false⟩
  | `signer => ⟨false, true, false, false⟩
  | `UID => ⟨false, false, true, false⟩
  | _ => Abilities.none

/-! ## Types, generic parameters and declarations -/

/-- Move-level types in the modelled fragment. `param i` is a type parameter
of the enclosing declaration by position. -/
inductive MTy where
  | base (name : Name)
  | ref (mutable : Bool) (inner : MTy)
  | param (i : Nat)
  | struct (module : Name) (name : Name) (args : List MTy)
  deriving Repr

mutual
/-- Structural Boolean equality for `MTy`. -/
def MTy.beq : MTy → MTy → Bool
  | .base a, .base b => a == b
  | .ref m a, .ref n b => (m == n) && a.beq b
  | .param i, .param j => i == j
  | .struct m n as, .struct m' n' bs => (m == m') && (n == n') && MTy.listBeq as bs
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

def MTy.listBeq : List MTy → List MTy → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && MTy.listBeq as bs
  | _, _ => false
termination_by as bs => sizeOf as + sizeOf bs
end

/-- Instantiate type parameters by positional arguments. -/
def MTy.subst (args : List MTy) : MTy → MTy
  | .base n => .base n
  | .ref m t => .ref m (t.subst args)
  | .param i => match args[i]? with | some t => t | none => .param i
  | .struct m n ts => .struct m n (ts.map (fun t => t.subst args))

/-- Whether the type mentions type parameter `i`. -/
def MTy.usesParam (i : Nat) : MTy → Bool
  | .base _ => false
  | .param j => i == j
  | .ref _ t => t.usesParam i
  | .struct _ _ ts => ts.any (fun t => t.usesParam i)

/-- Whether a type is a reference. -/
def MTy.isRef : MTy → Bool
  | .ref _ _ => true
  | _ => false

/-- Structural check for struct field types: no references, and struct
references only to the current module and names already in `allowed`. -/
def MTy.fieldRefsAllowed (modName : Name) (allowed : List Name) : MTy → Bool
  | .base _ => true
  | .param _ => true
  | .ref _ _ => false
  | .struct m n args =>
      m == modName && allowed.contains n &&
      args.all (fun t => t.fieldRefsAllowed modName allowed)

structure GenericParam where
  name : Name
  constraints : Abilities
  phantom : Bool
  deriving Repr

structure FieldDecl where
  name : Name
  ty : MTy
  deriving Repr

structure StructDef where
  name : Name
  params : List GenericParam
  fields : List FieldDecl
  abilities : Abilities
  deriving Repr

inductive Visibility where
  | priv
  | pub
  | pubFriend
  | entry
  | pubEntry
  deriving Repr

/-- Where a call originates: a PTB command or another Move module. -/
inductive CallOrigin where
  | ptb
  | module (caller : Name)
  deriving Repr, DecidableEq

/-- Small linear instruction IR for function bodies. Stack convention: lists
are top-first; a list of call/field/parameter types is matched in the order
written (first parameter on top of the stack). -/
inductive Instr where
  | moveLoc (i : Nat)
  | copyLoc (i : Nat)
  | stLoc (i : Nat)
  | drop
  | pack (module : Name) (name : Name) (typeArgs : List MTy)
  | unpack (module : Name) (name : Name) (typeArgs : List MTy)
  | call (module : Name) (name : Name) (typeArgs : List MTy)
  deriving Repr

structure FunctionDef where
  name : Name
  visibility : Visibility
  typeParams : List GenericParam
  params : List MTy
  results : List MTy
  /-- Additional locals after the parameters; each starts uninitialized. -/
  extraLocals : List MTy := []
  body : List Instr
  deriving Repr

structure Module where
  name : Name
  friends : List Name
  structs : List StructDef
  functions : List FunctionDef
  deriving Repr

structure Program where
  modules : List Module
  deriving Repr

/-! ## Errors -/

inductive VErr where
  | unknownModule (m : Name)
  | unknownStruct (m s : Name)
  | unknownFunction (m f : Name)
  | arityMismatch
  | badTypeArg
  | typeTooDeep
  | badField
  | notCopy
  | notDrop
  | localOutOfRange
  | localUninit
  | localOccupied
  | stackUnderflow
  | stackMismatch
  | nonLinearReturn
  | visibility
  | entrySignature
  | duplicateStruct
  | duplicateField
  | recursiveStruct
  | missingUid
  | objectNotFound
  | versionMismatch
  | immutableObject
  | ownerMismatch
  | notACoin
  | coinTypeMismatch
  | insufficientBalance
  | duplicateObject
  | doubleUse
  | moveCallArgType
  deriving Repr, DecidableEq

/-! ## Lookup and ability checking -/

def findModule : List Module → Name → Option Module
  | [], _ => none
  | m :: ms, n => if m.name = n then some m else findModule ms n

def findStruct : List StructDef → Name → Option StructDef
  | [], _ => none
  | s :: ss, n => if s.name = n then some s else findStruct ss n

def findFunction : List FunctionDef → Name → Option FunctionDef
  | [], _ => none
  | f :: fs, n => if f.name = n then some f else findFunction fs n

def findStructInProgram (w : Program) (modName structName : Name) : Option StructDef :=
  match findModule w.modules modName with
  | none => none
  | some m => findStruct m.structs structName

mutual
/-- Check that `args` satisfy the generic parameter ability constraints
`params`, returning the abilities of each argument. Fuel bounds type nesting. -/
def checkArgsWith (w : Program) :
    Nat → List Abilities → List GenericParam → List MTy → Except VErr (List Abilities)
  | _, _, [], [] => .ok []
  | 0, _, _, _ => .error .typeTooDeep
  | f + 1, bounds, p :: ps, a :: args =>
      match typeAbilitiesWith w f bounds a with
      | .error e => .error e
      | .ok ab =>
          if p.constraints.contains ab then
            match checkArgsWith w f bounds ps args with
            | .error e => .error e
            | .ok abs => .ok (ab :: abs)
          else .error .badTypeArg
  | _, _, _, _ => .error .arityMismatch
termination_by f _ _ _ => f

/-- Ability computation for a type under the abilities of in-scope type
parameters `bounds`. Struct instantiations check their type arguments and
return the struct's declared abilities. -/
def typeAbilitiesWith (w : Program) :
    Nat → List Abilities → MTy → Except VErr Abilities
  | _, _, .base n => .ok (scalarAbilities n)
  | _, _, .ref isMut _ =>
      if isMut then .ok ⟨false, true, false, false⟩
      else .ok ⟨true, true, false, false⟩
  | _, bounds, .param i =>
      match bounds[i]? with
      | some ab => .ok ab
      | none => .error .badTypeArg
  | 0, _, .struct m n _ => .error (.unknownStruct m n)
  | f + 1, bounds, .struct m n args =>
      match findStructInProgram w m n with
      | none => .error (.unknownStruct m n)
      | some s =>
          match checkArgsWith w f bounds s.params args with
          | .error e => .error e
          | .ok _ => .ok s.abilities
termination_by f _ _ => f
end

/-- A type is well formed under `bounds` if its ability computation succeeds. -/
def TyWF (w : Program) (fuel : Nat) (bounds : List Abilities) (t : MTy) : Prop :=
  ∃ ab, typeAbilitiesWith w fuel bounds t = .ok ab

/-- Check a list of types for well-formedness. -/
def checkTys (w : Program) (fuel : Nat) (bounds : List Abilities) : List MTy → Except VErr Unit
  | [] => .ok ()
  | t :: ts =>
      match typeAbilitiesWith w fuel bounds t with
      | .error e => .error e
      | .ok _ => checkTys w fuel bounds ts

theorem checkTys_sound {w : Program} {fuel : Nat} {bounds : List Abilities} {ts : List MTy}
    (h : checkTys w fuel bounds ts = .ok ()) :
    ∀ t ∈ ts, TyWF w fuel bounds t := by
  induction ts with
  | nil => intro t ht; cases ht
  | cons t ts ih =>
      simp only [checkTys] at h
      cases ht : typeAbilitiesWith w fuel bounds t with
      | error e => simp only [ht] at h; cases h
      | ok ab =>
          simp only [ht] at h
          intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨ab, ht⟩
          · exact ih h x hx

/-! ## Visibility, entry checks and calls -/

def FunctionDef.isPublic (f : FunctionDef) : Bool :=
  match f.visibility with
  | .pub | .pubEntry => true
  | _ => false

def FunctionDef.isEntry (f : FunctionDef) : Bool :=
  match f.visibility with
  | .entry | .pubEntry => true
  | _ => false

/-- Visibility rule for a call from a PTB or a module. -/
def canCall (calleeMod : Module) (callee : FunctionDef) : CallOrigin → Bool
  | .ptb =>
      match callee.visibility with
      | .pub | .entry | .pubEntry => true
      | .priv | .pubFriend => false
  | .module caller =>
      if caller = calleeMod.name then true
      else
        match callee.visibility with
        | .pub | .pubEntry => true
        | .pubFriend => calleeMod.friends.contains caller
        | .priv | .entry => false

/-- Entry-function signature fragment: non-generic, no results, no reference
parameters. Non-entry functions are trivially accepted. -/
def entrySigOK (f : FunctionDef) : Except VErr Unit :=
  if f.isEntry then
    if f.typeParams.isEmpty then
      if f.results.isEmpty then
        if f.params.any (fun t => MTy.isRef t) then .error .entrySignature
        else .ok ()
      else .error .entrySignature
    else .error .entrySignature
  else .ok ()

/-- Abilities of a function's type parameters (the bounds for its body). -/
def FunctionDef.bounds (f : FunctionDef) : List Abilities :=
  f.typeParams.map (fun p => p.constraints)

/-- Check a call: module/function existence, visibility, entry signature,
callee type-argument constraints, and instantiated parameter/result
well-formedness. Type arguments are checked in the caller's `bounds`. -/
def checkCall (w : Program) (fuel : Nat) (bounds : List Abilities) (origin : CallOrigin)
    (calleeMod callee : Name) (typeArgs : List MTy) :
    Except VErr (List MTy × List MTy) :=
  match findModule w.modules calleeMod with
  | none => .error (.unknownModule calleeMod)
  | some m =>
      match findFunction m.functions callee with
      | none => .error (.unknownFunction calleeMod callee)
      | some f =>
          if !canCall m f origin then .error .visibility
          else
            match entrySigOK f with
            | .error e => .error e
            | .ok () =>
                match checkArgsWith w fuel bounds f.typeParams typeArgs with
                | .error e => .error e
                | .ok _ =>
                    let ps := f.params.map (fun t => t.subst typeArgs)
                    let rs := f.results.map (fun t => t.subst typeArgs)
                    match checkTys w fuel bounds (ps ++ rs) with
                    | .error e => .error e
                    | .ok () => .ok (ps, rs)

/-! ## Function-state checker -/

/-- Typed locals and stack; stack is top-first. -/
structure FnState where
  locals : List (Option MTy)
  stack : List MTy
  deriving Repr

/-- Initial state of a function body: parameters initialized, extra locals
uninitialized, empty stack. -/
def FunctionDef.initState (f : FunctionDef) : FnState :=
  { locals := f.params.map some ++ f.extraLocals.map (fun _ => none), stack := [] }

/-- Pop the given top-first type list from the stack, returning the rest. -/
def popTypes : List MTy → List MTy → Option (List MTy)
  | [], ts => some ts
  | t :: need, u :: ts => if MTy.beq u t then popTypes need ts else none
  | _, [] => none

theorem popTypes_mem {need ts rest : List MTy} (h : popTypes need ts = some rest) :
    ∀ x ∈ rest, x ∈ ts := by
  induction need generalizing ts with
  | nil =>
      simp only [popTypes, Option.some.injEq] at h
      subst h
      intro x hx
      exact hx
  | cons a need ih =>
      cases ts with
      | nil => simp only [popTypes] at h; cases h
      | cons b ts =>
          simp only [popTypes] at h
          cases hb : MTy.beq b a with
          | false => simp only [hb] at h; cases h
          | true =>
              simp only [hb] at h
              have hm := ih h
              intro x hx
              rw [List.mem_cons]
              exact Or.inr (hm x hx)

/-- One instruction's checker. -/
def checkInstr (w : Program) (fuel : Nat) (modName : Name) (bounds : List Abilities)
    (ins : Instr) (σ : FnState) : Except VErr FnState :=
  match ins with
  | .moveLoc i =>
      match σ.locals[i]? with
      | none => .error .localOutOfRange
      | some none => .error .localUninit
      | some (some t) =>
          match typeAbilitiesWith w fuel bounds t with
          | .error e => .error e
          | .ok _ => .ok { σ with locals := σ.locals.set i none, stack := t :: σ.stack }
  | .copyLoc i =>
      match σ.locals[i]? with
      | none => .error .localOutOfRange
      | some none => .error .localUninit
      | some (some t) =>
          match typeAbilitiesWith w fuel bounds t with
          | .error e => .error e
          | .ok ab =>
              if hasCopy ab then
                .ok { σ with stack := t :: σ.stack }
              else .error .notCopy
  | .stLoc i =>
      match σ.stack with
      | [] => .error .stackUnderflow
      | t :: rest =>
          match σ.locals[i]? with
          | none => .error .localOutOfRange
          | some (some _) => .error .localOccupied
          | some none =>
              match typeAbilitiesWith w fuel bounds t with
              | .error e => .error e
              | .ok _ =>
                  .ok { σ with locals := σ.locals.set i (some t), stack := rest }
  | .drop =>
      match σ.stack with
      | [] => .error .stackUnderflow
      | t :: rest =>
          match typeAbilitiesWith w fuel bounds t with
          | .error e => .error e
          | .ok ab =>
              if hasDrop ab then .ok { σ with stack := rest } else .error .notDrop
  | .pack m s targs =>
      match findStructInProgram w m s with
      | none => .error (.unknownStruct m s)
      | some sd =>
          match typeAbilitiesWith w fuel bounds (MTy.struct m s targs) with
          | .error e => .error e
          | .ok _ =>
              match popTypes (sd.fields.map (fun f => f.ty.subst targs)) σ.stack with
              | none => .error .stackMismatch
              | some rest => .ok { σ with stack := MTy.struct m s targs :: rest }
  | .unpack m s targs =>
      match findStructInProgram w m s with
      | none => .error (.unknownStruct m s)
      | some sd =>
          match σ.stack with
          | [] => .error .stackUnderflow
          | t :: rest =>
              if MTy.beq t (MTy.struct m s targs) then
                match typeAbilitiesWith w fuel bounds (MTy.struct m s targs) with
                | .error e => .error e
                | .ok _ =>
                    match checkTys w fuel bounds (sd.fields.map (fun f => f.ty.subst targs)) with
                    | .error e => .error e
                    | .ok () =>
                        .ok { σ with stack := (sd.fields.map (fun f => f.ty.subst targs)) ++ rest }
              else .error .stackMismatch
  | .call m f targs =>
      match checkCall w fuel bounds (.module modName) m f targs with
      | .error e => .error e
      | .ok (ps, rs) =>
          match popTypes ps σ.stack with
          | none => .error .stackMismatch
          | some rest => .ok { σ with stack := rs ++ rest }

/-- Run the checker over a straight-line instruction list. -/
def runInstrs (w : Program) (fuel : Nat) (modName : Name) (bounds : List Abilities) :
    List Instr → FnState → Except VErr FnState
  | [], σ => .ok σ
  | ins :: rest, σ =>
      match checkInstr w fuel modName bounds ins σ with
      | .error e => .error e
      | .ok σ' => runInstrs w fuel modName bounds rest σ'

/-! ## Ability soundness lemmas -/

/-- Accepted generic type arguments: the lists match in length and every type
argument has abilities containing the corresponding parameter constraints. -/
theorem checkArgsWith_sound {w : Program} :
    ∀ (fuel : Nat) (bounds : List Abilities) (params : List GenericParam) (args : List MTy)
      (abs : List Abilities),
      checkArgsWith w fuel bounds params args = .ok abs →
      params.length = args.length ∧ abs.length = args.length ∧
      ∀ (i : Nat) (p : GenericParam) (a : MTy), params[i]? = some p → args[i]? = some a →
        ∃ f ab, f ≤ fuel ∧ typeAbilitiesWith w f bounds a = .ok ab ∧
          p.constraints.contains ab = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro bounds params args abs h
      cases params with
      | nil =>
          cases args with
          | nil =>
              simp only [checkArgsWith, Except.ok.injEq] at h
              cases h
              refine ⟨rfl, rfl, ?_⟩
              intro i p a hp
              simp at hp
          | cons _ _ => simp only [checkArgsWith] at h; cases h
      | cons _ _ =>
          cases args <;> simp only [checkArgsWith] at h
          all_goals cases h
  | succ f ih =>
      intro bounds params args abs h
      cases params with
      | nil =>
          cases args with
          | nil =>
              simp only [checkArgsWith, Except.ok.injEq] at h
              cases h
              refine ⟨rfl, rfl, ?_⟩
              intro i p a hp
              simp at hp
          | cons _ _ => simp only [checkArgsWith] at h; cases h
      | cons p ps =>
          cases args with
          | nil => simp only [checkArgsWith] at h; cases h
          | cons a args =>
              simp only [checkArgsWith] at h
              cases ht : typeAbilitiesWith w f bounds a with
              | error e => simp only [ht] at h; cases h
              | ok ab =>
                  simp only [ht] at h
                  cases hc : p.constraints.contains ab with
                  | false => simp only [hc] at h; cases h
                  | true =>
                      simp only [hc, ite_true] at h
                      cases hr : checkArgsWith w f bounds ps args with
                      | error e => simp only [hr] at h; cases h
                      | ok abs' =>
                          simp only [hr, Except.ok.injEq] at h
                          subst abs
                          obtain ⟨hlen, hlenabs, hprop⟩ := ih bounds ps args abs' hr
                          refine ⟨?_, ?_, ?_⟩
                          · simp only [List.length_cons, hlen]
                          · simp only [List.length_cons, hlenabs]
                          · intro i p' a' hp ha
                            cases i with
                            | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha
                                subst hp; subst ha
                                exact ⟨f, ab, Nat.le_succ f, ht, hc⟩
                            | succ i =>
                                simp only [List.getElem?_cons_succ] at hp ha
                                obtain ⟨f', ab', hle, hta, hsub⟩ := hprop i p' a' hp ha
                                exact ⟨f', ab', Nat.le_trans hle (Nat.le_succ f), hta, hsub⟩

/-- An accepted struct type reveals the resolved struct, its declared
abilities, and an accepted argument check. -/
theorem typeAbilitiesWith_struct_args {w : Program} {fuel : Nat} {bounds : List Abilities}
    {m n : Name} {targs : List MTy} {ab : Abilities}
    (h : typeAbilitiesWith w fuel bounds (.struct m n targs) = .ok ab) :
    ∃ f sd abs, fuel = f + 1 ∧ findStructInProgram w m n = some sd ∧
      ab = sd.abilities ∧ checkArgsWith w f bounds sd.params targs = .ok abs := by
  cases fuel with
  | zero => simp only [typeAbilitiesWith] at h; cases h
  | succ f =>
      simp only [typeAbilitiesWith] at h
      cases hs : findStructInProgram w m n with
      | none => simp only [hs] at h; cases h
      | some sd =>
          simp only [hs] at h
          cases hc : checkArgsWith w f bounds sd.params targs with
          | error e => simp only [hc] at h; cases h
          | ok abs =>
              simp only [hc, Except.ok.injEq] at h
              refine ⟨f, sd, abs, rfl, ?_, h.symm, ?_⟩
              · rfl
              · exact hc

/-- A struct whose ability check succeeds: every type argument satisfies the
declared generic parameter constraints. -/
theorem typeAbilitiesWith_struct_constraints {w : Program} {fuel : Nat}
    {bounds : List Abilities} {m n : Name} {targs : List MTy} {ab : Abilities}
    (h : typeAbilitiesWith w fuel bounds (.struct m n targs) = .ok ab) :
    ∃ sd, findStructInProgram w m n = some sd ∧
      sd.params.length = targs.length ∧
      ∀ (i : Nat) (p : GenericParam) (a : MTy), sd.params[i]? = some p → targs[i]? = some a →
        ∃ f ab', f ≤ fuel ∧ typeAbilitiesWith w f bounds a = .ok ab' ∧
          p.constraints.contains ab' = true := by
  obtain ⟨f, sd, abs, hfuel, hs, _, hc⟩ := typeAbilitiesWith_struct_args h
  subst fuel
  obtain ⟨hlen, _, hprop⟩ := checkArgsWith_sound f bounds sd.params targs abs hc
  refine ⟨sd, hs, hlen, ?_⟩
  intro i p a hp ha
  obtain ⟨f', ab', hle, hta, hsub⟩ := hprop i p a hp ha
  exact ⟨f', ab', Nat.le_trans hle (Nat.le_succ f), hta, hsub⟩

/-! ## Struct well-formedness -/

/-- Abilities required of every field by a struct's declared abilities:
`key` requires `store` on fields; `key` is not required of fields. -/
def fieldRequirement (a : Abilities) : Abilities :=
  { copy := a.copy, drop := a.drop, store := a.store || a.key, key := false }

/-- Phantom parameters are not used in fields. -/
def phantomOK (sd : StructDef) : Bool :=
  (List.range sd.params.length).all (fun i =>
    match sd.params[i]? with
    | some p => (!p.phantom) || !(sd.fields.any (fun f => f.ty.usesParam i))
    | none => true)

/-- A `key` struct starts with `id : UID`. -/
def keyFieldOK (sd : StructDef) : Bool :=
  if sd.abilities.key then
    match sd.fields with
    | f :: _ => (f.name == `id) && MTy.beq f.ty (.base `UID)
    | [] => false
  else true

/-- Every field has the abilities required by the struct. -/
def fieldsAbilityOK (w : Program) (fuel : Nat) (sd : StructDef) : Bool :=
  let bounds := sd.params.map (fun p => p.constraints)
  sd.fields.all (fun f =>
    match typeAbilitiesWith w fuel bounds f.ty with
    | .ok ab => ab.contains (fieldRequirement sd.abilities)
    | .error _ => false)

/-- Check one struct in declaration order; `allowed` are earlier local struct
names. -/
def checkStruct (w : Program) (fuel : Nat) (modName : Name) (allowed : List Name)
    (sd : StructDef) : Except VErr Unit :=
  if allowed.contains sd.name then .error .duplicateStruct
  else if !phantomOK sd then .error .badField
  else if !(sd.fields.all (fun f => f.ty.fieldRefsAllowed modName allowed)) then
    .error .recursiveStruct
  else if !keyFieldOK sd then .error .missingUid
  else if !fieldsAbilityOK w fuel sd then .error .badField
  else .ok ()

/-- Check a module's structs sequentially, growing the set of allowed earlier
local names. -/
def checkStructs (w : Program) (fuel : Nat) (modName : Name) :
    List Name → List StructDef → Except VErr Unit
  | _, [] => .ok ()
  | allowed, sd :: rest =>
      match checkStruct w fuel modName allowed sd with
      | .error e => .error e
      | .ok () => checkStructs w fuel modName (sd.name :: allowed) rest

/-- Struct-level predicate established by a successful `checkStruct`. -/
structure StructOK (w : Program) (fuel : Nat) (modName : Name) (allowed : List Name)
    (sd : StructDef) : Prop where
  fresh : allowed.contains sd.name = false
  phantom : phantomOK sd = true
  fieldsRefs : ∀ f ∈ sd.fields, f.ty.fieldRefsAllowed modName allowed = true
  keyField : keyFieldOK sd = true
  fieldsAbility : fieldsAbilityOK w fuel sd = true

/-- Recursive struct-list predicate established by `checkStructs`. -/
def StructsOK (w : Program) (fuel : Nat) (modName : Name) :
    List Name → List StructDef → Prop
  | _, [] => True
  | allowed, sd :: rest =>
      StructOK w fuel modName allowed sd ∧
      StructsOK w fuel modName (sd.name :: allowed) rest

theorem checkStruct_sound {w : Program} {fuel : Nat} {modName : Name} {allowed : List Name}
    {sd : StructDef} (h : checkStruct w fuel modName allowed sd = .ok ()) :
    StructOK w fuel modName allowed sd := by
  unfold checkStruct at h
  by_cases h1 : allowed.contains sd.name = true
  · simp only [h1, ite_true] at h; cases h
  · simp only [h1] at h
    by_cases h2 : phantomOK sd = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false] at h
      by_cases h3 : sd.fields.all (fun f => f.ty.fieldRefsAllowed modName allowed) = true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false] at h
        by_cases h4 : keyFieldOK sd = true
        · simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false] at h
          by_cases h5 : fieldsAbilityOK w fuel sd = true
          · simp only [h5, Bool.not_true, Bool.false_eq_true, ite_false] at h
            have h1f : allowed.contains sd.name = false := by simpa using h1
            exact ⟨h1f, h2, List.all_eq_true.mp h3, h4, h5⟩
          · simp only [h5, Bool.not_false, ite_true] at h; cases h
        · simp only [h4, Bool.not_false, ite_true] at h; cases h
      · simp only [h3, Bool.not_false, ite_true] at h; cases h
    · simp only [h2, Bool.not_false, ite_true] at h; cases h

theorem fieldsAbilityOK_sound {w : Program} {fuel : Nat} {sd : StructDef}
    (h : fieldsAbilityOK w fuel sd = true) :
    ∀ f ∈ sd.fields,
      ∃ ab, typeAbilitiesWith w fuel (sd.params.map (fun p => p.constraints)) f.ty = .ok ab ∧
        ab.contains (fieldRequirement sd.abilities) = true := by
  unfold fieldsAbilityOK at h
  rw [List.all_eq_true] at h
  intro f hf
  have h1 := h f hf
  cases ht : typeAbilitiesWith w fuel (sd.params.map (fun p => p.constraints)) f.ty with
  | error e => simp only [ht] at h1; cases h1
  | ok ab =>
      simp only [ht] at h1
      exact ⟨ab, rfl, h1⟩

theorem keyFieldOK_sound {sd : StructDef} (hk : sd.abilities.key = true)
    (h : keyFieldOK sd = true) :
    ∃ f rest, sd.fields = f :: rest ∧ f.name = `id ∧ MTy.beq f.ty (.base `UID) = true := by
  unfold keyFieldOK at h
  simp only [hk, ite_true] at h
  cases hf : sd.fields with
  | nil => simp only [hf] at h; cases h
  | cons f rest =>
      simp only [hf, Bool.and_eq_true] at h
      refine ⟨f, rest, rfl, ?_, h.2⟩
      exact beq_iff_eq.mp h.1

theorem phantomOK_sound {sd : StructDef} (h : phantomOK sd = true) :
    ∀ (i : Nat) (p : GenericParam), sd.params[i]? = some p → p.phantom = true →
      ∀ f ∈ sd.fields, f.ty.usesParam i = false := by
  unfold phantomOK at h
  rw [List.all_eq_true] at h
  intro i p hp hph f hf
  have hi : i ∈ List.range sd.params.length := by
    rw [List.mem_range]
    exact (List.getElem?_eq_some_iff.mp hp).1
  have h1 := h i hi
  simp only [hp, hph, Bool.not_true, Bool.false_or] at h1
  -- h1 : (!fields.any ...) = true
  by_cases hany : sd.fields.any (fun f => f.ty.usesParam i) = true
  · have hmem := List.any_eq_true.mp hany
    obtain ⟨f0, hf0, huse⟩ := hmem
    -- need contradiction with h1; h1 simplifies to false? 
    simp only [hany] at h1; cases h1
  · -- want usesParam = false
    have hfalse : (sd.fields.any (fun f => f.ty.usesParam i)) = false := by
      cases hcase : sd.fields.any (fun f => f.ty.usesParam i) with
      | false => rfl
      | true => exact absurd hcase hany
    have hmem : f ∈ sd.fields := hf
    -- derive by contradiction if usesParam true
    cases hu : f.ty.usesParam i with
    | false => rfl
    | true =>
        have : sd.fields.any (fun f => f.ty.usesParam i) = true :=
          List.any_eq_true.mpr ⟨f, hmem, hu⟩
        rw [hfalse] at this
        cases this

theorem checkStructs_sound {w : Program} {fuel : Nat} {modName : Name} :
    ∀ (allowed : List Name) (list : List StructDef),
      checkStructs w fuel modName allowed list = .ok () →
      StructsOK w fuel modName allowed list
  | allowed, [], _ => trivial
  | allowed, sd :: rest, h => by
      simp only [checkStructs] at h
      cases hc : checkStruct w fuel modName allowed sd with
      | error e => simp only [hc] at h; cases h
      | ok u =>
          simp only [hc] at h
          exact ⟨checkStruct_sound hc, checkStructs_sound (sd.name :: allowed) rest h⟩

/-! ## Function checks -/

/-- Entry-signature predicate extracted from `entrySigOK`. -/
def EntryOK (f : FunctionDef) : Prop :=
  f.isEntry = true → f.typeParams.isEmpty = true ∧ f.results.isEmpty = true ∧
    f.params.any MTy.isRef = false

theorem entrySigOK_sound {f : FunctionDef} (h : entrySigOK f = .ok ()) : EntryOK f := by
  intro hentry
  unfold entrySigOK at h
  simp only [hentry, ite_true] at h
  by_cases ht : f.typeParams.isEmpty = true
  · simp only [ht, ite_true] at h
    by_cases hr : f.results.isEmpty = true
    · simp only [hr, ite_true] at h
      by_cases href : f.params.any MTy.isRef = true
      · simp only [href, ite_true] at h; cases h
      · simp only [href] at h
        exact ⟨ht, hr, by simpa using href⟩
    · simp only [hr] at h; cases h
  · simp only [ht] at h; cases h

/-- `localsOK` witness: every initialized local has an ability computation and
its type has `drop` (the return linearity condition). -/
def localsOK (w : Program) (fuel : Nat) (bounds : List Abilities) (st : FnState) : Bool :=
  st.locals.all (fun slot =>
    match slot with
    | none => true
    | some t =>
        match typeAbilitiesWith w fuel bounds t with
        | .ok ab => hasDrop ab
        | .error _ => false)

theorem localsOK_sound {w : Program} {fuel : Nat} {bounds : List Abilities} {st : FnState}
    (h : localsOK w fuel bounds st = true) :
    ∀ slot ∈ st.locals,
      match slot with
      | none => True
      | some t => ∃ ab, typeAbilitiesWith w fuel bounds t = .ok ab ∧ hasDrop ab = true := by
  unfold localsOK at h
  rw [List.all_eq_true] at h
  intro slot hs
  have h1 := h slot hs
  cases slot with
  | none => trivial
  | some t =>
      cases ht : typeAbilitiesWith w fuel bounds t with
      | error e => simp only [ht] at h1; cases h1
      | ok ab =>
          simp only [ht] at h1
          exact ⟨ab, ht, h1⟩

/-- Whole-function checker: entry signature, signature types, checked body,
final stack matching results, and no non-drop locals left at return. -/
def checkFunction (w : Program) (fuel : Nat) (modName : Name) (f : FunctionDef) :
    Except VErr Unit :=
  match entrySigOK f with
  | .error e => .error e
  | .ok () =>
      match checkTys w fuel f.bounds (f.params ++ f.results) with
      | .error e => .error e
      | .ok () =>
          match runInstrs w fuel modName f.bounds f.body f.initState with
          | .error e => .error e
          | .ok fin =>
              if MTy.listBeq fin.stack f.results then
                if localsOK w fuel f.bounds fin then .ok ()
                else .error .nonLinearReturn
              else .error .stackMismatch

/-- Predicate established by a successful `checkFunction`. -/
def FunctionOK (w : Program) (fuel : Nat) (modName : Name) (f : FunctionDef) : Prop :=
  EntryOK f ∧
  (∀ t ∈ f.params ++ f.results, TyWF w fuel f.bounds t) ∧
  ∃ fin, runInstrs w fuel modName f.bounds f.body f.initState = .ok fin ∧
    MTy.listBeq fin.stack f.results = true ∧
    ∀ slot ∈ fin.locals,
      match slot with
      | none => True
      | some t => ∃ ab, typeAbilitiesWith w fuel f.bounds t = .ok ab ∧ hasDrop ab = true

theorem checkFunction_sound {w : Program} {fuel : Nat} {modName : Name}
    {f : FunctionDef} (h : checkFunction w fuel modName f = .ok ()) :
    FunctionOK w fuel modName f := by
  unfold checkFunction at h
  cases he : entrySigOK f with
  | error e => simp only [he] at h; cases h
  | ok u =>
      simp only [he] at h
      have hentry := entrySigOK_sound he
      cases hs : checkTys w fuel f.bounds (f.params ++ f.results) with
      | error e => simp only [hs] at h; cases h
      | ok u2 =>
          simp only [hs] at h
          have hsig := checkTys_sound hs
          cases hr : runInstrs w fuel modName f.bounds f.body f.initState with
          | error e => simp only [hr] at h; cases h
          | ok fin =>
              simp only [hr] at h
              by_cases hlist : MTy.listBeq fin.stack f.results = true
              · simp only [hlist, ite_true] at h
                by_cases hloc : localsOK w fuel f.bounds fin = true
                · simp only [hloc, ite_true] at h
                  exact ⟨hentry, hsig, fin, hr, hlist, localsOK_sound hloc⟩
                · simp only [hloc] at h; cases h
              · simp only [hlist] at h; cases h

/-! ## Call soundness -/

/-- Facts extracted from an accepted `checkCall`. -/
structure CallSig (w : Program) (fuel : Nat) (bounds : List Abilities) (origin : CallOrigin)
    (calleeMod callee : Name) (typeArgs : List MTy) (ps rs : List MTy) : Prop where
  modExists : ∃ m, findModule w.modules calleeMod = some m
  fnExists : ∃ m f, findModule w.modules calleeMod = some m ∧
    findFunction m.functions callee = some f
  vis : ∃ m f, findModule w.modules calleeMod = some m ∧
    findFunction m.functions callee = some f ∧ canCall m f origin = true
  entry : ∃ m f, findModule w.modules calleeMod = some m ∧
    findFunction m.functions callee = some f ∧ EntryOK f
  argsOK : ∃ m f abs, findModule w.modules calleeMod = some m ∧
    findFunction m.functions callee = some f ∧
    checkArgsWith w fuel bounds f.typeParams typeArgs = .ok abs
  psEq : ∃ m f, findModule w.modules calleeMod = some m ∧
    findFunction m.functions callee = some f ∧
    ps = f.params.map (fun t => t.subst typeArgs)
  rsEq : ∃ m f, findModule w.modules calleeMod = some m ∧
    findFunction m.functions callee = some f ∧
    rs = f.results.map (fun t => t.subst typeArgs)

theorem checkCall_sound {w : Program} {fuel : Nat} {bounds : List Abilities}
    {origin : CallOrigin} {calleeMod callee : Name} {typeArgs : List MTy}
    {ps rs : List MTy}
    (h : checkCall w fuel bounds origin calleeMod callee typeArgs = .ok (ps, rs)) :
    CallSig w fuel bounds origin calleeMod callee typeArgs ps rs ∧
      ∀ t ∈ ps ++ rs, TyWF w fuel bounds t := by
  unfold checkCall at h
  cases hm : findModule w.modules calleeMod with
  | none => simp only [hm] at h; cases h
  | some m =>
      simp only [hm] at h
      cases hf : findFunction m.functions callee with
      | none => simp only [hf] at h; cases h
      | some f =>
          simp only [hf] at h
          by_cases hv : canCall m f origin = true
          · simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false] at h
            cases he : entrySigOK f with
            | error e => simp only [he] at h; cases h
            | ok u =>
                simp only [he] at h
                have hentry := entrySigOK_sound he
                cases ha : checkArgsWith w fuel bounds f.typeParams typeArgs with
                | error e => simp only [ha] at h; cases h
                | ok abs =>
                    simp only [ha] at h
                    let ps0 := List.map (fun t => MTy.subst typeArgs t) f.params
                    let rs0 := List.map (fun t => MTy.subst typeArgs t) f.results
                    cases ht : checkTys w fuel bounds
                        (List.map (fun t => MTy.subst typeArgs t) f.params ++
                         List.map (fun t => MTy.subst typeArgs t) f.results) with
                    | error e => simp only [ht] at h; cases h
                    | ok u2 =>
                        simp only [ht] at h
                        simp only [Except.ok.injEq] at h
                        have hps : ps0 = ps := congrArg Prod.fst h
                        have hrs : rs0 = rs := congrArg Prod.snd h
                        have hsig : CallSig w fuel bounds origin calleeMod callee typeArgs ps rs := by
                          refine ⟨⟨m, hm⟩, ⟨m, f, hm, hf⟩, ⟨m, f, hm, hf, hv⟩,
                            ⟨m, f, hm, hf, hentry⟩, ⟨m, f, abs, hm, hf, ha⟩, ?_, ?_⟩
                          · exact ⟨m, f, hm, hf, hps.symm⟩
                          · exact ⟨m, f, hm, hf, hrs.symm⟩
                        refine ⟨hsig, ?_⟩
                        intro t htmem
                        have hwf := checkTys_sound ht t ?_
                        · exact hwf
                        · rw [← hps, ← hrs] at htmem
                          exact htmem
          · simp only [hv] at h; cases h


/-! ## Instruction and run soundness -/

/-- Per-local well-formedness invariant. -/
def LocalsWF (w : Program) (fuel : Nat) (bounds : List Abilities)
    (ls : List (Option MTy)) : Prop :=
  ∀ (i : Nat) (t : MTy), ls[i]? = some (some t) → TyWF w fuel bounds t

/-- Stack well-formedness invariant. -/
def StackWF (w : Program) (fuel : Nat) (bounds : List Abilities) (ts : List MTy) : Prop :=
  ∀ t ∈ ts, TyWF w fuel bounds t

/-- Combined function-state invariant. -/
structure FnInv (w : Program) (fuel : Nat) (bounds : List Abilities) (σ : FnState) : Prop where
  locals : LocalsWF w fuel bounds σ.locals
  stack : StackWF w fuel bounds σ.stack

theorem LocalsWF.set_none {w : Program} {fuel : Nat} {bounds : List Abilities}
    {ls : List (Option MTy)} (h : LocalsWF w fuel bounds ls) (i : Nat) :
    LocalsWF w fuel bounds (ls.set i none) := by
  intro j t hj
  rw [List.getElem?_set] at hj
  by_cases hji : i = j
  · subst j
    simp only [ite_true] at hj
    by_cases hlt : i < ls.length
    · simp only [hlt, ite_true] at hj; cases hj
    · simp only [hlt, ite_false] at hj; cases hj
  · simp only [hji] at hj
    exact h j t hj

theorem LocalsWF.set_some {w : Program} {fuel : Nat} {bounds : List Abilities}
    {ls : List (Option MTy)} (h : LocalsWF w fuel bounds ls) (i : Nat)
    (hi : i < ls.length) {t : MTy} (ht : TyWF w fuel bounds t) :
    LocalsWF w fuel bounds (ls.set i (some t)) := by
  intro j u hj
  rw [List.getElem?_set] at hj
  by_cases hji : i = j
  · subst j
    simp only [ite_true, hi, ite_true] at hj
    simp only [Option.some.injEq] at hj
    cases hj
    exact ht
  · simp only [hji] at hj
    exact h j u hj

/-- Per-instruction legality facts proved by the checker. -/
def InstrLegal (w : Program) (fuel : Nat) (modName : Name) (bounds : List Abilities)
    (ins : Instr) (σ : FnState) : Prop :=
  match ins with
  | .moveLoc i => ∃ t, σ.locals[i]? = some (some t)
  | .copyLoc i =>
      ∃ t ab, σ.locals[i]? = some (some t) ∧ typeAbilitiesWith w fuel bounds t = .ok ab ∧
        hasCopy ab = true
  | .stLoc _ => ∃ t rest, σ.stack = t :: rest
  | .drop =>
      ∃ t rest ab, σ.stack = t :: rest ∧ typeAbilitiesWith w fuel bounds t = .ok ab ∧
        hasDrop ab = true
  | .pack m s targs =>
      ∃ sd, findStructInProgram w m s = some sd ∧
        (∃ ab, typeAbilitiesWith w fuel bounds (.struct m s targs) = .ok ab)
  | .unpack m s targs =>
      ∃ sd t rest ab, findStructInProgram w m s = some sd ∧ σ.stack = t :: rest ∧
        typeAbilitiesWith w fuel bounds (.struct m s targs) = .ok ab
  | .call m f targs =>
      ∃ ps rs, checkCall w fuel bounds (.module modName) m f targs = .ok (ps, rs)

theorem checkInstr_sound {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {ins : Instr} {σ σ' : FnState}
    (hinv : FnInv w fuel bounds σ)
    (h : checkInstr w fuel modName bounds ins σ = .ok σ') :
    FnInv w fuel bounds σ' ∧ InstrLegal w fuel modName bounds ins σ := by
  cases ins with
  | moveLoc i =>
      unfold checkInstr at h
      cases hl : σ.locals[i]? with
      | none => simp only [hl] at h; cases h
      | some slot =>
          cases slot with
          | none => simp only [hl] at h; cases h
          | some t =>
              simp only [hl] at h
              cases ht : typeAbilitiesWith w fuel bounds t with
              | error e => simp only [ht] at h; cases h
              | ok ab =>
                  simp only [ht, Except.ok.injEq] at h
                  subst σ'
                  refine ⟨?_, ?_⟩
                  · refine ⟨LocalsWF.set_none hinv.locals i, ?_⟩
                    intro x hx
                    rw [List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · exact ⟨ab, ht⟩
                    · exact hinv.stack x hx
                  · exact ⟨t, hl⟩
  | copyLoc i =>
      unfold checkInstr at h
      cases hl : σ.locals[i]? with
      | none => simp only [hl] at h; cases h
      | some slot =>
          cases slot with
          | none => simp only [hl] at h; cases h
          | some t =>
              simp only [hl] at h
              cases ht : typeAbilitiesWith w fuel bounds t with
              | error e => simp only [ht] at h; cases h
              | ok ab =>
                  simp only [ht] at h
                  by_cases hc : hasCopy ab = true
                  · simp only [hc, ite_true, Except.ok.injEq] at h
                    subst σ'
                    refine ⟨?_, ⟨t, ab, hl, ht, hc⟩⟩
                    refine ⟨hinv.locals, ?_⟩
                    intro x hx
                    rw [List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · exact ⟨ab, ht⟩
                    · exact hinv.stack x hx
                  · simp only [hc] at h; cases h
  | stLoc i =>
      unfold checkInstr at h
      cases hst : σ.stack with
      | nil => simp only [hst] at h; cases h
      | cons t rest =>
          simp only [hst] at h
          cases hl : σ.locals[i]? with
          | none => simp only [hl] at h; cases h
          | some slot =>
              cases slot with
              | some old => simp only [hl] at h; cases h
              | none =>
                  simp only [hl] at h
                  cases ht : typeAbilitiesWith w fuel bounds t with
                  | error e => simp only [ht] at h; cases h
                  | ok ab =>
                      simp only [ht, Except.ok.injEq] at h
                      subst σ'
                      have hlt : i < σ.locals.length := (List.getElem?_eq_some_iff.mp hl).1
                      refine ⟨?_, ?_⟩
                      · refine ⟨LocalsWF.set_some hinv.locals i hlt ⟨ab, ht⟩, ?_⟩
                        intro x hx
                        exact hinv.stack x (by rw [hst, List.mem_cons]; exact Or.inr hx)
                      · exact ⟨t, rest, hst⟩
  | drop =>
      unfold checkInstr at h
      cases hst : σ.stack with
      | nil => simp only [hst] at h; cases h
      | cons t rest =>
          simp only [hst] at h
          cases ht : typeAbilitiesWith w fuel bounds t with
          | error e => simp only [ht] at h; cases h
          | ok ab =>
              simp only [ht] at h
              by_cases hd : hasDrop ab = true
              · simp only [hd, ite_true, Except.ok.injEq] at h
                subst σ'
                refine ⟨?_, ⟨t, rest, ab, hst, ht, hd⟩⟩
                refine ⟨hinv.locals, ?_⟩
                intro x hx
                exact hinv.stack x (by rw [hst, List.mem_cons]; exact Or.inr hx)
              · simp only [hd] at h; cases h
  | pack m s targs =>
      unfold checkInstr at h
      cases hs : findStructInProgram w m s with
      | none => simp only [hs] at h; cases h
      | some sd =>
          simp only [hs] at h
          cases ht : typeAbilitiesWith w fuel bounds (MTy.struct m s targs) with
          | error e => simp only [ht] at h; cases h
          | ok ab =>
              simp only [ht] at h
              cases hp : popTypes (sd.fields.map (fun f => f.ty.subst targs)) σ.stack with
              | none => simp only [hp] at h; cases h
              | some rest =>
                  simp only [hp, Except.ok.injEq] at h
                  subst σ'
                  refine ⟨?_, ⟨sd, hs, ab, ht⟩⟩
                  refine ⟨hinv.locals, ?_⟩
                  intro x hx
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact ⟨ab, ht⟩
                  · exact hinv.stack x (popTypes_mem hp x hx)
  | unpack m s targs =>
      unfold checkInstr at h
      cases hs : findStructInProgram w m s with
      | none => simp only [hs] at h; cases h
      | some sd =>
          simp only [hs] at h
          cases hst : σ.stack with
          | nil => simp only [hst] at h; cases h
          | cons t rest =>
              simp only [hst] at h
              by_cases hbeq : MTy.beq t (MTy.struct m s targs) = true
              · simp only [hbeq, ite_true] at h
                cases ht : typeAbilitiesWith w fuel bounds (MTy.struct m s targs) with
                | error e => simp only [ht] at h; cases h
                | ok ab =>
                    simp only [ht] at h
                    cases hct : checkTys w fuel bounds
                        (sd.fields.map (fun f => f.ty.subst targs)) with
                    | error e => simp only [hct] at h; cases h
                    | ok u =>
                        simp only [hct, Except.ok.injEq] at h
                        subst σ'
                        refine ⟨?_, ⟨sd, t, rest, ab, hs, hst, ht⟩⟩
                        refine ⟨hinv.locals, ?_⟩
                        intro x hx
                        rw [List.mem_append] at hx
                        rcases hx with hx | hx
                        · exact checkTys_sound hct x hx
                        · exact hinv.stack x (by rw [hst, List.mem_cons]; exact Or.inr hx)
              · simp only [hbeq] at h; cases h
  | call m f targs =>
      unfold checkInstr at h
      cases hc : checkCall w fuel bounds (.module modName) m f targs with
      | error e => simp only [hc] at h; cases h
      | ok resp =>
          obtain ⟨ps, rs⟩ := resp
          simp only [hc] at h
          cases hp : popTypes ps σ.stack with
          | none => simp only [hp] at h; cases h
          | some rest =>
              simp only [hp, Except.ok.injEq] at h
              subst σ'
              obtain ⟨_, hsigwf⟩ := checkCall_sound hc
              refine ⟨?_, ⟨ps, rs, hc⟩⟩
              refine ⟨hinv.locals, ?_⟩
              intro x hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · exact hsigwf x (by rw [List.mem_append]; exact Or.inr hx)
              · exact hinv.stack x (popTypes_mem hp x hx)

/-! ## Whole-run soundness -/

/-- Trace relation: every step was accepted by `checkInstr`. -/
inductive RunLegal (w : Program) (fuel : Nat) (modName : Name) (bounds : List Abilities) :
    List Instr → FnState → FnState → Prop
  | nil (σ) : RunLegal w fuel modName bounds [] σ σ
  | cons (ins : Instr) (rest : List Instr) (σ σ' σ'' : FnState) :
      checkInstr w fuel modName bounds ins σ = .ok σ' →
      RunLegal w fuel modName bounds rest σ' σ'' →
      RunLegal w fuel modName bounds (ins :: rest) σ σ''

theorem runInstrs_runs {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {prog : List Instr} {σ σ' : FnState}
    (h : runInstrs w fuel modName bounds prog σ = .ok σ') :
    RunLegal w fuel modName bounds prog σ σ' := by
  induction prog generalizing σ with
  | nil =>
      simp only [runInstrs, Except.ok.injEq] at h
      subst σ'
      exact RunLegal.nil σ
  | cons ins rest ih =>
      simp only [runInstrs] at h
      cases hc : checkInstr w fuel modName bounds ins σ with
      | error e => simp only [hc] at h; cases h
      | ok σ1 =>
          simp only [hc] at h
          exact RunLegal.cons ins rest σ σ1 σ' hc (ih h)

theorem RunLegal_preserves_inv {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {prog : List Instr} {σ σ' : FnState}
    (hr : RunLegal w fuel modName bounds prog σ σ')
    (hinv : FnInv w fuel bounds σ) : FnInv w fuel bounds σ' := by
  induction hr with
  | nil => exact hinv
  | cons ins rest σ σ1 σ' hstep hrest ih =>
      exact ih (checkInstr_sound hinv hstep).1

/-- Soundness of the instruction runner: accepted runs preserve the
well-formedness invariant on every local and stack type. -/
theorem runInstrs_sound {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {prog : List Instr} {σ σ' : FnState}
    (h : runInstrs w fuel modName bounds prog σ = .ok σ')
    (hinv : FnInv w fuel bounds σ) : FnInv w fuel bounds σ' :=
  RunLegal_preserves_inv (runInstrs_runs h) hinv

/-- Every step of an accepted run has a legal-use witness (copy/drop
abilities, pack/call checks). -/
theorem RunLegal_legal_steps {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {prog : List Instr} {σ σ' : FnState}
    (hr : RunLegal w fuel modName bounds prog σ σ')
    (hinv : FnInv w fuel bounds σ) :
    ∀ ins ∈ prog, ∃ (σ1 σ2 : FnState),
      checkInstr w fuel modName bounds ins σ1 = .ok σ2 ∧
      InstrLegal w fuel modName bounds ins σ1 := by
  induction hr with
  | nil => intro ins hmem; cases hmem
  | cons ins rest σ σ1 σ' hstep hrest ih =>
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · obtain ⟨_, hleg⟩ := checkInstr_sound hinv hstep
        exact ⟨σ, σ1, hstep, hleg⟩
      · exact ih (checkInstr_sound hinv hstep).1 x hx

/-- Dedicated copy-locality theorem: accepted `copyLoc` sees `copy`. -/
theorem checkInstr_copy_legal {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {i : Nat} {σ σ' : FnState}
    (hinv : FnInv w fuel bounds σ)
    (h : checkInstr w fuel modName bounds (.copyLoc i) σ = .ok σ') :
    ∃ t ab, σ.locals[i]? = some (some t) ∧ typeAbilitiesWith w fuel bounds t = .ok ab ∧
      hasCopy ab = true := by
  obtain ⟨_, hleg⟩ := checkInstr_sound hinv h
  exact hleg

/-- Dedicated drop theorem: accepted `drop` sees `drop`. -/
theorem checkInstr_drop_legal {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {σ σ' : FnState}
    (hinv : FnInv w fuel bounds σ)
    (h : checkInstr w fuel modName bounds .drop σ = .ok σ') :
    ∃ t rest ab, σ.stack = t :: rest ∧ typeAbilitiesWith w fuel bounds t = .ok ab ∧
      hasDrop ab = true := by
  obtain ⟨_, hleg⟩ := checkInstr_sound hinv h
  exact hleg

/-- Dedicated pack theorem: accepted `pack` identifies the struct and its type
arguments satisfy the generic constraints. -/
theorem checkInstr_pack_legal {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {m s : Name} {targs : List MTy} {σ σ' : FnState}
    (hinv : FnInv w fuel bounds σ)
    (h : checkInstr w fuel modName bounds (.pack m s targs) σ = .ok σ') :
    ∃ sd, findStructInProgram w m s = some sd ∧
      sd.params.length = targs.length ∧
      ∀ (i : Nat) (p : GenericParam) (a : MTy), sd.params[i]? = some p → targs[i]? = some a →
        ∃ g ab, g ≤ fuel ∧ typeAbilitiesWith w g bounds a = .ok ab ∧
          p.constraints.contains ab = true := by
  obtain ⟨_, hleg⟩ := checkInstr_sound hinv h
  obtain ⟨sd, hs, ab, ht⟩ := hleg
  obtain ⟨sd', hs', hlen, hprop⟩ := typeAbilitiesWith_struct_constraints ht
  rw [hs] at hs'
  injection hs' with hsd
  subst hsd
  exact ⟨sd, hs, hlen, hprop⟩

/-- Dedicated call theorem: accepted call has a legal `checkCall` signature. -/
theorem checkInstr_call_legal {w : Program} {fuel : Nat} {modName : Name}
    {bounds : List Abilities} {m f : Name} {targs : List MTy} {σ σ' : FnState}
    (hinv : FnInv w fuel bounds σ)
    (h : checkInstr w fuel modName bounds (.call m f targs) σ = .ok σ') :
    ∃ ps rs, checkCall w fuel bounds (.module modName) m f targs = .ok (ps, rs) ∧
      CallSig w fuel bounds (.module modName) m f targs ps rs := by
  obtain ⟨_, hleg⟩ := checkInstr_sound hinv h
  obtain ⟨ps, rs, hc⟩ := hleg
  exact ⟨ps, rs, hc, (checkCall_sound hc).1⟩

/-! ## Module and program checks -/

/-- Check all functions of a module with the fixed fuel parameter. -/
def checkFunctions (w : Program) (fuel : Nat) (modName : Name) :
    List FunctionDef → Except VErr Unit
  | [] => .ok ()
  | f :: rest =>
      match checkFunction w fuel modName f with
      | .error e => .error e
      | .ok () => checkFunctions w fuel modName rest

def checkModule (w : Program) (fuel : Nat) (m : Module) : Except VErr Unit :=
  match checkStructs w fuel m.name [] m.structs with
  | .error e => .error e
  | .ok () => checkFunctions w fuel m.name m.functions

def checkModules (w : Program) (fuel : Nat) : List Module → Except VErr Unit
  | [] => .ok ()
  | m :: ms =>
      match checkModule w fuel m with
      | .error e => .error e
      | .ok () => checkModules w fuel ms

def checkProgram (w : Program) (fuel : Nat) : Except VErr Unit :=
  checkModules w fuel w.modules

def FunctionsOK (w : Program) (fuel : Nat) (modName : Name) :
    List FunctionDef → Prop
  | [] => True
  | f :: rest => FunctionOK w fuel modName f ∧ FunctionsOK w fuel modName rest

def ModuleOK (w : Program) (fuel : Nat) (m : Module) : Prop :=
  StructsOK w fuel m.name [] m.structs ∧ FunctionsOK w fuel m.name m.functions

def ModulesOK (w : Program) (fuel : Nat) : List Module → Prop
  | [] => True
  | m :: ms => ModuleOK w fuel m ∧ ModulesOK w fuel ms

theorem checkFunctions_sound {w : Program} {fuel : Nat} {modName : Name} :
    ∀ (list : List FunctionDef),
      checkFunctions w fuel modName list = .ok () →
      FunctionsOK w fuel modName list
  | [], _ => trivial
  | f :: rest, h => by
      simp only [checkFunctions] at h
      cases hc : checkFunction w fuel modName f with
      | error e => simp only [hc] at h; cases h
      | ok u =>
          simp only [hc] at h
          exact ⟨checkFunction_sound hc, checkFunctions_sound rest h⟩

theorem checkModule_sound {w : Program} {fuel : Nat} {m : Module}
    (h : checkModule w fuel m = .ok ()) : ModuleOK w fuel m := by
  unfold checkModule at h
  cases hc : checkStructs w fuel m.name [] m.structs with
  | error e => simp only [hc] at h; cases h
  | ok u =>
      simp only [hc] at h
      exact ⟨checkStructs_sound [] m.structs hc, checkFunctions_sound m.functions h⟩

theorem checkModules_sound {w : Program} {fuel : Nat} :
    ∀ (list : List Module), checkModules w fuel list = .ok () →
      ModulesOK w fuel list
  | [], _ => trivial
  | m :: ms, h => by
      simp only [checkModules] at h
      cases hc : checkModule w fuel m with
      | error e => simp only [hc] at h; cases h
      | ok u =>
          simp only [hc] at h
          exact ⟨checkModule_sound hc, checkModules_sound ms h⟩

/-- Soundness of the whole-program checker: every module passes struct checks
(key/UID, field ability requirements, phantom/acyclicity fragment) and every
function passes entry-signature, signature-typing, body-run invariant and
return-linearity checks. -/
theorem checkProgram_sound {w : Program} {fuel : Nat}
    (h : checkProgram w fuel = .ok ()) : ModulesOK w fuel w.modules := by
  unfold checkProgram at h
  exact checkModules_sound w.modules h

/-! ## PTB object/resource model -/

inductive POwner where
  | address (a : Nat)
  | shared (initialVersion : Nat)
  | immutable
  deriving Repr, DecidableEq

structure PObject where
  id : Nat
  version : Nat
  owner : POwner
  mutable : Bool
  ty : MTy
  balance : Nat
  deriving Repr

structure PState where
  objects : List PObject
  sender : Nat
  inflight : Nat
  deriving Repr

def idsOf (objs : List PObject) : List Nat := objs.map (fun o => o.id)

def sumBalances (objs : List PObject) : Nat := (objs.map (fun o => o.balance)).sum

def PState.totalValue (s : PState) : Nat := sumBalances s.objects + s.inflight

def PState.objIdsNodup (s : PState) : Prop := (idsOf s.objects).Nodup

def findObj : List PObject → Nat → Option PObject
  | [], _ => none
  | o :: os, id => if o.id = id then some o else findObj os id

def eraseObj (id : Nat) : List PObject → List PObject
  | [] => []
  | o :: os => if o.id = id then os else o :: eraseObj id os

def updateObj (id : Nat) (f : PObject → PObject) : List PObject → List PObject
  | [] => []
  | o :: os => if o.id = id then f o :: os else o :: updateObj id f os

def isCoinTy : MTy → Bool
  | .struct _ n args => n == `Coin && args.length == 1
  | _ => false

inductive PTBArg where
  | byValue (id : Nat) (version : Nat)
  | imm (id : Nat) (version : Nat)
  | mutRef (id : Nat) (version : Nat)
  deriving Repr, DecidableEq

def PTBArg.id : PTBArg → Nat
  | .byValue id _ => id
  | .imm id _ => id
  | .mutRef id _ => id

def PTBArg.version : PTBArg → Nat
  | .byValue _ v => v
  | .imm _ v => v
  | .mutRef _ v => v

def argIds (args : List PTBArg) : List Nat := args.map PTBArg.id

def nodupNats (l : List Nat) : Bool := decide l.Nodup

theorem nodupNats_sound {l : List Nat} (h : nodupNats l = true) : l.Nodup :=
  of_decide_eq_true h

inductive PTBCommand where
  | splitCoin (target : Nat) (version : Nat) (amount : Nat) (outId : Nat)
  | mergeCoins (target : Nat) (tversion : Nat) (source : Nat) (sversion : Nat)
  | transferObject (obj : Nat) (version : Nat) (recipient : Nat)
  | shareObject (obj : Nat) (version : Nat)
  | freezeObject (obj : Nat) (version : Nat)
  | moveCall (calleeMod : Name) (callee : Name) (typeArgs : List MTy)
      (args : List PTBArg)
  deriving Repr

def ownerOwnedBySender (s : PState) (o : PObject) : Bool :=
  match o.owner with
  | .address a => a == s.sender
  | _ => false

def ownerAllowsMut (s : PState) (o : PObject) : Bool :=
  match o.owner with
  | .address a => a == s.sender
  | .shared _ => true
  | .immutable => false

def ownerAllowsImm (s : PState) (o : PObject) : Bool :=
  match o.owner with
  | .address a => a == s.sender
  | .shared _ => true
  | .immutable => true

/-- Validate one PTB argument against a call parameter and, for by-value
arguments, consume the object into `inflight`. -/
def checkArg (s : PState) (param : MTy) (arg : PTBArg) : Except VErr PState :=
  match findObj s.objects arg.id with
  | none => .error .objectNotFound
  | some o =>
      if o.version != arg.version then .error .versionMismatch
      else
        match param, arg with
        | .ref true inner, .mutRef _ _ =>
            if !MTy.beq o.ty inner then .error .moveCallArgType
            else if !o.mutable then .error .immutableObject
            else if !ownerAllowsMut s o then .error .ownerMismatch
            else .ok s
        | .ref false inner, .imm _ _ =>
            if !MTy.beq o.ty inner then .error .moveCallArgType
            else if !ownerAllowsImm s o then .error .ownerMismatch
            else .ok s
        | p, .byValue _ _ =>
            match p with
            | .ref _ _ => .error .moveCallArgType
            | _ =>
                if !MTy.beq o.ty p then .error .moveCallArgType
                else if !o.mutable then .error .immutableObject
                else if !ownerOwnedBySender s o then .error .ownerMismatch
                else
                  .ok { s with
                    objects := eraseObj o.id s.objects,
                    inflight := s.inflight + o.balance }
        | _, _ => .error .moveCallArgType

def checkArgsApply (s : PState) : List MTy → List PTBArg → Except VErr PState
  | [], [] => .ok s
  | p :: ps, a :: args =>
      match checkArg s p a with
      | .error e => .error e
      | .ok s' => checkArgsApply s' ps args
  | _, _ => .error .arityMismatch

def ptbSplit (s : PState) (target : Nat) (ver : Nat) (amount : Nat)
    (outId : Nat) : Except VErr PState :=
  match findObj s.objects target with
  | none => .error .objectNotFound
  | some o =>
      if o.version != ver then .error .versionMismatch
      else if !isCoinTy o.ty then .error .notACoin
      else if !o.mutable then .error .immutableObject
      else if !ownerOwnedBySender s o then .error .ownerMismatch
      else if s.objects.any (fun x => x.id == outId) then .error .duplicateObject
      else if o.balance < amount then .error .insufficientBalance
      else
        let fresh : PObject :=
          { id := outId, version := o.version, owner := .address s.sender,
            mutable := true, ty := o.ty, balance := amount }
        .ok { s with objects := fresh :: updateObj target (fun x => { x with balance := x.balance - amount }) s.objects }

def ptbMerge (s : PState) (target : Nat) (tver : Nat) (source : Nat)
    (sver : Nat) : Except VErr PState :=
  match findObj s.objects target with
  | none => .error .objectNotFound
  | some t =>
      match findObj s.objects source with
      | none => .error .objectNotFound
      | some src =>
          if t.version != tver then .error .versionMismatch
          else if src.version != sver then .error .versionMismatch
          else if source == target then .error .duplicateObject
          else if !isCoinTy t.ty then .error .notACoin
          else if !isCoinTy src.ty then .error .notACoin
          else if !MTy.beq t.ty src.ty then .error .coinTypeMismatch
          else if !t.mutable then .error .immutableObject
          else if !src.mutable then .error .immutableObject
          else if !ownerOwnedBySender s t then .error .ownerMismatch
          else if !ownerOwnedBySender s src then .error .ownerMismatch
          else .ok { s with objects := eraseObj source (updateObj target (fun x => { x with balance := x.balance + src.balance }) s.objects) }

def ptbTransfer (s : PState) (obj : Nat) (ver : Nat) (recipient : Nat) :
    Except VErr PState :=
  match findObj s.objects obj with
  | none => .error .objectNotFound
  | some o =>
      if o.version != ver then .error .versionMismatch
      else if !o.mutable then .error .immutableObject
      else if !ownerOwnedBySender s o then .error .ownerMismatch
      else .ok { s with objects := updateObj obj (fun x => { x with owner := .address recipient, mutable := false }) s.objects }

def ptbShare (s : PState) (obj : Nat) (ver : Nat) : Except VErr PState :=
  match findObj s.objects obj with
  | none => .error .objectNotFound
  | some o =>
      if o.version != ver then .error .versionMismatch
      else if !o.mutable then .error .immutableObject
      else if !ownerOwnedBySender s o then .error .ownerMismatch
      else .ok { s with objects := updateObj obj (fun x => { x with owner := .shared o.version, mutable := true }) s.objects }

def ptbFreeze (s : PState) (obj : Nat) (ver : Nat) : Except VErr PState :=
  match findObj s.objects obj with
  | none => .error .objectNotFound
  | some o =>
      if o.version != ver then .error .versionMismatch
      else if !ownerOwnedBySender s o then .error .ownerMismatch
      else .ok { s with objects := updateObj obj (fun x => { x with owner := .immutable, mutable := false }) s.objects }

def ptbMoveCall (w : Program) (fuel : Nat) (s : PState) (calleeMod callee : Name)
    (typeArgs : List MTy) (args : List PTBArg) : Except VErr PState :=
  match checkCall w fuel [] .ptb calleeMod callee typeArgs with
  | .error e => .error e
  | .ok (params, _results) =>
      if !nodupNats (argIds args) then .error .doubleUse
      else checkArgsApply s params args

def ptbStep (w : Program) (fuel : Nat) (s : PState) (cmd : PTBCommand) :
    Except VErr PState :=
  match cmd with
  | .splitCoin target ver amount outId => ptbSplit s target ver amount outId
  | .mergeCoins target tver source sver => ptbMerge s target tver source sver
  | .transferObject obj ver recipient => ptbTransfer s obj ver recipient
  | .shareObject obj ver => ptbShare s obj ver
  | .freezeObject obj ver => ptbFreeze s obj ver
  | .moveCall m f targs args => ptbMoveCall w fuel s m f targs args

def ptbRun (w : Program) (fuel : Nat) : List PTBCommand → PState → Except VErr PState
  | [], s => .ok s
  | cmd :: rest, s =>
      match ptbStep w fuel s cmd with
      | .error e => .error e
      | .ok s' => ptbRun w fuel rest s'

/-! ## PTB helper lemmas -/

theorem findObj_mem {l : List PObject} {id : Nat} {o : PObject}
    (h : findObj l id = some o) : o ∈ l := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      by_cases hx : x.id = id
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [hx, ite_false] at h
        exact List.mem_cons_of_mem x (ih h)

theorem findObj_id {l : List PObject} {id : Nat} {o : PObject}
    (h : findObj l id = some o) : o.id = id := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      by_cases hx : x.id = id
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        exact hx
      · simp only [hx, ite_false] at h
        exact ih h

theorem findObj_erase_ne {l : List PObject} {id1 id2 : Nat} {o : PObject}
    (hne : id2 ≠ id1) (h : findObj l id2 = some o) :
    findObj (eraseObj id1 l) id2 = some o := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      simp only [eraseObj]
      by_cases hx1 : x.id = id1
      · simp only [hx1, ite_true]
        by_cases hx2 : x.id = id2
        · exact absurd (hx2.symm.trans hx1) hne
        · simp only [hx2, ite_false] at h
          exact h
      · simp only [hx1, ite_false]
        by_cases hx2 : x.id = id2
        · simp only [hx2, ite_true] at h
          simp only [findObj, hx2, ite_true]
          exact h
        · simp only [hx2, ite_false] at h
          simp only [findObj, hx2, ite_false]
          exact ih h

theorem findObj_update_ne {l : List PObject} {id1 id2 : Nat} {f : PObject → PObject}
    {o : PObject} (hfix : ∀ o, (f o).id = o.id)
    (hne : id2 ≠ id1) (h : findObj l id2 = some o) :
    findObj (updateObj id1 f l) id2 = some o := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      simp only [updateObj]
      by_cases hx1 : x.id = id1
      · simp only [hx1, ite_true]
        by_cases hx2 : x.id = id2
        · exact absurd (hx2.symm.trans hx1) hne
        · simp only [hx2, ite_false] at h
          have hfx2 : (f x).id ≠ id2 := by rw [hfix x]; exact hx2
          simp only [findObj, hfx2, ite_false]
          exact h
      · simp only [hx1, ite_false]
        by_cases hx2 : x.id = id2
        · simp only [hx2, ite_true] at h
          simp only [findObj, hx2, ite_true]
          exact h
        · simp only [hx2, ite_false] at h
          simp only [findObj, hx2, ite_false]
          exact ih h

theorem sumBalances_erase {l : List PObject} {id : Nat} {o : PObject}
    (h : findObj l id = some o) :
    sumBalances (eraseObj id l) + o.balance = sumBalances l := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      by_cases hx : x.id = id
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        simp only [eraseObj, hx, ite_true, sumBalances, List.map_cons, List.sum_cons]
        omega
      · simp only [hx, ite_false] at h
        simp only [eraseObj, hx, ite_false, sumBalances, List.map_cons, List.sum_cons]
        have hrec := ih h
        simp only [sumBalances] at hrec
        omega

theorem sumBalances_update {l : List PObject} {id : Nat} {f : PObject → PObject}
    {o : PObject} (h : findObj l id = some o) :
    sumBalances (updateObj id f l) + o.balance = sumBalances l + (f o).balance := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      by_cases hx : x.id = id
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        simp only [updateObj, hx, ite_true, sumBalances, List.map_cons, List.sum_cons]
        omega
      · simp only [hx, ite_false] at h
        simp only [updateObj, hx, ite_false, sumBalances, List.map_cons, List.sum_cons]
        have hrec := ih h
        simp only [sumBalances] at hrec
        omega

theorem eraseObj_mem {l : List PObject} {id : Nat} {o : PObject}
    (h : o ∈ eraseObj id l) : o ∈ l := by
  induction l with
  | nil => simp only [eraseObj] at h; cases h
  | cons x xs ih =>
      simp only [eraseObj] at h
      by_cases hx : x.id = id
      · simp only [hx, ite_true] at h
        exact List.mem_cons_of_mem x h
      · simp only [hx, ite_false] at h
        rw [List.mem_cons] at h ⊢
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (ih h)

theorem eraseObj_nodup {l : List PObject} {id : Nat}
    (h : (idsOf l).Nodup) : (idsOf (eraseObj id l)).Nodup := by
  induction l with
  | nil => simp only [eraseObj, idsOf]; exact List.nodup_nil
  | cons x xs ih =>
      simp only [idsOf, List.map_cons] at h
      rw [List.nodup_cons] at h
      obtain ⟨hnot, htail⟩ := h
      have htail' : (idsOf xs).Nodup := htail
      by_cases hx : x.id = id
      · simp only [eraseObj, hx, ite_true]
        exact htail'
      · simp only [eraseObj, hx, ite_false]
        rw [idsOf, List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨o, ho, hoid⟩ := hmem
          have ho' : o ∈ xs := eraseObj_mem ho
          apply hnot
          rw [List.mem_map]
          exact ⟨o, ho', hoid⟩
        · have := ih htail'
          exact this

theorem updateObj_ids (l : List PObject) (id : Nat) (f : PObject → PObject)
    (hfix : ∀ o, (f o).id = o.id) :
    idsOf (updateObj id f l) = idsOf l := by
  induction l with
  | nil => simp only [updateObj, idsOf]
  | cons x xs ih =>
      simp only [updateObj]
      by_cases hx : x.id = id
      · simp only [hx, ite_true]
        calc idsOf (f x :: xs) = (f x).id :: idsOf xs := rfl
          _ = x.id :: idsOf xs := by rw [hfix x]
          _ = id :: idsOf xs := by rw [hx]
          _ = idsOf (x :: xs) := by
              change id :: idsOf xs = x.id :: idsOf xs
              rw [hx]
      · simp only [hx, ite_false]
        calc idsOf (x :: updateObj id f xs) = x.id :: idsOf (updateObj id f xs) := rfl
          _ = x.id :: idsOf xs := by rw [ih]
          _ = idsOf (x :: xs) := rfl

theorem updateObj_nodup (l : List PObject) (id : Nat) (f : PObject → PObject)
    (hfix : ∀ o, (f o).id = o.id) (h : (idsOf l).Nodup) :
    (idsOf (updateObj id f l)).Nodup := by
  rw [updateObj_ids l id f hfix]
  exact h

theorem bool_true_of_not_bang {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b with
  | false => simp at h
  | true => rfl

theorem bool_false_of_not_true {b : Bool} (h : ¬(b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem nat_eq_of_bne_false {a b : Nat} (h : (a != b) = false) : a = b := by
  by_cases heq : a = b
  · exact heq
  · have hne : (a != b) = true := by simp [heq]
    rw [hne] at h
    cases h

theorem not_mem_ids_of_any_false {l : List PObject} {id : Nat}
    (h : l.any (fun x => x.id == id) = false) : id ∉ idsOf l := by
  intro hmem
  rw [idsOf, List.mem_map] at hmem
  obtain ⟨o, ho, hoid⟩ := hmem
  have htrue : l.any (fun x => x.id == id) = true := by
    rw [List.any_eq_true]
    refine ⟨o, ho, ?_⟩
    rw [hoid]
    exact beq_iff_eq.mpr rfl
  rw [h] at htrue
  cases htrue

theorem anything_eq_true_of_mem {l : List PObject} {id : Nat} {o : PObject}
    (ho : o ∈ l) (hoid : o.id = id) : l.any (fun x => x.id == id) = true := by
  rw [List.any_eq_true]
  refine ⟨o, ho, ?_⟩
  rw [hoid]
  exact beq_iff_eq.mpr rfl

/-- Legal-argument predicate extracted from `checkArg` (object rules). -/
def ArgLegal (s : PState) (p : MTy) (a : PTBArg) (s' : PState) : Prop :=
  match p, a with
  | .ref true inner, .mutRef id ver =>
      ∃ o, findObj s.objects id = some o ∧ o.version = ver ∧ MTy.beq o.ty inner = true ∧
        o.mutable = true ∧ ownerAllowsMut s o = true ∧ s' = s
  | .ref false inner, .imm id ver =>
      ∃ o, findObj s.objects id = some o ∧ o.version = ver ∧ MTy.beq o.ty inner = true ∧
        ownerAllowsImm s o = true ∧ s' = s
  | .ref _ _, .byValue _ _ => False
  | p, .byValue id ver =>
      ∃ o, findObj s.objects id = some o ∧ o.version = ver ∧ MTy.beq o.ty p = true ∧
        o.mutable = true ∧ ownerOwnedBySender s o = true ∧
        s' = { s with objects := eraseObj o.id s.objects, inflight := s.inflight + o.balance }
  | _, _ => False

theorem checkArg_legal {s : PState} {p : MTy} {a : PTBArg} {s' : PState}
    (h : checkArg s p a = .ok s') : ArgLegal s p a s' := by
  unfold checkArg at h
  cases ho : findObj s.objects a.id with
  | none => simp only [ho] at h; cases h
  | some o =>
      simp only [ho] at h
      by_cases hv : (o.version != a.version) = true
      · simp only [hv, ite_true] at h; cases h
      · simp only [hv] at h
        have hver : o.version = a.version := nat_eq_of_bne_false (bool_false_of_not_true hv)
        cases p with
        | ref isMut inner =>
            cases isMut with
            | true =>
                cases a with
                | byValue id ver => cases h
                | imm id ver => cases h
                | mutRef id ver =>
                    simp only [ArgLegal]
                    by_cases hty : (!MTy.beq o.ty inner) = true
                    · simp only [hty, ite_true] at h; cases h
                    · simp only [hty] at h
                      have htyT : MTy.beq o.ty inner = true := bool_true_of_not_bang hty
                      by_cases hmut : (!o.mutable) = true
                      · simp only [hmut, ite_true] at h; cases h
                      · simp only [hmut] at h
                        have hmutT : o.mutable = true := bool_true_of_not_bang hmut
                        by_cases hown : (!ownerAllowsMut s o) = true
                        · simp only [hown, ite_true] at h; cases h
                        · simp only [hown, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                          have hownT : ownerAllowsMut s o = true := bool_true_of_not_bang hown
                          subst s'
                          exact ⟨o, by simpa only [PTBArg.id, PTBArg.version] using ho, by simpa only [PTBArg.version] using hver, htyT, hmutT, hownT, rfl⟩
            | false =>
                cases a with
                | byValue id ver => cases h
                | mutRef id ver => cases h
                | imm id ver =>
                    simp only [ArgLegal]
                    by_cases hty : (!MTy.beq o.ty inner) = true
                    · simp only [hty, ite_true] at h; cases h
                    · simp only [hty] at h
                      have htyT : MTy.beq o.ty inner = true := bool_true_of_not_bang hty
                      by_cases hown : (!ownerAllowsImm s o) = true
                      · simp only [hown, ite_true] at h; cases h
                      · simp only [hown, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                        have hownT : ownerAllowsImm s o = true := bool_true_of_not_bang hown
                        subst s'
                        exact ⟨o, by simpa only [PTBArg.id, PTBArg.version] using ho, by simpa only [PTBArg.version] using hver, htyT, hownT, rfl⟩
        | base n =>
            cases a with
            | imm id ver => cases h
            | mutRef id ver => cases h
            | byValue id ver =>
                simp only [ArgLegal]
                by_cases hty : (!MTy.beq o.ty (.base n)) = true
                · simp only [hty, ite_true] at h; cases h
                · simp only [hty] at h
                  have htyT : MTy.beq o.ty (.base n) = true := bool_true_of_not_bang hty
                  by_cases hmut : (!o.mutable) = true
                  · simp only [hmut, ite_true] at h; cases h
                  · simp only [hmut] at h
                    have hmutT : o.mutable = true := bool_true_of_not_bang hmut
                    by_cases hown : (!ownerOwnedBySender s o) = true
                    · simp only [hown, ite_true] at h; cases h
                    · simp only [hown, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                      have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
                      subst s'
                      exact ⟨o, by simpa only [PTBArg.id, PTBArg.version] using ho, by simpa only [PTBArg.version] using hver, htyT, hmutT, hownT, rfl⟩
        | param i =>
            cases a with
            | imm id ver => cases h
            | mutRef id ver => cases h
            | byValue id ver =>
                simp only [ArgLegal]
                by_cases hty : (!MTy.beq o.ty (.param i)) = true
                · simp only [hty, ite_true] at h; cases h
                · simp only [hty] at h
                  have htyT : MTy.beq o.ty (.param i) = true := bool_true_of_not_bang hty
                  by_cases hmut : (!o.mutable) = true
                  · simp only [hmut, ite_true] at h; cases h
                  · simp only [hmut] at h
                    have hmutT : o.mutable = true := bool_true_of_not_bang hmut
                    by_cases hown : (!ownerOwnedBySender s o) = true
                    · simp only [hown, ite_true] at h; cases h
                    · simp only [hown, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                      have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
                      subst s'
                      exact ⟨o, by simpa only [PTBArg.id, PTBArg.version] using ho, by simpa only [PTBArg.version] using hver, htyT, hmutT, hownT, rfl⟩
        | struct m n args =>
            cases a with
            | imm id ver => cases h
            | mutRef id ver => cases h
            | byValue id ver =>
                simp only [ArgLegal]
                by_cases hty : (!MTy.beq o.ty (.struct m n args)) = true
                · simp only [hty, ite_true] at h; cases h
                · simp only [hty] at h
                  have htyT : MTy.beq o.ty (.struct m n args) = true := bool_true_of_not_bang hty
                  by_cases hmut : (!o.mutable) = true
                  · simp only [hmut, ite_true] at h; cases h
                  · simp only [hmut] at h
                    have hmutT : o.mutable = true := bool_true_of_not_bang hmut
                    by_cases hown : (!ownerOwnedBySender s o) = true
                    · simp only [hown, ite_true] at h; cases h
                    · simp only [hown, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                      have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
                      subst s'
                      exact ⟨o, by simpa only [PTBArg.id, PTBArg.version] using ho, by simpa only [PTBArg.version] using hver, htyT, hmutT, hownT, rfl⟩

theorem ArgLegal_semantics {s : PState} {p : MTy} {a : PTBArg} {s' : PState}
    (hl : ArgLegal s p a s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      s'.sender = s.sender ∧ ∀ o ∈ s'.objects, o ∈ s.objects := by
  cases p with
  | ref isMut inner =>
      cases isMut with
      | true =>
          cases a with
          | byValue id ver => simp only [ArgLegal] at hl
          | imm id ver => simp only [ArgLegal] at hl
          | mutRef id ver =>
              simp only [ArgLegal] at hl
              obtain ⟨o, hfind, hver, hty, hmut, hown, hs⟩ := hl
              subst s'
              exact ⟨rfl, fun h => h, rfl, fun x hx => hx⟩
      | false =>
          cases a with
          | byValue id ver => simp only [ArgLegal] at hl
          | mutRef id ver => simp only [ArgLegal] at hl
          | imm id ver =>
              simp only [ArgLegal] at hl
              obtain ⟨o, hfind, hver, hty, hown, hs⟩ := hl
              subst s'
              exact ⟨rfl, fun h => h, rfl, fun x hx => hx⟩
  | base n =>
      cases a with
      | imm id ver => simp only [ArgLegal] at hl
      | mutRef id ver => simp only [ArgLegal] at hl
      | byValue id ver =>
          simp only [ArgLegal] at hl
          obtain ⟨o, hfind, hver, hty, hmut, hown, hs⟩ := hl
          subst s'
          refine ⟨?_, ?_, rfl, ?_⟩
          · have hoid : o.id = id := findObj_id hfind
            have hfind' : findObj s.objects o.id = some o := by rw [hoid]; exact hfind
            change sumBalances (eraseObj o.id s.objects) + (s.inflight + o.balance) =
              sumBalances s.objects + s.inflight
            rw [Nat.add_comm s.inflight o.balance, ← Nat.add_assoc,
              sumBalances_erase hfind']
          · intro hnd
            exact eraseObj_nodup hnd
          · intro x hx
            exact eraseObj_mem hx
  | param i =>
      cases a with
      | imm id ver => simp only [ArgLegal] at hl
      | mutRef id ver => simp only [ArgLegal] at hl
      | byValue id ver =>
          simp only [ArgLegal] at hl
          obtain ⟨o, hfind, hver, hty, hmut, hown, hs⟩ := hl
          subst s'
          refine ⟨?_, ?_, rfl, ?_⟩
          · have hoid : o.id = id := findObj_id hfind
            have hfind' : findObj s.objects o.id = some o := by rw [hoid]; exact hfind
            change sumBalances (eraseObj o.id s.objects) + (s.inflight + o.balance) =
              sumBalances s.objects + s.inflight
            rw [Nat.add_comm s.inflight o.balance, ← Nat.add_assoc,
              sumBalances_erase hfind']
          · intro hnd
            exact eraseObj_nodup hnd
          · intro x hx
            exact eraseObj_mem hx
  | struct m n args =>
      cases a with
      | imm id ver => simp only [ArgLegal] at hl
      | mutRef id ver => simp only [ArgLegal] at hl
      | byValue id ver =>
          simp only [ArgLegal] at hl
          obtain ⟨o, hfind, hver, hty, hmut, hown, hs⟩ := hl
          subst s'
          refine ⟨?_, ?_, rfl, ?_⟩
          · have hoid : o.id = id := findObj_id hfind
            have hfind' : findObj s.objects o.id = some o := by rw [hoid]; exact hfind
            change sumBalances (eraseObj o.id s.objects) + (s.inflight + o.balance) =
              sumBalances s.objects + s.inflight
            rw [Nat.add_comm s.inflight o.balance, ← Nat.add_assoc,
              sumBalances_erase hfind']
          · intro hnd
            exact eraseObj_nodup hnd
          · intro x hx
            exact eraseObj_mem hx

inductive ArgsLegal : PState → List MTy → List PTBArg → PState → Prop
  | nil (s : PState) : ArgsLegal s [] [] s
  | cons {s s1 s' : PState} {p : MTy} {ps : List MTy} {a : PTBArg} {args : List PTBArg} :
      ArgLegal s p a s1 → ArgsLegal s1 ps args s' → ArgsLegal s (p :: ps) (a :: args) s'

theorem checkArgsApply_legal :
    ∀ (params : List MTy) (args : List PTBArg) (s s' : PState),
      checkArgsApply s params args = .ok s' → ArgsLegal s params args s'
  | [], [], s, s', h => by
      simp only [checkArgsApply, Except.ok.injEq] at h
      subst s'
      exact ArgsLegal.nil s
  | [], a :: args, s, s', h => by
      simp only [checkArgsApply] at h; cases h
  | p :: ps, [], s, s', h => by
      simp only [checkArgsApply] at h; cases h
  | p :: ps, a :: args, s, s', h => by
      simp only [checkArgsApply] at h
      cases hc : checkArg s p a with
      | error e => simp only [hc] at h; cases h
      | ok s1 =>
          simp only [hc] at h
          exact ArgsLegal.cons (checkArg_legal hc) (checkArgsApply_legal ps args s1 s' h)

theorem ArgsLegal_semantics {s : PState} {params : List MTy} {args : List PTBArg}
    {s' : PState} (h : ArgsLegal s params args s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      s'.sender = s.sender ∧ ∀ o ∈ s'.objects, o ∈ s.objects := by
  induction h with
  | nil s => exact ⟨rfl, fun h => h, rfl, fun o ho => ho⟩
  | cons harg hrest ih =>
      obtain ⟨ht1, hn1, hs1, hsub1⟩ := ArgLegal_semantics harg
      obtain ⟨ht2, hn2, hs2, hsub2⟩ := ih
      refine ⟨ht2.trans ht1, fun hnd => hn2 (hn1 hnd), hs2.trans hs1, ?_⟩
      intro o ho
      exact hsub1 o (hsub2 o ho)

theorem ptbSplit_sound {s : PState} {target ver amount outId : Nat} {s' : PState}
    (h : ptbSplit s target ver amount outId = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      (∃ o, findObj s.objects target = some o ∧ o.version = ver ∧
        isCoinTy o.ty = true ∧ o.mutable = true ∧ ownerOwnedBySender s o = true ∧
        amount ≤ o.balance ∧ s'.sender = s.sender ∧ s'.inflight = s.inflight) := by
  unfold ptbSplit at h
  cases ho : findObj s.objects target with
  | none => simp only [ho] at h; cases h
  | some o =>
      simp only [ho] at h
      by_cases hver : (o.version != ver) = true
      · simp only [hver, ite_true] at h; cases h
      · simp only [hver] at h
        have hverEq : o.version = ver := nat_eq_of_bne_false (bool_false_of_not_true hver)
        by_cases hcoin : (!isCoinTy o.ty) = true
        · simp only [hcoin, ite_true] at h; cases h
        · simp only [hcoin] at h
          have hcoinT : isCoinTy o.ty = true := bool_true_of_not_bang hcoin
          by_cases hmut : (!o.mutable) = true
          · simp only [hmut, ite_true] at h; cases h
          · simp only [hmut] at h
            have hmutT : o.mutable = true := bool_true_of_not_bang hmut
            by_cases hown : (!ownerOwnedBySender s o) = true
            · simp only [hown, ite_true] at h; cases h
            · simp only [hown] at h
              have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
              by_cases hdup : (s.objects.any (fun x => x.id == outId)) = true
              · simp only [hdup, ite_true] at h; cases h
              · simp only [hdup] at h
                have hdupF : s.objects.any (fun x => x.id == outId) = false :=
                  bool_false_of_not_true hdup
                have hnotmem : outId ∉ idsOf s.objects := not_mem_ids_of_any_false hdupF
                by_cases hbal : o.balance < amount
                · simp only [hbal, ite_true] at h; cases h
                · simp only [hbal, ite_false] at h
                  have hle : amount ≤ o.balance := by omega
                  simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                  subst s'
                  refine ⟨?_, ?_, ⟨o, rfl, hverEq, hcoinT, hmutT, hownT, hle, rfl, rfl⟩⟩
                  · unfold PState.totalValue
                    simp only [sumBalances]
                    have hsu := sumBalances_update
                      (l := s.objects) (id := target)
                      (f := fun x => { x with balance := x.balance - amount }) ho
                    simp only [sumBalances] at hsu
                    simp only [List.map_cons, List.sum_cons]
                    have hsub : o.balance - amount + amount = o.balance :=
                      Nat.sub_add_cancel hle
                    omega
                  · intro hnd
                    unfold PState.objIdsNodup at hnd ⊢
                    have hfix : ∀ x : PObject,
                        ({ x with balance := x.balance - amount } : PObject).id = x.id :=
                      fun _ => rfl
                    have hupd : (idsOf (updateObj target
                        (fun x => { x with balance := x.balance - amount }) s.objects)).Nodup := by
                      have hh := updateObj_nodup s.objects target
                        (fun x => { x with balance := x.balance - amount }) hfix hnd
                      simpa only [idsOf] using hh
                    have hupdIds : idsOf (updateObj target
                        (fun x => { x with balance := x.balance - amount }) s.objects) =
                        idsOf s.objects := updateObj_ids s.objects target
                          (fun x => { x with balance := x.balance - amount }) hfix
                    have hfreshNot : outId ∉ idsOf (updateObj target
                        (fun x => { x with balance := x.balance - amount }) s.objects) := by
                      rw [hupdIds]
                      exact hnotmem
                    dsimp only
                    change (outId :: idsOf (updateObj target
                        (fun x => { x with balance := x.balance - amount }) s.objects)).Nodup
                    rw [List.nodup_cons]
                    exact ⟨hfreshNot, hupd⟩


theorem nat_ne_of_beq_false {a b : Nat} (h : (a == b) = false) : a ≠ b := by
  intro heq
  subst b
  simp at h

theorem findObj_update_same {l : List PObject} {id : Nat} {f : PObject → PObject}
    (hfix : ∀ o, (f o).id = o.id) {o : PObject} (h : findObj l id = some o) :
    findObj (updateObj id f l) id = some (f o) := by
  induction l with
  | nil => simp only [findObj] at h; cases h
  | cons x xs ih =>
      simp only [findObj] at h
      by_cases hx : x.id = id
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        have hfx : (f x).id = id := by rw [hfix x]; exact hx
        simp only [updateObj, hx, ite_true, findObj, hfx]
      · simp only [hx, ite_false] at h
        simp only [updateObj, hx, ite_false, findObj, ite_false]
        exact ih h

theorem ptbMerge_sound {s : PState} {target tver source sver : Nat} {s' : PState}
    (h : ptbMerge s target tver source sver = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      (∃ t src, findObj s.objects target = some t ∧ findObj s.objects source = some src ∧
        t.version = tver ∧ src.version = sver ∧ source ≠ target ∧
        isCoinTy t.ty = true ∧ isCoinTy src.ty = true ∧ MTy.beq t.ty src.ty = true ∧
        t.mutable = true ∧ src.mutable = true ∧ ownerOwnedBySender s t = true ∧
        ownerOwnedBySender s src = true ∧ s'.sender = s.sender ∧ s'.inflight = s.inflight) := by
  unfold ptbMerge at h
  cases ht : findObj s.objects target with
  | none => simp only [ht] at h; cases h
  | some t =>
      simp only [ht] at h
      cases hs : findObj s.objects source with
      | none => simp only [hs] at h; cases h
      | some src =>
          simp only [hs] at h
          by_cases hver : (t.version != tver) = true
          · simp only [hver, ite_true] at h; cases h
          · simp only [hver] at h
            have htver : t.version = tver := nat_eq_of_bne_false (bool_false_of_not_true hver)
            by_cases sverB : (src.version != sver) = true
            · simp only [sverB, ite_true] at h; cases h
            · simp only [sverB] at h
              have hsver : src.version = sver := nat_eq_of_bne_false (bool_false_of_not_true sverB)
              by_cases hsame : (source == target) = true
              · simp only [hsame, ite_true] at h; cases h
              · simp only [hsame] at h
                have hne : source ≠ target :=
                  nat_ne_of_beq_false (bool_false_of_not_true hsame)
                by_cases hct : (!isCoinTy t.ty) = true
                · simp only [hct, ite_true] at h; cases h
                · simp only [hct] at h
                  have hctT : isCoinTy t.ty = true := bool_true_of_not_bang hct
                  by_cases hcs : (!isCoinTy src.ty) = true
                  · simp only [hcs, ite_true] at h; cases h
                  · simp only [hcs] at h
                    have hcsT : isCoinTy src.ty = true := bool_true_of_not_bang hcs
                    by_cases hty : (!MTy.beq t.ty src.ty) = true
                    · simp only [hty, ite_true] at h; cases h
                    · simp only [hty] at h
                      have htyT : MTy.beq t.ty src.ty = true := bool_true_of_not_bang hty
                      by_cases hmt : (!t.mutable) = true
                      · simp only [hmt, ite_true] at h; cases h
                      · simp only [hmt] at h
                        have hmtT : t.mutable = true := bool_true_of_not_bang hmt
                        by_cases hms : (!src.mutable) = true
                        · simp only [hms, ite_true] at h; cases h
                        · simp only [hms] at h
                          have hmsT : src.mutable = true := bool_true_of_not_bang hms
                          by_cases hot : (!ownerOwnedBySender s t) = true
                          · simp only [hot, ite_true] at h; cases h
                          · simp only [hot] at h
                            have hotT : ownerOwnedBySender s t = true := bool_true_of_not_bang hot
                            by_cases hos : (!ownerOwnedBySender s src) = true
                            · simp only [hos, ite_true] at h; cases h
                            · simp only [hos] at h
                              have hosT : ownerOwnedBySender s src = true := bool_true_of_not_bang hos
                              simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
                              subst s'
                              refine ⟨?_, ?_, ⟨t, src, rfl, rfl, htver, hsver, hne, hctT, hcsT, htyT,
                                hmtT, hmsT, hotT, hosT, rfl, rfl⟩⟩
                              · unfold PState.totalValue
                                dsimp only
                                have hfix : ∀ x : PObject,
                                    ({ x with balance := x.balance + src.balance } : PObject).id = x.id :=
                                  fun _ => rfl
                                have hupdFind : findObj (updateObj target
                                    (fun x => { x with balance := x.balance + src.balance }) s.objects)
                                    source = some src :=
                                  findObj_update_ne hfix hne hs
                                have herase := sumBalances_erase hupdFind
                                have hupd := sumBalances_update (l := s.objects) (id := target)
                                  (f := fun x => { x with balance := x.balance + src.balance }) ht
                                dsimp only at herase hupd
                                omega
                              · intro hnd
                                unfold PState.objIdsNodup at hnd ⊢
                                have hfix : ∀ x : PObject,
                                    ({ x with balance := x.balance + src.balance } : PObject).id = x.id :=
                                  fun _ => rfl
                                exact eraseObj_nodup (updateObj_nodup s.objects target
                                  (fun x => { x with balance := x.balance + src.balance }) hfix hnd)

theorem ptbTransfer_sound {s : PState} {obj ver recipient : Nat} {s' : PState}
    (h : ptbTransfer s obj ver recipient = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      (∃ o, findObj s.objects obj = some o ∧ o.version = ver ∧ o.mutable = true ∧
        ownerOwnedBySender s o = true ∧
        findObj s'.objects obj = some { o with owner := .address recipient, mutable := false } ∧
        s'.sender = s.sender ∧ s'.inflight = s.inflight) := by
  unfold ptbTransfer at h
  cases ho : findObj s.objects obj with
  | none => simp only [ho] at h; cases h
  | some o =>
      simp only [ho] at h
      by_cases hver : (o.version != ver) = true
      · simp only [hver, ite_true] at h; cases h
      · simp only [hver] at h
        have hverEq : o.version = ver := nat_eq_of_bne_false (bool_false_of_not_true hver)
        by_cases hmut : (!o.mutable) = true
        · simp only [hmut, ite_true] at h; cases h
        · simp only [hmut] at h
          have hmutT : o.mutable = true := bool_true_of_not_bang hmut
          by_cases hown : (!ownerOwnedBySender s o) = true
          · simp only [hown, ite_true] at h; cases h
          · simp only [hown] at h
            have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
            simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
            subst s'
            refine ⟨?_, ?_, ⟨o, rfl, hverEq, hmutT, hownT, ?_, rfl, rfl⟩⟩
            · unfold PState.totalValue
              dsimp only
              have hfix : ∀ x : PObject,
                  ({ x with owner := .address recipient, mutable := false } : PObject).id = x.id :=
                fun _ => rfl
              have hsu := sumBalances_update (l := s.objects) (id := obj)
                (f := fun x => { x with owner := .address recipient, mutable := false }) ho
              dsimp only at hsu
              omega
            · intro hnd
              unfold PState.objIdsNodup at hnd ⊢
              have hfix : ∀ x : PObject,
                  ({ x with owner := .address recipient, mutable := false } : PObject).id = x.id :=
                fun _ => rfl
              exact updateObj_nodup s.objects obj
                (fun x => { x with owner := .address recipient, mutable := false }) hfix hnd
            · dsimp only
              exact findObj_update_same (f := fun x =>
                { x with owner := .address recipient, mutable := false }) (fun _ => rfl) ho

theorem ptbShare_sound {s : PState} {obj ver : Nat} {s' : PState}
    (h : ptbShare s obj ver = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      (∃ o, findObj s.objects obj = some o ∧ o.version = ver ∧ o.mutable = true ∧
        ownerOwnedBySender s o = true ∧
        findObj s'.objects obj = some { o with owner := .shared o.version, mutable := true } ∧
        s'.sender = s.sender ∧ s'.inflight = s.inflight) := by
  unfold ptbShare at h
  cases ho : findObj s.objects obj with
  | none => simp only [ho] at h; cases h
  | some o =>
      simp only [ho] at h
      by_cases hver : (o.version != ver) = true
      · simp only [hver, ite_true] at h; cases h
      · simp only [hver] at h
        have hverEq : o.version = ver := nat_eq_of_bne_false (bool_false_of_not_true hver)
        by_cases hmut : (!o.mutable) = true
        · simp only [hmut, ite_true] at h; cases h
        · simp only [hmut] at h
          have hmutT : o.mutable = true := bool_true_of_not_bang hmut
          by_cases hown : (!ownerOwnedBySender s o) = true
          · simp only [hown, ite_true] at h; cases h
          · simp only [hown] at h
            have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
            simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
            subst s'
            refine ⟨?_, ?_, ⟨o, rfl, hverEq, hmutT, hownT, ?_, rfl, rfl⟩⟩
            · unfold PState.totalValue
              dsimp only
              have hfix : ∀ x : PObject,
                  ({ x with owner := .shared o.version, mutable := true } : PObject).id = x.id :=
                fun _ => rfl
              have hsu := sumBalances_update (l := s.objects) (id := obj)
                (f := fun x => { x with owner := .shared o.version, mutable := true }) ho
              dsimp only at hsu
              omega
            · intro hnd
              unfold PState.objIdsNodup at hnd ⊢
              have hfix : ∀ x : PObject,
                  ({ x with owner := .shared o.version, mutable := true } : PObject).id = x.id :=
                fun _ => rfl
              exact updateObj_nodup s.objects obj
                (fun x => { x with owner := .shared o.version, mutable := true }) hfix hnd
            · dsimp only
              exact findObj_update_same (f := fun x =>
                { x with owner := .shared o.version, mutable := true }) (fun _ => rfl) ho

theorem ptbFreeze_sound {s : PState} {obj ver : Nat} {s' : PState}
    (h : ptbFreeze s obj ver = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      (∃ o, findObj s.objects obj = some o ∧ o.version = ver ∧
        ownerOwnedBySender s o = true ∧
        findObj s'.objects obj = some { o with owner := .immutable, mutable := false } ∧
        s'.sender = s.sender ∧ s'.inflight = s.inflight) := by
  unfold ptbFreeze at h
  cases ho : findObj s.objects obj with
  | none => simp only [ho] at h; cases h
  | some o =>
      simp only [ho] at h
      by_cases hver : (o.version != ver) = true
      · simp only [hver, ite_true] at h; cases h
      · simp only [hver] at h
        have hverEq : o.version = ver := nat_eq_of_bne_false (bool_false_of_not_true hver)
        by_cases hown : (!ownerOwnedBySender s o) = true
        · simp only [hown, ite_true] at h; cases h
        · simp only [hown] at h
          have hownT : ownerOwnedBySender s o = true := bool_true_of_not_bang hown
          simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
          subst s'
          refine ⟨?_, ?_, ⟨o, rfl, hverEq, hownT, ?_, rfl, rfl⟩⟩
          · unfold PState.totalValue
            dsimp only
            have hfix : ∀ x : PObject,
                ({ x with owner := .immutable, mutable := false } : PObject).id = x.id :=
              fun _ => rfl
            have hsu := sumBalances_update (l := s.objects) (id := obj)
              (f := fun x => { x with owner := .immutable, mutable := false }) ho
            dsimp only at hsu
            omega
          · intro hnd
            unfold PState.objIdsNodup at hnd ⊢
            have hfix : ∀ x : PObject,
                ({ x with owner := .immutable, mutable := false } : PObject).id = x.id :=
              fun _ => rfl
            exact updateObj_nodup s.objects obj
              (fun x => { x with owner := .immutable, mutable := false }) hfix hnd
          · dsimp only
            exact findObj_update_same (f := fun x =>
              { x with owner := .immutable, mutable := false }) (fun _ => rfl) ho

theorem ptbMoveCall_sound {w : Program} {fuel : Nat} {s : PState}
    {calleeMod callee : Name} {typeArgs : List MTy} {args : List PTBArg} {s' : PState}
    (h : ptbMoveCall w fuel s calleeMod callee typeArgs args = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) ∧
      s'.sender = s.sender ∧ (∀ o ∈ s'.objects, o ∈ s.objects) ∧
      nodupNats (argIds args) = true ∧
      (∃ params results,
        checkCall w fuel [] .ptb calleeMod callee typeArgs = .ok (params, results) ∧
        CallSig w fuel [] .ptb calleeMod callee typeArgs params results ∧
        ArgsLegal s params args s') := by
  unfold ptbMoveCall at h
  cases hc : checkCall w fuel [] .ptb calleeMod callee typeArgs with
  | error e => simp only [hc] at h; cases h
  | ok resp =>
      obtain ⟨params, results⟩ := resp
      simp only [hc] at h
      by_cases hnd : (!nodupNats (argIds args)) = true
      · simp only [hnd, ite_true] at h; cases h
      · simp only [hnd] at h
        have hndT : nodupNats (argIds args) = true := bool_true_of_not_bang hnd
        simp only [Bool.false_eq_true, ite_false] at h
        have hleg := checkArgsApply_legal params args s s' h
        obtain ⟨ht, hn, hsnd, hsub⟩ := ArgsLegal_semantics hleg
        exact ⟨ht, hn, hsnd, hsub, hndT,
          ⟨params, results, rfl, (checkCall_sound hc).1, hleg⟩⟩

theorem ptbStep_sound {w : Program} {fuel : Nat} {s : PState} {cmd : PTBCommand}
    {s' : PState} (h : ptbStep w fuel s cmd = .ok s') :
    s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup) := by
  cases cmd with
  | splitCoin target ver amount outId =>
      simp only [ptbStep] at h
      have hs := ptbSplit_sound h
      exact ⟨hs.1, hs.2.1⟩
  | mergeCoins target tver source sver =>
      simp only [ptbStep] at h
      have hs := ptbMerge_sound h
      exact ⟨hs.1, hs.2.1⟩
  | transferObject obj ver recipient =>
      simp only [ptbStep] at h
      have hs := ptbTransfer_sound h
      exact ⟨hs.1, hs.2.1⟩
  | shareObject obj ver =>
      simp only [ptbStep] at h
      have hs := ptbShare_sound h
      exact ⟨hs.1, hs.2.1⟩
  | freezeObject obj ver =>
      simp only [ptbStep] at h
      have hs := ptbFreeze_sound h
      exact ⟨hs.1, hs.2.1⟩
  | moveCall m f targs args =>
      simp only [ptbStep] at h
      have hs := ptbMoveCall_sound h
      exact ⟨hs.1, hs.2.1⟩

theorem ptbRun_sound {w : Program} {fuel : Nat} :
    ∀ (cmds : List PTBCommand) (s s' : PState),
      ptbRun w fuel cmds s = .ok s' →
      s'.totalValue = s.totalValue ∧ (s.objIdsNodup → s'.objIdsNodup)
  | [], s, s', h => by
      simp only [ptbRun, Except.ok.injEq] at h
      subst s'
      exact ⟨rfl, fun hnd => hnd⟩
  | cmd :: rest, s, s', h => by
      simp only [ptbRun] at h
      cases hs : ptbStep w fuel s cmd with
      | error e => simp only [hs] at h; cases h
      | ok s1 =>
          simp only [hs] at h
          obtain ⟨ht1, hn1⟩ := ptbStep_sound hs
          obtain ⟨ht2, hn2⟩ := ptbRun_sound rest s1 s' h
          exact ⟨ht2.trans ht1, fun hnd => hn2 (hn1 hnd)⟩

/-! ## Concrete checker examples -/

theorem ability_copy_example : hasCopy ⟨true, false, false, false⟩ = true := rfl

theorem ability_drop_example : hasDrop ⟨false, true, false, false⟩ = true := rfl

theorem ability_contains_example :
    (⟨true, true, false, false⟩ : Abilities).contains ⟨true, false, false, false⟩ = true := rfl

/-- Copying a mutable reference is rejected because `&mut T` lacks `copy`. -/
theorem copy_mut_ref_rejected :
    checkInstr (Program.mk []) 4 `m [] (.copyLoc 0)
      { locals := [some (MTy.ref true (MTy.base `u64))], stack := [] } = .error .notCopy := by
  simp [checkInstr, typeAbilitiesWith, hasCopy]

/-- An empty struct with no abilities is accepted by the struct checker. -/
def exampleEmptyStruct : StructDef where
  name := `S
  params := []
  fields := []
  abilities := ⟨false, false, false, false⟩

theorem empty_struct_accepted :
    checkStruct (Program.mk []) 4 `p [] exampleEmptyStruct = .ok () := by
  simp [checkStruct, phantomOK, keyFieldOK, fieldsAbilityOK, exampleEmptyStruct]

end MoveVerifier
end Spec
