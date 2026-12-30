import Spec.MoveVM

/-!
# A verified type checker for the straight-line `Spec.Ins` fragment

This file defines a small type system for the pure, straight-line expression fragment of
`Spec.Ins` (the Move bytecode subset of `Spec.MoveVM`) and proves its soundness against
`Spec.MoveVM.step` / `Spec.exec`.

## Supported subset

The checker accepts exactly these instructions (all others make `typeStep` return `none`):

* constants and boolean literals: `ldU64`, `ldConst128`, `ldU128`, `ldTrue`, `ldFalse`;
* casts and stack administration: `castU128`, `castU64`, `pop`;
* checked arithmetic: `add`, `sub`, `mul`, `div` (both `u64` and `u128`);
* comparisons: `lt`, `le`, `gt`, `ge` (`u64` and `u128`), `eq` (`u64`, `u128`, `bool`);
* boolean negation: `not`;
* the terminator `ret` (only as the last instruction of the program);
* the explicit abort `abort c` (always fails with `moveAbort c`, so any continuation state
  is vacuously well-typed).

Programs are checked from the empty operand stack. A program must end in `ret`.

## What is proved

* `typeStep_sound`: one step from a stack matching the checker's type list is either a
  `.yield` to a state whose stack matches the checker's next type list, or an error that is
  either `.arithmeticOverflow` (overflow or division by zero) or the explicit
  `.moveAbort c` of the current `abort c` instruction.
* `exec_typed`: a whole `exec` run of a checked program (with enough fuel) either finishes
  `.ok` at the final `ret` with a stack matching the checker's result type, or returns an
  allowed error (`.arithmeticOverflow` or `.moveAbort c` for an `abort c` in the program).
* `typeCheck_never_stack_error`: in particular, a checked program never fails with the
  Move stack/type error codes `0x20002` / `0x20003` / `0x20005` (or `0xff`) unless the
  program itself contains an explicit `abort` with that code.

## Not covered (TCB / limitations)

This is **not** a full Move bytecode verifier. It does not model structs, generics,
abilities (`copy`/`drop`/`store`/`key`), references or the borrow checker, visibility,
locals typing (`copyLoc`/`moveLoc`/`stLoc`), control flow / join typing of branches,
object or table operations, framework calls, or the PTB runtime. Those instructions are
rejected by `typeStep`, so the soundness theorem only concerns the fragment above.

`typeCheck` itself is plain computable Lean (no `native_decide`); the proofs use only
Lean's core library (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Spec
open Kit

/-- Value types tracked by the checker. -/
inductive Ty where
  | u64
  | u128
  | bool
  deriving Repr, DecidableEq, Inhabited

/-- The type of an operand, if it is a first-class value of the tracked fragment. -/
def Operand.ty? : Operand → Option Ty
  | .u64 _ => some .u64
  | .u128 _ => some .u128
  | .bool _ => some .bool
  | _ => none

/-- A concrete operand stack matches a list of types (top first). -/
inductive StackHas : List Operand → List Ty → Prop
  | nil : StackHas [] []
  | cons {o t ty ts} : Operand.ty? o = some ty → StackHas t ts → StackHas (o :: t) (ty :: ts)

/-- Invert the head of a non-empty typed stack. -/
theorem StackHas.head_inv {s : List Operand} {ty : Ty} {ts : List Ty}
    (h : StackHas s (ty :: ts)) :
    ∃ o t, s = o :: t ∧ Operand.ty? o = some ty ∧ StackHas t ts := by
  cases h with
  | cons ho ht => exact ⟨_, _, rfl, ho, ht⟩

/-- Invert the value type of a concrete `u64` operand. -/
theorem Operand.ty?_u64_inv {o : Operand} (h : Operand.ty? o = some .u64) :
    ∃ v, o = .u64 v := by
  cases o <;> simp [Operand.ty?] at h ⊢

/-- Invert the value type of a concrete `u128` operand. -/
theorem Operand.ty?_u128_inv {o : Operand} (h : Operand.ty? o = some .u128) :
    ∃ v, o = .u128 v := by
  cases o <;> simp [Operand.ty?] at h ⊢

/-- Invert the value type of a concrete `bool` operand. -/
theorem Operand.ty?_bool_inv {o : Operand} (h : Operand.ty? o = some .bool) :
    ∃ v, o = .bool v := by
  cases o <;> simp [Operand.ty?] at h ⊢

/-- The stack effect of one instruction. The list is top-first, matching `M.stack`. -/
def typeStep : Ins → List Ty → Option (List Ty)
  | .ldU64 _, ts => some (.u64 :: ts)
  | .ldConst128 _, ts => some (.u128 :: ts)
  | .ldU128 _, ts => some (.u128 :: ts)
  | .ldTrue, ts => some (.bool :: ts)
  | .ldFalse, ts => some (.bool :: ts)
  | .castU128, .u64 :: ts => some (.u128 :: ts)
  | .castU64, .u128 :: ts => some (.u64 :: ts)
  | .pop, _ :: ts => some ts
  | .not, .bool :: ts => some (.bool :: ts)
  | .add, .u64 :: .u64 :: ts => some (.u64 :: ts)
  | .add, .u128 :: .u128 :: ts => some (.u128 :: ts)
  | .sub, .u64 :: .u64 :: ts => some (.u64 :: ts)
  | .sub, .u128 :: .u128 :: ts => some (.u128 :: ts)
  | .mul, .u64 :: .u64 :: ts => some (.u64 :: ts)
  | .mul, .u128 :: .u128 :: ts => some (.u128 :: ts)
  | .div, .u64 :: .u64 :: ts => some (.u64 :: ts)
  | .div, .u128 :: .u128 :: ts => some (.u128 :: ts)
  | .lt, .u64 :: .u64 :: ts => some (.bool :: ts)
  | .lt, .u128 :: .u128 :: ts => some (.bool :: ts)
  | .le, .u64 :: .u64 :: ts => some (.bool :: ts)
  | .le, .u128 :: .u128 :: ts => some (.bool :: ts)
  | .gt, .u64 :: .u64 :: ts => some (.bool :: ts)
  | .gt, .u128 :: .u128 :: ts => some (.bool :: ts)
  | .ge, .u64 :: .u64 :: ts => some (.bool :: ts)
  | .ge, .u128 :: .u128 :: ts => some (.bool :: ts)
  | .eq, .u64 :: .u64 :: ts => some (.bool :: ts)
  | .eq, .u128 :: .u128 :: ts => some (.bool :: ts)
  | .eq, .bool :: .bool :: ts => some (.bool :: ts)
  | .abort _, ts => some ts
  | _, _ => none

/-- The instruction at the join point of a prefix and a suffix is found at the prefix's length. -/
theorem tyGetElem?_append_self {pre : List Ins} {ins : Ins} {rest : List Ins} :
    (pre ++ ins :: rest)[pre.length]? = some ins := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem tyGetElem?_append_singleton {pre : List Ins} {ins : Ins} :
    (pre ++ [ins])[pre.length]? = some ins := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Errors an instruction may produce without violating the typing judgment. -/
def AllowedStepErr (ins : Ins) (e : Err) : Prop :=
  e = .arithmeticOverflow ∨ ∃ c, ins = .abort c ∧ e = .moveAbort c

/-- One typing step is sound: any instruction accepted by `typeStep` either yields a state
whose stack matches the next type list, or fails only in an allowed way. -/
theorem typeStep_sound (ins : Ins) (ts ts1 : List Ty)
    (h : typeStep ins ts = some ts1)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) (hst : StackHas m.stack ts) :
    (∃ m', step (pre ++ ins :: rest) m = .yield m' ∧
           m'.pc = (pre ++ [ins]).length ∧ StackHas m'.stack ts1)
    ∨ (∃ e, step (pre ++ ins :: rest) m = .err e ∧ AllowedStepErr ins e) := by
  cases ins with
  | ldU64 v =>
      unfold typeStep at h
      simp only [Option.some.injEq] at h
      subst h
      left
      refine ⟨{ m with stack := .u64 v :: m.stack, pc := m.pc + 1 }, ?_, ?_, ?_⟩
      · simp only [step, hpc, tyGetElem?_append_self]
      · simp [List.length_append, hpc]
      · exact StackHas.cons rfl hst
  | ldConst128 v =>
      unfold typeStep at h
      simp only [Option.some.injEq] at h
      subst h
      left
      refine ⟨{ m with stack := .u128 v :: m.stack, pc := m.pc + 1 }, ?_, ?_, ?_⟩
      · simp only [step, hpc, tyGetElem?_append_self]
      · simp [List.length_append, hpc]
      · exact StackHas.cons rfl hst
  | ldU128 v =>
      unfold typeStep at h
      simp only [Option.some.injEq] at h
      subst h
      left
      refine ⟨{ m with stack := .u128 v :: m.stack, pc := m.pc + 1 }, ?_, ?_, ?_⟩
      · simp only [step, hpc, tyGetElem?_append_self]
      · simp [List.length_append, hpc]
      · exact StackHas.cons rfl hst
  | ldTrue =>
      unfold typeStep at h
      simp only [Option.some.injEq] at h
      subst h
      left
      refine ⟨{ m with stack := .bool true :: m.stack, pc := m.pc + 1 }, ?_, ?_, ?_⟩
      · simp only [step, hpc, tyGetElem?_append_self]
      · simp [List.length_append, hpc]
      · exact StackHas.cons rfl hst
  | ldFalse =>
      unfold typeStep at h
      simp only [Option.some.injEq] at h
      subst h
      left
      refine ⟨{ m with stack := .bool false :: m.stack, pc := m.pc + 1 }, ?_, ?_, ?_⟩
      · simp only [step, hpc, tyGetElem?_append_self]
      · simp [List.length_append, hpc]
      · exact StackHas.cons rfl hst
  | castU128 =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho
          unfold typeStep at h
          simp only [Option.some.injEq] at h
          subst h
          left
          refine ⟨{ m with stack := .u128 (U128.ofU64 a) :: t, pc := m.pc + 1 }, ?_, ?_, ?_⟩
          · simp only [step, hpc, tyGetElem?_append_self, hm]
          · simp [List.length_append, hpc]
          · exact StackHas.cons rfl ht
        | u128 => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | castU64 =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 => unfold typeStep at h; cases h
        | u128 =>
          obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho
          unfold typeStep at h
          simp only [Option.some.injEq] at h
          subst h
          left
          refine ⟨{ m with stack := .u64 (U128.toU64 a) :: t, pc := m.pc + 1 }, ?_, ?_, ?_⟩
          · simp only [step, hpc, tyGetElem?_append_self, hm]
          · simp [List.length_append, hpc]
          · exact StackHas.cons rfl ht
        | bool => unfold typeStep at h; cases h
  | pop =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        unfold typeStep at h
        simp only [Option.some.injEq] at h
        subst h
        left
        refine ⟨{ m with stack := t, pc := m.pc + 1 }, ?_, ?_, ?_⟩
        · simp only [step, hpc, tyGetElem?_append_self, hm]
        · simp [List.length_append, hpc]
        · exact ht
  | not =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 => unfold typeStep at h; cases h
        | u128 => unfold typeStep at h; cases h
        | bool =>
          obtain ⟨a, rfl⟩ := Operand.ty?_bool_inv ho
          unfold typeStep at h
          simp only [Option.some.injEq] at h
          subst h
          left
          refine ⟨{ m with stack := .bool (!a) :: t, pc := m.pc + 1 }, ?_, ?_, ?_⟩
          · simp only [step, hpc, tyGetElem?_append_self, hm]
          · simp [List.length_append, hpc]
          · exact StackHas.cons rfl ht
  | add =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hov : a + b < a
              · right
                refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                rw [ite_eq_left hov]
              · left
                refine ⟨{ m with stack := .u64 (a + b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right hov]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hov : U128.addOverflow a b = true
              · right
                refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                rw [ite_eq_left hov]
              · left
                refine ⟨{ m with stack := .u128 (U128.add a b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right hov]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | sub =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hov : a < b
              · right
                refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                rw [ite_eq_left hov]
              · left
                refine ⟨{ m with stack := .u64 (a - b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right hov]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hov : U128.subOverflow a b = true
              · right
                refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                rw [ite_eq_left hov]
              · left
                refine ⟨{ m with stack := .u128 (U128.sub a b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right hov]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | mul =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              cases h0 : (a == 0) with
              | true =>
                left
                refine ⟨{ m with stack := .u64 0 :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_left h0]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
              | false =>
                have h0' : ¬ ((a == 0) = true) := by simp [h0]
                cases hq : ((a * b) / a == b) with
                | true =>
                  left
                  refine ⟨{ m with stack := .u64 (a * b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                  · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                    rw [ite_eq_right h0', ite_eq_left hq]
                  · simp [List.length_append, hpc]
                  · exact StackHas.cons rfl ht2
                | false =>
                  have hq' : ¬ (((a * b) / a == b) = true) := by simp [hq]
                  right
                  refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                  simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right h0', ite_eq_right hq']
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases h0 : a = 0
              · left
                refine ⟨{ m with stack := .u128 0 :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_left h0]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
              · by_cases hq : U128.div (U128.mul a b) a = b
                · left
                  refine ⟨{ m with stack := .u128 (U128.mul a b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                  · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                    rw [ite_eq_right h0, ite_eq_left hq]
                  · simp [List.length_append, hpc]
                  · exact StackHas.cons rfl ht2
                · right
                  refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                  simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right h0, ite_eq_right hq]
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | div =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hz : b = 0
              · right
                refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                rw [ite_eq_left hz]
              · left
                refine ⟨{ m with stack := .u64 (a / b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right hz]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hz : b = 0
              · right
                refine ⟨.arithmeticOverflow, ?_, Or.inl rfl⟩
                simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                rw [ite_eq_left hz]
              · left
                refine ⟨{ m with stack := .u128 (U128.div a b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
                · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
                  rw [ite_eq_right hz]
                · simp [List.length_append, hpc]
                · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | lt =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (a < b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (a < b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | le =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (a ≤ b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (a ≤ b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | gt =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (b < a) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (b < a) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | ge =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (b ≤ a) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (b ≤ a) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool => unfold typeStep at h; cases h
  | eq =>
      cases ts with
      | nil => unfold typeStep at h; cases h
      | cons ty ts' =>
        obtain ⟨o, t, hm, ho, ht⟩ := StackHas.head_inv hst
        cases ty with
        | u64 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u64_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u64_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (a == b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | u128 => unfold typeStep at h; cases h
            | bool => unfold typeStep at h; cases h
        | u128 =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 =>
              obtain ⟨b, rfl⟩ := Operand.ty?_u128_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_u128_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (decide (a = b)) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
            | bool => unfold typeStep at h; cases h
        | bool =>
          cases ts' with
          | nil => unfold typeStep at h; cases h
          | cons ty2 ts'' =>
            obtain ⟨o2, t2, hm2, ho2, ht2⟩ := StackHas.head_inv ht
            cases ty2 with
            | u64 => unfold typeStep at h; cases h
            | u128 => unfold typeStep at h; cases h
            | bool =>
              obtain ⟨b, rfl⟩ := Operand.ty?_bool_inv ho
              obtain ⟨a, rfl⟩ := Operand.ty?_bool_inv ho2
              unfold typeStep at h
              simp only [Option.some.injEq] at h
              subst h
              left
              refine ⟨{ m with stack := .bool (a == b) :: t2, pc := m.pc + 1 }, ?_, ?_, ?_⟩
              · simp only [step, hpc, tyGetElem?_append_self, hm, hm2]
              · simp [List.length_append, hpc]
              · exact StackHas.cons rfl ht2
  | abort c =>
      unfold typeStep at h
      simp only [Option.some.injEq] at h
      subst h
      right
      exact ⟨.moveAbort c, by simp [step, hpc], Or.inr ⟨c, rfl, rfl⟩⟩
  | _ => unfold typeStep at h; cases h

/-! ## Running the checker over a program -/

/-- Type a suffix of instructions from an initial stack type (top first). `ret` is accepted
only as the final instruction; the result is the stack type at that `ret`. -/
def runType : List Ins → List Ty → Option (List Ty)
  | [], ts => some ts
  | .ret :: rest, ts => match rest with | [] => some ts | _ => none
  | ins :: rest, ts =>
      match typeStep ins ts with
      | some ts' => runType rest ts'
      | none => none

theorem runType_ret {rest : List Ins} {ts ts' : List Ty}
    (h : runType (.ret :: rest) ts = some ts') : rest = [] ∧ ts' = ts := by
  cases rest with
  | nil =>
    simp only [runType, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | cons r rs =>
    simp only [runType] at h
    cases h

theorem runType_cons_of_ne_ret {ins : Ins} {rest : List Ins} {ts ts' : List Ty}
    (hne : ins ≠ .ret) (h : runType (ins :: rest) ts = some ts') :
    ∃ ts1, typeStep ins ts = some ts1 ∧ runType rest ts1 = some ts' := by
  cases ins with
  | ret => exact absurd rfl hne
  | _ =>
    simp only [runType] at h
    cases hty : typeStep _ ts with
    | none => simp only [hty] at h; cases h
    | some ts1 =>
      simp only [hty] at h
      exact ⟨ts1, rfl, h⟩

/-- The whole-program checker: check the stack effect and require the last instruction to
be `ret`. -/
def typeCheck (p : List Ins) : Option (List Ty) :=
  match p.getLast? with
  | some .ret => runType p []
  | _ => none

theorem typeCheck_runType {p ts} (h : typeCheck p = some ts) : runType p [] = some ts := by
  unfold typeCheck at h
  split at h
  · assumption
  · cases h

theorem typeCheck_last {p ts} (h : typeCheck p = some ts) : p.getLast? = some .ret := by
  unfold typeCheck at h
  split at h
  · assumption
  · cases h

/-- One step of a program whose remaining suffix is typed: `.ret` at the end is `.done`,
otherwise a `.yield` preserves the suffix typing, or the step is an allowed error. -/
theorem typed_step_cons (pre rest : List Ins) (ins : Ins) (m : M) (ts ts' : List Ty)
    (hpc : m.pc = pre.length) (ht : runType (ins :: rest) ts = some ts')
    (hs : StackHas m.stack ts) :
    (ins = .ret ∧ rest = [] ∧ step (pre ++ ins :: rest) m = .done m)
    ∨ (∃ (m' : M) (ts1 : List Ty), step (pre ++ ins :: rest) m = .yield m' ∧
          typeStep ins ts = some ts1 ∧ runType rest ts1 = some ts' ∧
          m'.pc = (pre ++ [ins]).length ∧ StackHas m'.stack ts1)
    ∨ (∃ e, step (pre ++ ins :: rest) m = .err e ∧ AllowedStepErr ins e) := by
  by_cases hret : ins = .ret
  · subst hret
    obtain ⟨rfl, rfl⟩ := runType_ret ht
    left
    exact ⟨rfl, rfl, by simp only [step, hpc, tyGetElem?_append_self]⟩
  · right
    obtain ⟨ts1, hty, htrest⟩ := runType_cons_of_ne_ret hret ht
    rcases typeStep_sound ins ts ts1 hty pre rest m hpc hs with
      ⟨m', hstep, hpc', hstack⟩ | ⟨e, herr, hAllowed⟩
    · left
      exact ⟨m', ts1, hstep, hty, htrest, hpc', hstack⟩
    · right
      exact ⟨e, herr, hAllowed⟩

/-- Allowed whole-program errors: arithmetic overflow (including division by zero), or an
explicit `abort` with a code that occurs in the program. -/
def ProgramErr (p : List Ins) (e : Err) : Prop :=
  e = .arithmeticOverflow ∨ ∃ c, e = .moveAbort c ∧ (.abort c) ∈ p

theorem ProgramErr_of_abort {body b1 b2 : List Ins} {c : UInt64} {e : Err}
    (hbody : body = b1 ++ .abort c :: b2) (he : e = .moveAbort c) :
    ProgramErr (body ++ [.ret]) e := by
  subst hbody
  subst he
  right
  refine ⟨c, rfl, ?_⟩
  simp only [List.mem_append, List.mem_cons, true_or, or_true]

/-- Reassociate a suffix so that the first instruction is exposed as the head after `pre`. -/
theorem append_cons_ret (pre rest : List Ins) (ins : Ins) :
    pre ++ (ins :: rest) ++ [.ret] = pre ++ ins :: (rest ++ [.ret]) := by
  rw [List.append_assoc]
  rfl

theorem append_ins_rest_ret (pre rest : List Ins) (ins : Ins) :
    (pre ++ [ins]) ++ rest ++ [.ret] = pre ++ ins :: (rest ++ [.ret]) := by
  rw [List.append_assoc, List.append_assoc]
  rfl

theorem append_singleton_append (pre rest : List Ins) (ins : Ins) :
    (pre ++ [ins]) ++ rest = pre ++ (ins :: rest) := by
  rw [List.append_assoc, List.singleton_append]

/-- Main execution theorem for a body followed by the final `ret`. Enough fuel makes the run
either finish `.ok` at the `ret` with a stack matching the checker's result type, or stop on
an allowed arithmetic/explicit abort. -/
theorem exec_typed_aux (body : List Ins) :
    ∀ (pre : List Ins) (m : M) (ts ts' : List Ty) (fuel : Nat),
      m.pc = pre.length →
      runType (body ++ [.ret]) ts = some ts' →
      StackHas m.stack ts →
      fuel ≥ body.length + 1 →
      (∃ m', exec (pre ++ body ++ [.ret]) fuel m = .ok m' ∧
             m'.pc = (pre ++ body).length ∧ StackHas m'.stack ts')
      ∨ (∃ e, exec (pre ++ body ++ [.ret]) fuel m = .err e ∧
             (e = .arithmeticOverflow ∨
              ∃ c b1 b2, body = b1 ++ .abort c :: b2 ∧ e = .moveAbort c)) := by
  induction body with
  | nil =>
    intro pre m ts ts' fuel hpc ht hs hfuel
    have ht' : runType [.ret] ts = some ts' := by simpa using ht
    obtain ⟨-, rfl⟩ := runType_ret ht'
    left
    refine ⟨m, ?_, ?_, hs⟩
    · cases fuel with
      | zero => omega
      | succ f =>
        simp only [exec, step, hpc, List.append_nil, tyGetElem?_append_singleton]
    · simp [hpc]
  | cons ins rest ih =>
    intro pre m ts ts' fuel hpc ht hs hfuel
    have ht' : runType (ins :: (rest ++ [.ret])) ts = some ts' := by
      simpa only [List.cons_append] using ht
    cases fuel with
    | zero => omega
    | succ f =>
      have hfuel' : f ≥ rest.length + 1 := by
        simp only [List.length_cons] at hfuel
        omega
      have hstep := typed_step_cons pre (rest ++ [.ret]) ins m ts ts' hpc ht' hs
      rcases hstep with ⟨hins, hrest, _⟩ | ⟨m', ts1, hyield, hty, htrest, hpc', hs'⟩ |
        ⟨e, herr, hallowed⟩
      · exfalso
        have hlen : (rest ++ [Ins.ret]).length = 0 := by rw [hrest]; rfl
        simp at hlen
      · have ih' := ih (pre ++ [ins]) m' ts1 ts' f hpc' htrest hs' hfuel'
        rcases ih' with ⟨m'', hok, hpc'', hs''⟩ | ⟨e, herr', hperr⟩
        · left
          refine ⟨m'', ?_, ?_, hs''⟩
          · rw [append_cons_ret pre rest ins]
            simp only [exec, hyield]
            rw [← append_ins_rest_ret pre rest ins, hok]
          · rw [← append_singleton_append pre rest ins]
            exact hpc''
        · right
          refine ⟨e, ?_, ?_⟩
          · rw [append_cons_ret pre rest ins]
            simp only [exec, hyield]
            rw [← append_ins_rest_ret pre rest ins, herr']
          · rcases hperr with he | ⟨c, b1, b2, hbody, he⟩
            · left; exact he
            · right
              refine ⟨c, ins :: b1, b2, ?_, he⟩
              simp only [hbody, List.cons_append]
      · right
        refine ⟨e, ?_, ?_⟩
        · rw [append_cons_ret pre rest ins]
          simp only [exec, herr]
        · rcases hallowed with he | ⟨c, hins, he⟩
          · left; exact he
          · right
            refine ⟨c, [], rest, ?_, he⟩
            simp only [hins, List.nil_append]

/-- Soundness of `typeCheck` against `Spec.exec`: from the empty stack, a checked program
with at least `p.length` fuel either returns `.ok` at its final `ret` with the checked stack
type (and `pc + 1 = p.length`), or fails only with `.arithmeticOverflow` or an explicit
`abort` code present in the program. -/
theorem typeCheck_sound (p : List Ins) (ts : List Ty) (hcheck : typeCheck p = some ts)
    (m : M) (hpc0 : m.pc = 0) (hstack : StackHas m.stack [])
    (fuel : Nat) (hfuel : p.length ≤ fuel) :
    (∃ m', exec p fuel m = .ok m' ∧ m'.pc + 1 = p.length ∧ StackHas m'.stack ts)
    ∨ (∃ e, exec p fuel m = .err e ∧ ProgramErr p e) := by
  have hrun : runType p [] = some ts := typeCheck_runType hcheck
  have hlast : p.getLast? = some .ret := typeCheck_last hcheck
  obtain ⟨body, hbody⟩ := List.getLast?_eq_some_iff.mp hlast
  subst hbody
  have hfuel' : fuel ≥ body.length + 1 := by
    simp only [List.length_append, List.length_singleton] at hfuel ⊢
    omega
  have hpc : m.pc = ([] : List Ins).length := by simpa using hpc0
  have hres := exec_typed_aux body [] m [] ts fuel hpc hrun hstack hfuel'
  rcases hres with ⟨m', hok, hpc', hs'⟩ | ⟨e, herr, hperr⟩
  · left
    refine ⟨m', ?_, ?_, hs'⟩
    · simpa only [List.nil_append] using hok
    · simp only [List.nil_append] at hpc' ⊢
      simp only [List.length_append, List.length_singleton]
      omega
  · right
    refine ⟨e, ?_, ?_⟩
    · simpa only [List.nil_append] using herr
    · rcases hperr with he | ⟨c, b1, b2, hbody', he⟩
      · left; exact he
      · exact ProgramErr_of_abort (body := body) (b1 := b1) (b2 := b2) (c := c) (e := e) hbody' he

/-- A checked program cannot fail with the Move stack/type abort codes `0x20002`,
`0x20003`, or `0x20005` (or the out-of-code code `0xff`), unless it explicitly contains an
`abort` with that code. -/
theorem typeCheck_no_stack_error (p : List Ins) (ts : List Ty) (hcheck : typeCheck p = some ts)
    (m : M) (hpc0 : m.pc = 0) (hstack : StackHas m.stack [])
    (fuel : Nat) (hfuel : p.length ≤ fuel)
    (hno : ∀ c, (.abort c) ∈ p → c ≠ 0x20002 ∧ c ≠ 0x20003 ∧ c ≠ 0x20005 ∧ c ≠ 0xff) :
    exec p fuel m ≠ .err (.moveAbort 0x20002) ∧
    exec p fuel m ≠ .err (.moveAbort 0x20003) ∧
    exec p fuel m ≠ .err (.moveAbort 0x20005) ∧
    exec p fuel m ≠ .err (.moveAbort 0xff) := by
  rcases typeCheck_sound p ts hcheck m hpc0 hstack fuel hfuel with
    ⟨m', hok, _⟩ | ⟨e, herr, hperr⟩
  · rw [hok]
    simp
  · rw [herr]
    rcases hperr with he | ⟨c, he, hmem⟩
    · subst he
      simp
    · subst he
      have hnc := hno c hmem
      have hne : ∀ bad : UInt64, c ≠ bad →
          Out.err (Err.moveAbort c) ≠ Out.err (Err.moveAbort bad) := by
        intro bad hbad h
        injection h with h'
        injection h' with h''
        exact hbad h''
      exact ⟨hne _ hnc.1, hne _ hnc.2.1, hne _ hnc.2.2.1, hne _ hnc.2.2.2⟩

/-! ## A generic compiler-fragment lemma -/

/-- Code with no `ret` anywhere, so it can be composed by list append. -/
def RetFree (p : List Ins) : Prop := ∀ ins, ins ∈ p → ins ≠ .ret

theorem RetFree.head {ins : Ins} {rest : List Ins} (h : RetFree (ins :: rest)) :
    ins ≠ .ret ∧ RetFree rest := by
  constructor
  · intro he
    subst he
    exact (h .ret (by simp)) rfl
  · intro x hx
    exact h x (by simp [hx])

theorem RetFree.append {a b : List Ins} (ha : RetFree a) (hb : RetFree b) :
    RetFree (a ++ b) := by
  intro ins hmem
  rcases List.mem_append.mp hmem with h | h
  · exact ha ins h
  · exact hb ins h

theorem retFree_singleton {ins : Ins} (h : ins ≠ .ret) : RetFree [ins] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact h

/-- Typing one instruction whose `typeStep` succeeds composes with the rest of the code. -/
theorem runType_cons_step {ins : Ins} {rest : List Ins} {ts ts1 : List Ty}
    (hne : ins ≠ .ret) (hty : typeStep ins ts = some ts1) :
    runType (ins :: rest) ts = runType rest ts1 := by
  cases ins with
  | ret => exact absurd rfl hne
  | _ =>
    simp only [runType]
    simp only [hty]

/-- Typing commutes with appending a `ret`-free suffix. -/
theorem runType_append_of_retFree {a b : List Ins} {ts ts1 ts' : List Ty}
    (hfree : RetFree a) (ha : runType a ts = some ts1)
    (hb : runType b ts1 = some ts') :
    runType (a ++ b) ts = some ts' := by
  induction a generalizing ts ts1 ts' with
  | nil =>
    simp only [List.nil_append]
    simp only [runType, Option.some.injEq] at ha
    subst ha
    exact hb
  | cons ins rest ih =>
    obtain ⟨hne, hfreeRest⟩ := RetFree.head (ins := ins) hfree
    obtain ⟨tsm, hty, hrest⟩ := runType_cons_of_ne_ret hne ha
    have h1 : runType (ins :: (rest ++ b)) ts = runType (rest ++ b) tsm :=
      runType_cons_step hne hty
    have h2 := ih hfreeRest hrest hb
    simpa only [List.cons_append] using h1.trans h2

/-- Postfix code from constants and `u64` addition, subtraction and multiplication:
exactly the shape of `Spec.Compiler.compile`. -/
inductive U64Code : List Ins → Prop
  | const (n : UInt64) : U64Code [.ldU64 n]
  | add {a b : List Ins} : U64Code a → U64Code b → U64Code (a ++ b ++ [.add])
  | sub {a b : List Ins} : U64Code a → U64Code b → U64Code (a ++ b ++ [.sub])
  | mul {a b : List Ins} : U64Code a → U64Code b → U64Code (a ++ b ++ [.mul])

theorem U64Code.retFree {code : List Ins} (h : U64Code code) : RetFree code := by
  induction h with
  | const n => exact retFree_singleton (by intro he; cases he)
  | add ha hb iha ihb =>
    have hret : Ins.add ≠ Ins.ret := by intro he; cases he
    exact RetFree.append (RetFree.append iha ihb) (retFree_singleton hret)
  | sub ha hb iha ihb =>
    have hret : Ins.sub ≠ Ins.ret := by intro he; cases he
    exact RetFree.append (RetFree.append iha ihb) (retFree_singleton hret)
  | mul ha hb iha ihb =>
    have hret : Ins.mul ≠ Ins.ret := by intro he; cases he
    exact RetFree.append (RetFree.append iha ihb) (retFree_singleton hret)

theorem U64Code.types {code : List Ins} (h : U64Code code) :
    ∀ ts : List Ty, runType code ts = some (.u64 :: ts) := by
  induction h with
  | const n =>
    intro ts
    have hne : (Ins.ldU64 n) ≠ Ins.ret := by intro he; cases he
    calc runType [.ldU64 n] ts = runType [] (.u64 :: ts) := runType_cons_step hne rfl
      _ = some (.u64 :: ts) := rfl
  | add ha hb iha ihb =>
    rename_i a b
    intro ts
    have hne : Ins.add ≠ Ins.ret := by intro he; cases he
    have hadd : runType [.add] (.u64 :: (.u64 :: ts)) = some (.u64 :: ts) := by
      calc runType [.add] (.u64 :: (.u64 :: ts))
          = runType [] (.u64 :: ts) := runType_cons_step hne rfl
        _ = some (.u64 :: ts) := rfl
    have hbadd : runType (b ++ [.add]) (.u64 :: ts) = some (.u64 :: ts) :=
      runType_append_of_retFree hb.retFree (ihb (.u64 :: ts)) hadd
    have hres := runType_append_of_retFree ha.retFree (iha ts) hbadd
    simpa only [List.append_assoc] using hres
  | sub ha hb iha ihb =>
    rename_i a b
    intro ts
    have hne : Ins.sub ≠ Ins.ret := by intro he; cases he
    have hsub : runType [.sub] (.u64 :: (.u64 :: ts)) = some (.u64 :: ts) := by
      calc runType [.sub] (.u64 :: (.u64 :: ts))
          = runType [] (.u64 :: ts) := runType_cons_step hne rfl
        _ = some (.u64 :: ts) := rfl
    have hbsub : runType (b ++ [.sub]) (.u64 :: ts) = some (.u64 :: ts) :=
      runType_append_of_retFree hb.retFree (ihb (.u64 :: ts)) hsub
    have hres := runType_append_of_retFree ha.retFree (iha ts) hbsub
    simpa only [List.append_assoc] using hres
  | mul ha hb iha ihb =>
    rename_i a b
    intro ts
    have hne : Ins.mul ≠ Ins.ret := by intro he; cases he
    have hmul : runType [.mul] (.u64 :: (.u64 :: ts)) = some (.u64 :: ts) := by
      calc runType [.mul] (.u64 :: (.u64 :: ts))
          = runType [] (.u64 :: ts) := runType_cons_step hne rfl
        _ = some (.u64 :: ts) := rfl
    have hbmul : runType (b ++ [.mul]) (.u64 :: ts) = some (.u64 :: ts) :=
      runType_append_of_retFree hb.retFree (ihb (.u64 :: ts)) hmul
    have hres := runType_append_of_retFree ha.retFree (iha ts) hbmul
    simpa only [List.append_assoc] using hres

/-- Every program shape the expression compiler produces type-checks with result `u64`. -/
theorem U64Code.typeCheck_ok {code : List Ins} (h : U64Code code) :
    typeCheck (code ++ [.ret]) = some [.u64] := by
  have hlast : (code ++ [Ins.ret]).getLast? = some Ins.ret := List.getLast?_concat
  have hret : runType [.ret] [.u64] = some [.u64] := rfl
  have hrun : runType (code ++ [.ret]) [] = some [.u64] :=
    runType_append_of_retFree h.retFree (h.types []) hret
  unfold typeCheck
  rw [hlast]
  exact hrun

/-! ## Concrete checks of the checker -/

theorem typeCheck_add_example :
    typeCheck [.ldU64 2, .ldU64 3, .add, .ret] = some [.u64] := rfl

theorem typeCheck_cast_mul_example :
    typeCheck [.ldU64 2, .castU128, .ldU128 (U128.ofNat 3), .mul, .ret] =
      some [.u128] := rfl

/-- The same shape as `Spec.Compiler.compile (.add (.const 2) (.const 3))`. -/
theorem typeCheck_compiled_add :
    typeCheck ([.ldU64 2] ++ [.ldU64 3] ++ [.add] ++ [.ret]) = some [.u64] := rfl

end Spec
