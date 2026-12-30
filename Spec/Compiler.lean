import Spec.MoveVM

/-!
# A verified expression compiler to `Spec.Ins`

A small source language of `u64` constants and checked binary arithmetic, compiled to the
`Spec.Ins` stack fragment (`ldU64`, `add`, `sub`, `mul`) and proved sound against `Spec.exec`.

* `Expr` / `eval` use the same checked `UInt64` operations as the Move VM instructions:
  `add` overflows when `a + b < a`, `sub` when `a < b`, and `mul` when `a ≠ 0` and
  `(a * b) / a ≠ b` (the `a = 0` short-circuit yields `0`).
* `compile` emits postfix code (`compile a ++ compile b ++ [op]`).
* `compile_sound_ok` / `compile_sound_overflow` prove the exact effect of the emitted code
  starting at any prefix `pre` (with `m.pc = pre.length`) and with any suffix `rest` left
  untouched: running `(compile e).length` instructions either pushes the value on top of the
  original stack at `pre.length + (compile e).length`, or `exec` aborts with
  `.arithmeticOverflow`.
* `compile_sound_exec` packages the same statement in the shape of one `exec` call whose
  suffix starts with `ret` (so the machine stops right after the compiled expression).

TCB: this is a compiler to the instruction list `List Ins` of `Spec.MoveVM`, not to a
serialized `.mv` module; the link from `Spec.Ins` to Move bytecode is the kit's decoder
(`Spec.Decode`) / checked program literals, not part of this file.
-/

namespace Spec

/-- Source expressions: `u64` constants and checked binary arithmetic. -/
inductive Expr where
  | const (n : UInt64)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- Postfix compilation to the `Spec.Ins` arithmetic stack fragment. -/
def compile : Expr → List Ins
  | .const n => [.ldU64 n]
  | .add a b => compile a ++ compile b ++ [.add]
  | .sub a b => compile a ++ compile b ++ [.sub]
  | .mul a b => compile a ++ compile b ++ [.mul]

/-- Checked evaluation matching `Spec.MoveVM.step` for `ldU64` / `add` / `sub` / `mul`:
`none` exactly when the corresponding instruction would abort `.arithmeticOverflow`. -/
def eval : Expr → Option UInt64
  | .const n => some n
  | .add a b =>
    match eval a, eval b with
    | some x, some y => if x + y < x then none else some (x + y)
    | _, _ => none
  | .sub a b =>
    match eval a, eval b with
    | some x, some y => if x < y then none else some (x - y)
    | _, _ => none
  | .mul a b =>
    match eval a, eval b with
    | some x, some y =>
      if x == 0 then some 0
      else if (x * y) / x == y then some (x * y) else none
    | _, _ => none

/-! ## Code length -/

theorem compile_length_const (n : UInt64) : (compile (.const n)).length = 1 := rfl

theorem compile_length_add (a b : Expr) :
    (compile (.add a b)).length = (compile a).length + (compile b).length + 1 := by
  simp [compile, List.length_append, Nat.add_assoc]

theorem compile_length_sub (a b : Expr) :
    (compile (.sub a b)).length = (compile a).length + (compile b).length + 1 := by
  simp [compile, List.length_append, Nat.add_assoc]

theorem compile_length_mul (a b : Expr) :
    (compile (.mul a b)).length = (compile a).length + (compile b).length + 1 := by
  simp [compile, List.length_append, Nat.add_assoc]

theorem compile_length_pos (e : Expr) : 0 < (compile e).length := by
  induction e with
  | const n => simp only [compile, List.length_singleton]; decide
  | add a b iha ihb => rw [compile_length_add]; omega
  | sub a b iha ihb => rw [compile_length_sub]; omega
  | mul a b iha ihb => rw [compile_length_mul]; omega

/-! ## Small-step execution helpers -/

/-- Run exactly `k` instructions of `c`, stopping silently on `ret` or an abort. -/
def cRun (c : List Ins) : Nat → M → Option M
  | 0, m => some m
  | k + 1, m =>
    match step c m with
    | .yield m' => cRun c k m'
    | _ => none

theorem cRun_add {c : List Ins} :
    ∀ (k1 k2 : Nat) (m m1 m2 : M), cRun c k1 m = some m1 → cRun c k2 m1 = some m2 →
      cRun c (k1 + k2) m = some m2 := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 m m1 m2 h1 h2
    simp only [cRun, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | succ k ih =>
    intro k2 m m1 m2 h1 h2
    simp only [cRun] at h1
    cases hst : step c m with
    | yield m' =>
      rw [hst] at h1
      have h := ih k2 m' m1 m2 h1 h2
      rw [show k + 1 + k2 = (k + k2) + 1 by omega]
      simp only [cRun, hst]
      exact h
    | done _ => rw [hst] at h1; simp at h1
    | err _ => rw [hst] at h1; simp at h1

theorem cRun_one {c : List Ins} {m m' : M} (h : step c m = .yield m') :
    cRun c 1 m = some m' := by
  simp only [cRun, h]

theorem cRun_exec_ok {c : List Ins} :
    ∀ (k : Nat) (m m' m'' : M), cRun c k m = some m' → step c m' = .done m'' →
      ∀ F, k + 1 ≤ F → exec c F m = .ok m'' := by
  intro k
  induction k with
  | zero =>
    intro m m' m'' h hst F hF
    simp only [cRun, Option.some.injEq] at h
    subst h
    cases F with
    | zero => omega
    | succ F' =>
      simp only [exec, hst]
  | succ k ih =>
    intro m m' m'' h hst F hF
    simp only [cRun] at h
    cases hstep : step c m with
    | yield m1 =>
      rw [hstep] at h
      cases F with
      | zero => omega
      | succ F' =>
        simp only [exec, hstep]
        exact ih m1 m' m'' h hst F' (by omega)
    | done _ => rw [hstep] at h; simp at h
    | err _ => rw [hstep] at h; simp at h

/-- Execute `k` yielding steps from `m`, arriving at `m1`, then run `F` more steps:
the fuel splits as `k + F`. -/
theorem cRun_exec {c : List Ins} :
    ∀ (k : Nat) (m m1 : M) (F : Nat), cRun c k m = some m1 →
      exec c (k + F) m = exec c F m1 := by
  intro k
  induction k with
  | zero =>
    intro m m1 F h
    simp only [cRun, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    intro m m1 F h
    simp only [cRun] at h
    cases hst : step c m with
    | yield m' =>
      rw [hst] at h
      have hrec := ih m' m1 F h
      have hfuel : k + 1 + F = (k + F) + 1 := by omega
      rw [hfuel]
      simp only [exec, hst]
      exact hrec
    | done _ => rw [hst] at h; simp at h
    | err _ => rw [hst] at h; simp at h

/-- A genuine `.arithmeticOverflow` abort is stable under extra fuel (it is produced by a step,
not by fuel exhaustion, whose error code is `.moveAbort 0xf0001`). -/
theorem exec_err_mono_overflow {c : List Ins} :
    ∀ (F : Nat) (m : M), exec c F m = .err .arithmeticOverflow →
      ∀ d : Nat, exec c (F + d) m = .err .arithmeticOverflow := by
  intro F
  induction F with
  | zero =>
    intro m h
    simp [exec] at h
  | succ F ih =>
    intro m h d
    cases hst : step c m with
    | yield m1 =>
      simp only [exec, hst] at h
      have hrec := ih m1 h d
      have hfuel : F + 1 + d = (F + d) + 1 := by omega
      rw [hfuel]
      simp only [exec, hst]
      exact hrec
    | done m' =>
      simp only [exec, hst] at h
      cases h
    | err e =>
      simp only [exec, hst] at h
      injection h with he
      subst he
      rw [show F + 1 + d = (F + d) + 1 by omega]
      simp only [exec, hst]

/-! ## Step lemmas for the emitted instructions -/

theorem getElem?_append_self {pre : List Ins} {ins : Ins} {rest : List Ins} :
    (pre ++ ins :: rest)[pre.length]? = some ins := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem step_ldU64 {pre rest : List Ins} {n : UInt64} {m : M} (hpc : m.pc = pre.length) :
    step (pre ++ .ldU64 n :: rest) m =
      .yield { m with stack := .u64 n :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self]

theorem step_add {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .add :: rest) m =
      if a + b < a then .err .arithmeticOverflow
      else .yield { m with stack := .u64 (a + b) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_sub {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .sub :: rest) m =
      if a < b then .err .arithmeticOverflow
      else .yield { m with stack := .u64 (a - b) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_mul {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .mul :: rest) m =
      if a == 0 then .yield { m with stack := .u64 0 :: t, pc := m.pc + 1 }
      else if (a * b) / a == b then
        .yield { m with stack := .u64 (a * b) :: t, pc := m.pc + 1 }
      else .err .arithmeticOverflow := by
  simp only [step, hpc, getElem?_append_self, hst]

/-! ## Soundness of the compiler -/

/-- Exact-effect property of a compiled expression: from any prefix and with any suffix, running
`(compile e).length` instructions leaves the prefix and the original stack intact and pushes the
evaluated value on top. -/
def Sound (e : Expr) : Prop :=
  ∀ (v : UInt64), eval e = some v →
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      cRun (pre ++ compile e ++ rest) (compile e).length m =
        some { m with pc := pre.length + (compile e).length, stack := .u64 v :: m.stack }

/-- Exact-abort property of a compiled expression whose evaluation overflows: one `exec` call
with `(compile e).length + 1` fuel reports `.arithmeticOverflow`, with any prefix/suffix. -/
def Overflows (e : Expr) : Prop :=
  eval e = none →
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ compile e ++ rest) ((compile e).length + 1) m = .err .arithmeticOverflow

theorem append_binop_code (pre : List Ins) (a b : Expr) (ins : Ins) (rest : List Ins) :
    pre ++ (compile a ++ compile b ++ [ins]) ++ rest =
      pre ++ compile a ++ compile b ++ (ins :: rest) := by
  simp only [List.append_assoc, List.singleton_append]

theorem append_binop_step (pre : List Ins) (a b : Expr) (ins : Ins) (rest : List Ins) :
    (pre ++ compile a ++ compile b) ++ (ins :: rest) =
      pre ++ compile a ++ compile b ++ (ins :: rest) := by
  simp only [List.append_assoc]

/-- Generic binary-operation soundness in the value case. -/
theorem binop_sound_ok {a b e : Expr} {ins : Ins} {x y v : UInt64}
    (ha : Sound a) (hb : Sound b)
    (heva : eval a = some x) (hevb : eval b = some y)
    (hcompile : compile e = compile a ++ compile b ++ [ins])
    (hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
      step (pre ++ ins :: rest) m =
        .yield { m with stack := .u64 v :: t, pc := m.pc + 1 })
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    cRun (pre ++ compile e ++ rest) (compile e).length m =
      some { m with pc := pre.length + (compile e).length, stack := .u64 v :: m.stack } := by
  let m1 : M := { m with pc := pre.length + (compile a).length, stack := .u64 x :: m.stack }
  have hpc1 : m1.pc = (pre ++ compile a).length := by
    simp [m1, List.length_append]
  have ha' : cRun (pre ++ compile a ++ compile b ++ (ins :: rest)) (compile a).length m = some m1 := by
    have h := ha x heva pre (compile b ++ ins :: rest) m hpc
    simpa [m1] using h
  let m2 : M := { m1 with pc := (pre ++ compile a).length + (compile b).length,
                           stack := .u64 y :: m1.stack }
  have hb' : cRun (pre ++ compile a ++ compile b ++ (ins :: rest)) (compile b).length m1 = some m2 := by
    have h := hb y hevb (pre ++ compile a) (ins :: rest) m1 hpc1
    rw [List.append_assoc] at h
    simpa [m2] using h
  have hrun : cRun (pre ++ compile a ++ compile b ++ (ins :: rest))
      ((compile a).length + (compile b).length) m = some m2 :=
    cRun_add (compile a).length (compile b).length m m1 m2 ha' hb'
  have hm2pc : m2.pc = (pre ++ compile a ++ compile b).length := by
    simp [m2, List.length_append, Nat.add_assoc]
  have hm2st : m2.stack = .u64 y :: .u64 x :: m.stack := by
    simp [m2, m1]
  have hstep' := hstep (pre ++ compile a ++ compile b) rest m2 m.stack hm2pc hm2st
  have hstepCanon : step (pre ++ compile a ++ compile b ++ (ins :: rest)) m2 =
      .yield { m with pc := pre.length + ((compile a).length + (compile b).length + 1),
                      stack := .u64 v :: m.stack } := by
    rw [← append_binop_step pre a b ins rest, hstep']
    congr 1
    simp [m2, m1, List.length_append, Nat.add_assoc]
  have hrunAll : cRun (pre ++ compile a ++ compile b ++ (ins :: rest))
      ((compile a).length + (compile b).length + 1) m =
        some { m with pc := pre.length + ((compile a).length + (compile b).length + 1),
                        stack := .u64 v :: m.stack } :=
    cRun_add ((compile a).length + (compile b).length) 1 m m2 _ hrun (cRun_one hstepCanon)
  have hlen : (compile e).length = (compile a).length + (compile b).length + 1 := by
    rw [hcompile]
    simp [List.length_append, Nat.add_assoc]
  have hgoalcode : pre ++ compile e ++ rest =
      pre ++ compile a ++ compile b ++ (ins :: rest) := by
    rw [hcompile]
    simp only [List.append_assoc, List.singleton_append]
  rw [hgoalcode, hlen]
  exact hrunAll

/-- Generic binary-operation soundness in the overflow case. -/
theorem binop_sound_none {a b e : Expr} {ins : Ins}
    (ha : Sound a) (hb : Sound b) (haN : Overflows a) (hbN : Overflows b)
    (hcompile : compile e = compile a ++ compile b ++ [ins])
    (hstepErr : ∀ (x y : UInt64), eval a = some x → eval b = some y → eval e = none →
      ∀ (pre rest : List Ins) (m : M) (t : List Operand),
        m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
        step (pre ++ ins :: rest) m = .err .arithmeticOverflow)
    (hev : eval e = none) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ compile e ++ rest) ((compile e).length + 1) m = .err .arithmeticOverflow := by
  intro pre rest m hpc
  have hlen : (compile e).length = (compile a).length + (compile b).length + 1 := by
    rw [hcompile]
    simp [List.length_append, Nat.add_assoc]
  have hgoalcode : pre ++ compile e ++ rest =
      pre ++ compile a ++ compile b ++ (ins :: rest) := by
    rw [hcompile]
    simp only [List.append_assoc, List.singleton_append]
  rw [hgoalcode, hlen]
  cases heva : eval a with
  | none =>
    have h := haN heva pre (compile b ++ ins :: rest) m hpc
    have hpad := exec_err_mono_overflow ((compile a).length + 1) m h ((compile b).length + 1)
    rw [show (compile a).length + (compile b).length + 1 + 1 =
        ((compile a).length + 1) + ((compile b).length + 1) by omega]
    simpa only [List.append_assoc] using hpad
  | some x =>
    cases hevb : eval b with
    | none =>
      let m1 : M := { m with pc := pre.length + (compile a).length, stack := .u64 x :: m.stack }
      have hpc1 : m1.pc = (pre ++ compile a).length := by
        simp [m1, List.length_append]
      have haRun : cRun (pre ++ compile a ++ compile b ++ (ins :: rest)) (compile a).length m = some m1 := by
        have h := ha x heva pre (compile b ++ ins :: rest) m hpc
        simpa [m1] using h
      have hbErr := hbN hevb (pre ++ compile a) (ins :: rest) m1 hpc1
      have hpad := exec_err_mono_overflow ((compile b).length + 1) m1 hbErr 1
      have hgoalFuel : (compile a).length + (compile b).length + 1 + 1 =
          (compile a).length + ((compile b).length + 1 + 1) := by omega
      rw [hgoalFuel]
      rw [cRun_exec (compile a).length m m1 ((compile b).length + 1 + 1) haRun]
      exact hpad
    | some y =>
      let m1 : M := { m with pc := pre.length + (compile a).length, stack := .u64 x :: m.stack }
      have hpc1 : m1.pc = (pre ++ compile a).length := by
        simp [m1, List.length_append]
      have haRun : cRun (pre ++ compile a ++ compile b ++ (ins :: rest)) (compile a).length m = some m1 := by
        have h := ha x heva pre (compile b ++ ins :: rest) m hpc
        simpa [m1] using h
      let m2 : M := { m1 with pc := (pre ++ compile a).length + (compile b).length,
                               stack := .u64 y :: m1.stack }
      have hbRun : cRun (pre ++ compile a ++ compile b ++ (ins :: rest)) (compile b).length m1 = some m2 := by
        have h := hb y hevb (pre ++ compile a) (ins :: rest) m1 hpc1
        rw [List.append_assoc] at h
        simpa [m2] using h
      have hrun : cRun (pre ++ compile a ++ compile b ++ (ins :: rest))
          ((compile a).length + (compile b).length) m = some m2 :=
        cRun_add (compile a).length (compile b).length m m1 m2 haRun hbRun
      have hm2pc : m2.pc = (pre ++ compile a ++ compile b).length := by
        simp [m2, List.length_append, Nat.add_assoc]
      have hm2st : m2.stack = .u64 y :: .u64 x :: m.stack := by
        simp [m2, m1]
      have hstep := hstepErr x y heva hevb hev (pre ++ compile a ++ compile b) rest m2 m.stack hm2pc hm2st
      have hstepCanon : step (pre ++ compile a ++ compile b ++ (ins :: rest)) m2 =
          .err .arithmeticOverflow := by
        rw [← append_binop_step pre a b ins rest]
        exact hstep
      have herr2 : exec (pre ++ compile a ++ compile b ++ (ins :: rest)) 2 m2 =
          .err .arithmeticOverflow := by
        simp only [exec, hstepCanon]
      have hcomb := cRun_exec ((compile a).length + (compile b).length) m m2 2 hrun
      rw [show (compile a).length + (compile b).length + 1 + 1 =
          ((compile a).length + (compile b).length) + 2 by omega]
      rw [hcomb]
      exact herr2

theorem compile_verified (e : Expr) : Sound e ∧ Overflows e := by
  induction e with
  | const n =>
    constructor
    · intro v hev pre rest m hpc
      have hv : v = n := by
        have h := hev
        simp only [eval] at h
        injection h with h'
        exact h'.symm
      rw [show v = n from hv]
      have hstep := step_ldU64 (pre := pre) (rest := rest) (n := n) (m := m) hpc
      have hrun := cRun_one hstep
      simpa [compile, hpc, List.singleton_append] using hrun
    · intro hev pre rest m hpc
      simp [eval] at hev
  | add a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases heva : eval a with
      | none => simp [eval, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [eval, heva, hevb] at hev
        | some y =>
          by_cases hov : x + y < x
          · simp [eval, heva, hevb, hov] at hev
          · have hv : v = x + y := by
              have h := hev
              simp only [eval, heva, hevb, hov, ite_false] at h
              injection h with h'
              exact h'.symm
            have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
                step (pre ++ .add :: rest) m =
                  .yield { m with stack := .u64 v :: t, pc := m.pc + 1 } := by
              intro pre rest m t hpc hst
              rw [step_add hpc hst]
              simp [hov, hv]
            exact binop_sound_ok (a := a) (b := b) (e := .add a b) (ins := .add)
              (x := x) (y := y) (v := v) iha.1 ihb.1 heva hevb rfl hstep pre rest m hpc
    · have hstepErr : ∀ (x y : UInt64), eval a = some x → eval b = some y → eval (.add a b) = none →
          ∀ (pre rest : List Ins) (m : M) (t : List Operand),
            m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
            step (pre ++ .add :: rest) m = .err .arithmeticOverflow := by
        intro x y heva hevb hnone pre rest m t hpc hst
        have hov : x + y < x := by
          by_cases h : x + y < x
          · exact h
          · have h' := hnone
            simp [eval, heva, hevb, h] at h'
        rw [step_add hpc hst]
        simp [hov]
      exact binop_sound_none (a := a) (b := b) (e := .add a b) (ins := .add)
        iha.1 ihb.1 iha.2 ihb.2 rfl hstepErr
  | sub a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases heva : eval a with
      | none => simp [eval, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [eval, heva, hevb] at hev
        | some y =>
          by_cases hlt : x < y
          · simp [eval, heva, hevb, hlt] at hev
          · have hv : v = x - y := by
              have h := hev
              simp only [eval, heva, hevb, hlt, ite_false] at h
              injection h with h'
              exact h'.symm
            have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
                step (pre ++ .sub :: rest) m =
                  .yield { m with stack := .u64 v :: t, pc := m.pc + 1 } := by
              intro pre rest m t hpc hst
              rw [step_sub hpc hst]
              simp [hlt, hv]
            exact binop_sound_ok (a := a) (b := b) (e := .sub a b) (ins := .sub)
              (x := x) (y := y) (v := v) iha.1 ihb.1 heva hevb rfl hstep pre rest m hpc
    · have hstepErr : ∀ (x y : UInt64), eval a = some x → eval b = some y → eval (.sub a b) = none →
          ∀ (pre rest : List Ins) (m : M) (t : List Operand),
            m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
            step (pre ++ .sub :: rest) m = .err .arithmeticOverflow := by
        intro x y heva hevb hnone pre rest m t hpc hst
        have hlt : x < y := by
          by_cases h : x < y
          · exact h
          · have h' := hnone
            simp [eval, heva, hevb, h] at h'
        rw [step_sub hpc hst]
        simp [hlt]
      exact binop_sound_none (a := a) (b := b) (e := .sub a b) (ins := .sub)
        iha.1 ihb.1 iha.2 ihb.2 rfl hstepErr
  | mul a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases heva : eval a with
      | none => simp [eval, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [eval, heva, hevb] at hev
        | some y =>
          cases hx0 : (x == 0) with
          | true =>
            have hv : v = 0 := by
              have h := hev
              simp only [eval, heva, hevb, hx0, ite_true] at h
              injection h with h'
              exact h'.symm
            have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
                step (pre ++ .mul :: rest) m =
                  .yield { m with stack := .u64 v :: t, pc := m.pc + 1 } := by
              intro pre rest m t hpc hst
              rw [step_mul hpc hst]
              simp [hx0, hv]
            exact binop_sound_ok (a := a) (b := b) (e := .mul a b) (ins := .mul)
              (x := x) (y := y) (v := v) iha.1 ihb.1 heva hevb rfl hstep pre rest m hpc
          | false =>
            cases hq : ((x * y) / x == y) with
            | true =>
              have hv : v = x * y := by
                have h := hev
                simp only [eval, heva, hevb, hx0, hq, ite_true] at h
                injection h with h'
                exact h'.symm
              have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
                  step (pre ++ .mul :: rest) m =
                    .yield { m with stack := .u64 v :: t, pc := m.pc + 1 } := by
                intro pre rest m t hpc hst
                rw [step_mul hpc hst]
                simp [hx0, hq, hv]
              exact binop_sound_ok (a := a) (b := b) (e := .mul a b) (ins := .mul)
                (x := x) (y := y) (v := v) iha.1 ihb.1 heva hevb rfl hstep pre rest m hpc
            | false =>
              simp [eval, heva, hevb, hx0, hq] at hev
    · have hstepErr : ∀ (x y : UInt64), eval a = some x → eval b = some y → eval (.mul a b) = none →
          ∀ (pre rest : List Ins) (m : M) (t : List Operand),
            m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
            step (pre ++ .mul :: rest) m = .err .arithmeticOverflow := by
        intro x y heva hevb hnone pre rest m t hpc hst
        have hx0 : (x == 0) = false := by
          cases hx : (x == 0) with
          | true =>
            have h' := hnone
            simp [eval, heva, hevb, hx] at h'
          | false => rfl
        have hq : ((x * y) / x == y) = false := by
          cases hqx : ((x * y) / x == y) with
          | true =>
            have h' := hnone
            simp [eval, heva, hevb, hx0, hqx] at h'
          | false => rfl
        rw [step_mul hpc hst]
        simp [hx0, hq]
      exact binop_sound_none (a := a) (b := b) (e := .mul a b) (ins := .mul)
        iha.1 ihb.1 iha.2 ihb.2 rfl hstepErr

/-- Soundness in the value case: the compiled code pushes exactly the checked value. -/
theorem compile_sound_ok (e : Expr) : Sound e := (compile_verified e).1

/-- Soundness in the overflow case: the compiled code aborts `.arithmeticOverflow`. -/
theorem compile_sound_overflow (e : Expr) : Overflows e := (compile_verified e).2

/-- Combined statement matching `eval` directly. -/
theorem compile_sound (e : Expr) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      match eval e with
      | some v =>
        cRun (pre ++ compile e ++ rest) (compile e).length m =
          some { m with pc := pre.length + (compile e).length, stack := .u64 v :: m.stack }
      | none =>
        exec (pre ++ compile e ++ rest) ((compile e).length + 1) m = .err .arithmeticOverflow := by
  intro pre rest m hpc
  cases h : eval e with
  | none => exact compile_sound_overflow e h pre rest m hpc
  | some v => exact compile_sound_ok e v h pre rest m hpc

/-- `exec` corollary: with a `ret` as the first instruction of the suffix, one `exec` call with
`(compile e).length + 1` fuel returns the final state with the value on top of the stack. -/
theorem compile_sound_exec_ok (e : Expr) (v : UInt64) (hev : eval e = some v)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    exec (pre ++ compile e ++ .ret :: rest) ((compile e).length + 1) m =
      .ok { m with pc := pre.length + (compile e).length, stack := .u64 v :: m.stack } := by
  have hrun := compile_sound_ok e v hev pre (.ret :: rest) m hpc
  -- the state after the compiled expression sits on the `ret`
  let m' : M := { m with pc := pre.length + (compile e).length, stack := .u64 v :: m.stack }
  have hm'pc : m'.pc = (pre ++ compile e).length := by
    simp [m', List.length_append]
  have hget : (pre ++ compile e ++ .ret :: rest)[m'.pc]? = some .ret := by
    rw [hm'pc]
    exact getElem?_append_self
  have hstep : step (pre ++ compile e ++ .ret :: rest) m' = .done m' := by
    simp only [step, hget]
  have hok := cRun_exec_ok (compile e).length m m' m' hrun hstep ((compile e).length + 1) (by omega)
  simpa [m'] using hok

/-- `exec` corollary for the overflow case with the same instruction sequence. -/
theorem compile_sound_exec_overflow (e : Expr) (hev : eval e = none)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    exec (pre ++ compile e ++ .ret :: rest) ((compile e).length + 1) m =
      .err .arithmeticOverflow := by
  exact compile_sound_overflow e hev pre (.ret :: rest) m hpc

/-! ## Concrete checks -/

/-- `2 + 3` compiles to `ldU64 2; ldU64 3; add`. -/
theorem compile_add_2_3 :
    compile (.add (.const 2) (.const 3)) = [.ldU64 2, .ldU64 3, .add] := rfl

/-- `2 + 3` evaluates to `5`. -/
theorem eval_add_2_3 : eval (.add (.const 2) (.const 3)) = some 5 := rfl

/-- Running the compiled program with a trailing `ret` returns the state with `5` on the stack. -/
theorem exec_add_2_3 :
    exec (compile (.add (.const 2) (.const 3)) ++ [.ret]) 4 (callFn []) =
      .ok { (callFn []) with pc := 3, stack := [.u64 5] } := by
  simpa [compile, eval, callFn] using
    compile_sound_exec_ok (.add (.const 2) (.const 3)) 5 rfl [] [] (callFn []) rfl

/-- `mul` overflow: `2^32 * 2^32` does not fit in `u64`. -/
theorem eval_mul_overflow : eval (.mul (.const 4294967296) (.const 4294967296)) = none := rfl

/-- The compiled overflowing multiplication aborts `.arithmeticOverflow`. -/
theorem exec_mul_overflow :
    exec (compile (.mul (.const 4294967296) (.const 4294967296)) ++ [.ret]) 4 (callFn []) =
      .err .arithmeticOverflow := by
  simpa [compile, eval] using
    compile_sound_exec_overflow (.mul (.const 4294967296) (.const 4294967296)) rfl [] [] (callFn []) rfl

/-- `add` overflow: `u64::MAX + 1`. -/
theorem eval_add_overflow :
    eval (.add (.const 18446744073709551615) (.const 1)) = none := rfl

/-- `sub` overflow: `1 - 2`. -/
theorem eval_sub_overflow : eval (.sub (.const 1) (.const 2)) = none := rfl

end Spec
