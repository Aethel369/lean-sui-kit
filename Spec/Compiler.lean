import Spec.MoveVM

/-!
# A verified expression compiler to `Spec.Ins`

A small source language of `u64` constants and checked binary arithmetic, compiled to the
`Spec.Ins` stack fragment (`ldU64`, `add`, `sub`, `mul`) and proved sound against `Spec.exec`.

* `Expr` / `eval` use the same checked `UInt64` operations as the Move VM instructions:
  `add` overflows when `a + b < a`, `sub` when `a < b`, `div` aborts when the divisor is `0`,
  and `mul` when `a ≠ 0` and `(a * b) / a ≠ b` (the `a = 0` short-circuit yields `0`).
* `BExpr` / `compileB` / `evalB` add typed boolean/comparison expressions over `Expr`
  (`lt`, `le`, `gt`, `ge`, `eq`, boolean `beq`, `not`, `tt`, `ff`), compiled branch-free to
  `lt`/`le`/`gt`/`ge`/`eq`/`not`/`ldTrue`/`ldFalse` with exact length and abort behaviour.
* `CExpr` / `compileC base` / `evalC` add conditionals `ite (c : BExpr) (t e : CExpr)` over the
  two fragments, compiled with absolute `brFalse`/`branch` targets and proved path-sensitively
  (`CSound`): `some v` follows a path of `k ≤ sizeC x` steps to `base + sizeC x` with `v` on
  top; `none` aborts `.arithmeticOverflow` within `sizeC x + 1` fuel. `base` is the absolute
  offset of the expression (so `pre.length` when a prefix `pre` is present).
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
  /-- Checked `u64` division (`Spec.exec` aborts `.arithmeticOverflow` on a zero divisor). -/
  | div (a b : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- Postfix compilation to the `Spec.Ins` arithmetic stack fragment. -/
def compile : Expr → List Ins
  | .const n => [.ldU64 n]
  | .add a b => compile a ++ compile b ++ [.add]
  | .sub a b => compile a ++ compile b ++ [.sub]
  | .mul a b => compile a ++ compile b ++ [.mul]
  | .div a b => compile a ++ compile b ++ [.div]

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
  | .div a b =>
    match eval a, eval b with
    | some x, some y => if y = 0 then none else some (x / y)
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

theorem compile_length_div (a b : Expr) :
    (compile (.div a b)).length = (compile a).length + (compile b).length + 1 := by
  simp [compile, List.length_append, Nat.add_assoc]

theorem compile_length_pos (e : Expr) : 0 < (compile e).length := by
  induction e with
  | const n => simp only [compile, List.length_singleton]; decide
  | add a b iha ihb => rw [compile_length_add]; omega
  | sub a b iha ihb => rw [compile_length_sub]; omega
  | mul a b iha ihb => rw [compile_length_mul]; omega
  | div a b iha ihb => rw [compile_length_div]; omega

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

theorem step_div {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .div :: rest) m =
      if b = 0 then .err .arithmeticOverflow
      else .yield { m with stack := .u64 (a / b) :: t, pc := m.pc + 1 } := by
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
  | div a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases heva : eval a with
      | none => simp [eval, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [eval, heva, hevb] at hev
        | some y =>
          by_cases hy : y = 0
          · simp [eval, heva, hevb, hy] at hev
          · have hv : v = x / y := by
              have h := hev
              simp only [eval, heva, hevb, hy, ite_false] at h
              injection h with h'
              exact h'.symm
            have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
                step (pre ++ .div :: rest) m =
                  .yield { m with stack := .u64 v :: t, pc := m.pc + 1 } := by
              intro pre rest m t hpc hst
              rw [step_div hpc hst]
              simp [hy, hv]
            exact binop_sound_ok (a := a) (b := b) (e := .div a b) (ins := .div)
              (x := x) (y := y) (v := v) iha.1 ihb.1 heva hevb rfl hstep pre rest m hpc
    · have hstepErr : ∀ (x y : UInt64), eval a = some x → eval b = some y → eval (.div a b) = none →
          ∀ (pre rest : List Ins) (m : M) (t : List Operand),
            m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
            step (pre ++ .div :: rest) m = .err .arithmeticOverflow := by
        intro x y heva hevb hnone pre rest m t hpc hst
        have hy0 : y = 0 := by
          by_cases h : y = 0
          · exact h
          · have h' := hnone
            simp [eval, heva, hevb, h] at h'
        rw [step_div hpc hst]
        simp [hy0]
      exact binop_sound_none (a := a) (b := b) (e := .div a b) (ins := .div)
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

/-! ## Boolean and comparison expressions

A separate (typed) boolean source language over `Expr` operands. Every `BExpr` compiles to a
branch-free `List Ins` fragment (`lt`/`le`/`gt`/`ge`/`eq`/`not`/`ldTrue`/`ldFalse`) that pushes
one `.bool` operand, with exact length and exact `.arithmeticOverflow` behaviour inherited from
the operand expressions. -/

/-- Boolean/comparison source expressions over `u64` `Expr` operands. -/
inductive BExpr where
  | tt
  | ff
  | lt (a b : Expr)
  | le (a b : Expr)
  | gt (a b : Expr)
  | ge (a b : Expr)
  | eq (a b : Expr)
  | beq (a b : BExpr)
  | not (c : BExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Branch-free postfix compilation of boolean expressions. -/
def compileB : BExpr → List Ins
  | .tt => [.ldTrue]
  | .ff => [.ldFalse]
  | .lt a b => compile a ++ compile b ++ [.lt]
  | .le a b => compile a ++ compile b ++ [.le]
  | .gt a b => compile a ++ compile b ++ [.gt]
  | .ge a b => compile a ++ compile b ++ [.ge]
  | .eq a b => compile a ++ compile b ++ [.eq]
  | .beq a b => compileB a ++ compileB b ++ [.eq]
  | .not c => compileB c ++ [.not]

/-- Evaluation of boolean expressions matching the machine instructions; `none` exactly when a
subexpression aborts `.arithmeticOverflow`. -/
def evalB : BExpr → Option Bool
  | .tt => some true
  | .ff => some false
  | .lt a b =>
    match eval a, eval b with
    | some x, some y => some (decide (x < y))
    | _, _ => none
  | .le a b =>
    match eval a, eval b with
    | some x, some y => some (decide (x ≤ y))
    | _, _ => none
  | .gt a b =>
    match eval a, eval b with
    | some x, some y => some (decide (y < x))
    | _, _ => none
  | .ge a b =>
    match eval a, eval b with
    | some x, some y => some (decide (y ≤ x))
    | _, _ => none
  | .eq a b =>
    match eval a, eval b with
    | some x, some y => some (x == y)
    | _, _ => none
  | .beq a b =>
    match evalB a, evalB b with
    | some x, some y => some (x == y)
    | _, _ => none
  | .not c =>
    match evalB c with
    | some x => some (!x)
    | none => none

theorem step_ldTrue {pre rest : List Ins} {m : M} (hpc : m.pc = pre.length) :
    step (pre ++ .ldTrue :: rest) m =
      .yield { m with stack := .bool true :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self]

theorem step_ldFalse {pre rest : List Ins} {m : M} (hpc : m.pc = pre.length) :
    step (pre ++ .ldFalse :: rest) m =
      .yield { m with stack := .bool false :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self]

theorem step_lt {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .lt :: rest) m =
      .yield { m with stack := .bool (decide (a < b)) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_le {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .le :: rest) m =
      .yield { m with stack := .bool (decide (a ≤ b)) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_gt {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .gt :: rest) m =
      .yield { m with stack := .bool (decide (b < a)) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_ge {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .ge :: rest) m =
      .yield { m with stack := .bool (decide (b ≤ a)) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_eq {pre rest : List Ins} {a b : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 b :: .u64 a :: t) :
    step (pre ++ .eq :: rest) m =
      .yield { m with stack := .bool (a == b) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_eq_bool {pre rest : List Ins} {x y : Bool} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .bool y :: .bool x :: t) :
    step (pre ++ .eq :: rest) m =
      .yield { m with stack := .bool (x == y) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_not {pre rest : List Ins} {x : Bool} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .bool x :: t) :
    step (pre ++ .not :: rest) m =
      .yield { m with stack := .bool (!x) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_brFalse {pre rest : List Ins} {target : Nat} {x : Bool} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .bool x :: t) :
    step (pre ++ .brFalse target :: rest) m =
      .yield { m with stack := t, pc := (if x then m.pc + 1 else target) } := by
  simp only [step, hpc, getElem?_append_self, hst]
  cases x with
  | false => simp
  | true => simp

theorem step_branch {pre rest : List Ins} {target : Nat} {m : M}
    (hpc : m.pc = pre.length) :
    step (pre ++ .branch target :: rest) m = .yield { m with pc := target } := by
  simp only [step, hpc, getElem?_append_self]

/-! ### Generic code-fragment composition lemmas -/

/-- Exact-effect predicate for a compiled fragment: either it pushes exactly the given operand at
its described end pc, or it aborts `.arithmeticOverflow` with one more than its length in fuel. -/
def CodeSound (code : List Ins) : Option Operand → Prop
  | some o =>
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      cRun (pre ++ code ++ rest) code.length m =
        some { m with pc := pre.length + code.length, stack := o :: m.stack }
  | none =>
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ code ++ rest) (code.length + 1) m = .err .arithmeticOverflow

theorem codeSound_of_sound {e : Expr} {v : UInt64} (h : Sound e) (hev : eval e = some v) :
    CodeSound (compile e) (some (.u64 v)) := by
  intro pre rest m hpc
  exact h v hev pre rest m hpc

theorem codeSound_none_of_overflows {e : Expr} (h : Overflows e) (hev : eval e = none) :
    CodeSound (compile e) none := by
  intro pre rest m hpc
  exact h hev pre rest m hpc

theorem append_triple_step (pre ca cb : List Ins) (ins : Ins) (rest : List Ins) :
    (pre ++ ca ++ cb) ++ (ins :: rest) = pre ++ ca ++ cb ++ (ins :: rest) := by
  simp only [List.append_assoc]

theorem compose_two_sound_ok {ca cb : List Ins} {ins : Ins} {oa ob res : Operand}
    (ha : CodeSound ca (some oa)) (hb : CodeSound cb (some ob))
    (hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
      m.pc = pre.length → m.stack = ob :: oa :: t →
      step (pre ++ ins :: rest) m =
        .yield { m with stack := res :: t, pc := m.pc + 1 })
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    cRun (pre ++ (ca ++ cb ++ [ins]) ++ rest) (ca ++ cb ++ [ins]).length m =
      some { m with pc := pre.length + (ca ++ cb ++ [ins]).length, stack := res :: m.stack } := by
  let m1 : M := { m with pc := pre.length + ca.length, stack := oa :: m.stack }
  have hpc1 : m1.pc = (pre ++ ca).length := by
    simp [m1, List.length_append]
  have ha' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) ca.length m = some m1 := by
    have h := ha pre (cb ++ ins :: rest) m hpc
    simpa [m1] using h
  let m2 : M := { m1 with pc := (pre ++ ca).length + cb.length, stack := ob :: m1.stack }
  have hb' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) cb.length m1 = some m2 := by
    have h := hb (pre ++ ca) (ins :: rest) m1 hpc1
    rw [List.append_assoc] at h
    simpa [m2] using h
  have hrun : cRun (pre ++ ca ++ cb ++ (ins :: rest))
      (ca.length + cb.length) m = some m2 :=
    cRun_add ca.length cb.length m m1 m2 ha' hb'
  have hm2pc : m2.pc = (pre ++ ca ++ cb).length := by
    simp [m2, List.length_append, Nat.add_assoc]
  have hm2st : m2.stack = ob :: oa :: m.stack := by
    simp [m2, m1]
  have hstep' := hstep (pre ++ ca ++ cb) rest m2 m.stack hm2pc hm2st
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ cb ++ (ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hstepCanon : step (pre ++ ca ++ cb ++ (ins :: rest)) m2 =
      .yield { m with pc := pre.length + (ca.length + cb.length + 1),
                      stack := res :: m.stack } := by
    rw [← append_triple_step pre ca cb ins rest, hstep']
    congr 1
    simp [m2, m1, List.length_append, Nat.add_assoc]
  have hrunAll : cRun (pre ++ (ca ++ cb ++ [ins]) ++ rest)
      (ca.length + cb.length + 1) m =
        some { m with pc := pre.length + (ca.length + cb.length + 1),
                        stack := res :: m.stack } := by
    rw [hcode]
    exact cRun_add (ca.length + cb.length) 1 m m2 _ hrun (cRun_one hstepCanon)
  have hlen : (ca ++ cb ++ [ins]).length = ca.length + cb.length + 1 := by
    simp [List.length_append, Nat.add_assoc]
  rw [hlen]
  exact hrunAll

theorem compose_two_left_none {ca cb : List Ins} {ins : Ins}
    (ha : CodeSound ca none) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ (ca ++ cb ++ [ins]) ++ rest) ((ca ++ cb ++ [ins]).length + 1) m =
        .err .arithmeticOverflow := by
  intro pre rest m hpc
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ (cb ++ ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  rw [hcode]
  have h := ha pre (cb ++ ins :: rest) m hpc
  have hpad := exec_err_mono_overflow (ca.length + 1) m h (cb.length + 1)
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = ca.length + 1 + (cb.length + 1) := by
    simp [List.length_append]
    omega
  rw [hfuel]
  exact hpad

theorem compose_two_right_none {ca cb : List Ins} {ins : Ins} {oa : Operand}
    (ha : CodeSound ca (some oa)) (hb : CodeSound cb none) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ (ca ++ cb ++ [ins]) ++ rest) ((ca ++ cb ++ [ins]).length + 1) m =
        .err .arithmeticOverflow := by
  intro pre rest m hpc
  let m1 : M := { m with pc := pre.length + ca.length, stack := oa :: m.stack }
  have hpc1 : m1.pc = (pre ++ ca).length := by
    simp [m1, List.length_append]
  have haRun : cRun (pre ++ ca ++ (cb ++ ins :: rest)) ca.length m = some m1 := by
    have h := ha pre (cb ++ ins :: rest) m hpc
    simpa [m1] using h
  have hbErr := hb (pre ++ ca) (ins :: rest) m1 hpc1
  have hpad := exec_err_mono_overflow (cb.length + 1) m1 hbErr 1
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ (cb ++ ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = ca.length + (cb.length + 1 + 1) := by
    simp [List.length_append]
    omega
  rw [hcode, hfuel, cRun_exec ca.length m m1 (cb.length + 1 + 1) haRun]
  simpa only [List.append_assoc] using hpad

theorem compose_two_step_abort {ca cb : List Ins} {ins : Ins} {oa ob : Operand}
    (ha : CodeSound ca (some oa)) (hb : CodeSound cb (some ob))
    (hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
      m.pc = pre.length → m.stack = ob :: oa :: t →
      step (pre ++ ins :: rest) m = .err .arithmeticOverflow) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ (ca ++ cb ++ [ins]) ++ rest) ((ca ++ cb ++ [ins]).length + 1) m =
        .err .arithmeticOverflow := by
  intro pre rest m hpc
  let m1 : M := { m with pc := pre.length + ca.length, stack := oa :: m.stack }
  have hpc1 : m1.pc = (pre ++ ca).length := by
    simp [m1, List.length_append]
  have ha' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) ca.length m = some m1 := by
    have h := ha pre (cb ++ ins :: rest) m hpc
    simpa [m1] using h
  let m2 : M := { m1 with pc := (pre ++ ca).length + cb.length, stack := ob :: m1.stack }
  have hb' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) cb.length m1 = some m2 := by
    have h := hb (pre ++ ca) (ins :: rest) m1 hpc1
    rw [List.append_assoc] at h
    simpa [m2] using h
  have hrun : cRun (pre ++ ca ++ cb ++ (ins :: rest))
      (ca.length + cb.length) m = some m2 :=
    cRun_add ca.length cb.length m m1 m2 ha' hb'
  have hm2pc : m2.pc = (pre ++ ca ++ cb).length := by
    simp [m2, List.length_append, Nat.add_assoc]
  have hm2st : m2.stack = ob :: oa :: m.stack := by
    simp [m2, m1]
  have hstep' := hstep (pre ++ ca ++ cb) rest m2 m.stack hm2pc hm2st
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ cb ++ (ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hstepCanon : step (pre ++ ca ++ cb ++ (ins :: rest)) m2 =
      .err .arithmeticOverflow := by
    rw [← append_triple_step pre ca cb ins rest]
    exact hstep'
  have herr2 : exec (pre ++ ca ++ cb ++ (ins :: rest)) 2 m2 =
      .err .arithmeticOverflow := by
    simp only [exec, hstepCanon]
  have hcomb := cRun_exec (ca.length + cb.length) m m2 2 hrun
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = (ca.length + cb.length) + 2 := by
    simp [List.length_append]
    omega
  rw [hcode, hfuel, hcomb]
  exact herr2

theorem compose_unary_sound_ok {c : List Ins} {ins : Ins} {oc res : Operand}
    (h : CodeSound c (some oc))
    (hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
      m.pc = pre.length → m.stack = oc :: t →
      step (pre ++ ins :: rest) m =
        .yield { m with stack := res :: t, pc := m.pc + 1 })
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    cRun (pre ++ (c ++ [ins]) ++ rest) (c ++ [ins]).length m =
      some { m with pc := pre.length + (c ++ [ins]).length, stack := res :: m.stack } := by
  let m1 : M := { m with pc := pre.length + c.length, stack := oc :: m.stack }
  have hpc1 : m1.pc = (pre ++ c).length := by
    simp [m1, List.length_append]
  have hr : cRun (pre ++ c ++ (ins :: rest)) c.length m = some m1 := by
    have h' := h pre (ins :: rest) m hpc
    simpa [m1] using h'
  have hst1 : m1.stack = oc :: m.stack := by simp [m1]
  have hstep' := hstep (pre ++ c) rest m1 m.stack hpc1 hst1
  have hcode : pre ++ (c ++ [ins]) ++ rest = pre ++ c ++ (ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hstepCanon : step (pre ++ c ++ (ins :: rest)) m1 =
      .yield { m with pc := pre.length + (c.length + 1), stack := res :: m.stack } := by
    change step ((pre ++ c) ++ (ins :: rest)) m1 = _
    rw [hstep']
    congr 1
  have hrun := cRun_add c.length 1 m m1 _ hr (cRun_one hstepCanon)
  have hlen : (c ++ [ins]).length = c.length + 1 := by simp
  rw [hcode, hlen]
  exact hrun

theorem compose_unary_none {c : List Ins} {ins : Ins}
    (h : CodeSound c none) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ (c ++ [ins]) ++ rest) ((c ++ [ins]).length + 1) m =
        .err .arithmeticOverflow := by
  intro pre rest m hpc
  have hcode : pre ++ (c ++ [ins]) ++ rest = pre ++ c ++ (ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  rw [hcode]
  have h' := h pre (ins :: rest) m hpc
  have hpad := exec_err_mono_overflow (c.length + 1) m h' 1
  have hfuel : (c ++ [ins]).length + 1 = c.length + 1 + 1 := by simp
  rw [hfuel]
  exact hpad

/-- Exact-effect property for a compiled boolean expression. -/
def BSound (c : BExpr) : Prop :=
  ∀ (b : Bool), evalB c = some b →
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      cRun (pre ++ compileB c ++ rest) (compileB c).length m =
        some { m with pc := pre.length + (compileB c).length, stack := .bool b :: m.stack }

/-- Overflow/abort property for a compiled boolean expression. -/
def BOverflows (c : BExpr) : Prop :=
  evalB c = none →
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ compileB c ++ rest) ((compileB c).length + 1) m =
        .err .arithmeticOverflow

theorem codeSound_of_bsound {c : BExpr} {b : Bool} (h : BSound c) (hev : evalB c = some b) :
    CodeSound (compileB c) (some (.bool b)) := by
  intro pre rest m hpc
  exact h b hev pre rest m hpc

theorem codeSound_none_of_boverflows {c : BExpr} (h : BOverflows c) (hev : evalB c = none) :
    CodeSound (compileB c) none := by
  intro pre rest m hpc
  exact h hev pre rest m hpc

theorem bcompare_overflow {a b : Expr} {ins : Ins}
    (ha : Sound a) (_hb : Sound b) (haN : Overflows a) (hbN : Overflows b)
    (hnone : eval a = none ∨ eval b = none) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      exec (pre ++ (compile a ++ compile b ++ [ins]) ++ rest)
        ((compile a ++ compile b ++ [ins]).length + 1) m = .err .arithmeticOverflow := by
  intro pre rest m hpc
  rcases hnone with heva | hvb
  · exact compose_two_left_none (ca := compile a) (cb := compile b) (ins := ins)
      (codeSound_none_of_overflows haN heva) pre rest m hpc
  · cases heva : eval a with
    | none =>
      exact compose_two_left_none (ca := compile a) (cb := compile b) (ins := ins)
        (codeSound_none_of_overflows haN heva) pre rest m hpc
    | some x =>
      exact compose_two_right_none (ca := compile a) (cb := compile b) (ins := ins)
        (oa := .u64 x) (codeSound_of_sound ha heva) (codeSound_none_of_overflows hbN hvb)
        pre rest m hpc

theorem compileB_verified (c : BExpr) : BSound c ∧ BOverflows c := by
  induction c with
  | tt =>
    constructor
    · intro b hev pre rest m hpc
      have hb : b = true := by
        have h := hev
        simp only [evalB] at h
        injection h with h'
        exact h'.symm
      rw [hb]
      have hstep := step_ldTrue (pre := pre) (rest := rest) (m := m) hpc
      have hrun := cRun_one hstep
      simpa [compileB, List.singleton_append, hpc] using hrun
    · intro hev pre rest m hpc
      simp [evalB] at hev
  | ff =>
    constructor
    · intro b hev pre rest m hpc
      have hb : b = false := by
        have h := hev
        simp only [evalB] at h
        injection h with h'
        exact h'.symm
      rw [hb]
      have hstep := step_ldFalse (pre := pre) (rest := rest) (m := m) hpc
      have hrun := cRun_one hstep
      simpa [compileB, List.singleton_append, hpc] using hrun
    · intro hev pre rest m hpc
      simp [evalB] at hev
  | lt a b =>
    have iha : Sound a ∧ Overflows a := compile_verified a
    have ihb : Sound b ∧ Overflows b := compile_verified b
    constructor
    · intro bv hev pre rest m hpc
      cases heva : eval a with
      | none => simp [evalB, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [evalB, heva, hevb] at hev
        | some y =>
          have hbv : bv = decide (x < y) := by
            have h := hev
            simp only [evalB, heva, hevb] at h
            injection h with h'
            exact h'.symm
          rw [hbv]
          have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
              m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
              step (pre ++ .lt :: rest) m =
                .yield { m with stack := .bool (decide (x < y)) :: t, pc := m.pc + 1 } := by
            intro pre rest m t hpc hst
            exact step_lt hpc hst
          have hok := compose_two_sound_ok (ca := compile a) (cb := compile b) (ins := .lt)
            (oa := .u64 x) (ob := .u64 y) (res := .bool (decide (x < y)))
            (codeSound_of_sound iha.1 heva) (codeSound_of_sound ihb.1 hevb) hstep pre rest m hpc
          simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hnone : eval a = none ∨ eval b = none := by
        cases heva : eval a with
        | none => exact Or.inl rfl
        | some x =>
          cases hevb : eval b with
          | none => exact Or.inr rfl
          | some y => simp [evalB, heva, hevb] at hev
      have herr := bcompare_overflow (a := a) (b := b) (ins := .lt)
        iha.1 ihb.1 iha.2 ihb.2 hnone pre rest m hpc
      simpa only [compileB] using herr
  | le a b =>
    have iha : Sound a ∧ Overflows a := compile_verified a
    have ihb : Sound b ∧ Overflows b := compile_verified b
    constructor
    · intro bv hev pre rest m hpc
      cases heva : eval a with
      | none => simp [evalB, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [evalB, heva, hevb] at hev
        | some y =>
          have hbv : bv = decide (x ≤ y) := by
            have h := hev
            simp only [evalB, heva, hevb] at h
            injection h with h'
            exact h'.symm
          rw [hbv]
          have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
              m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
              step (pre ++ .le :: rest) m =
                .yield { m with stack := .bool (decide (x ≤ y)) :: t, pc := m.pc + 1 } := by
            intro pre rest m t hpc hst
            exact step_le hpc hst
          have hok := compose_two_sound_ok (ca := compile a) (cb := compile b) (ins := .le)
            (oa := .u64 x) (ob := .u64 y) (res := .bool (decide (x ≤ y)))
            (codeSound_of_sound iha.1 heva) (codeSound_of_sound ihb.1 hevb) hstep pre rest m hpc
          simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hnone : eval a = none ∨ eval b = none := by
        cases heva : eval a with
        | none => exact Or.inl rfl
        | some x =>
          cases hevb : eval b with
          | none => exact Or.inr rfl
          | some y => simp [evalB, heva, hevb] at hev
      have herr := bcompare_overflow (a := a) (b := b) (ins := .le)
        iha.1 ihb.1 iha.2 ihb.2 hnone pre rest m hpc
      simpa only [compileB] using herr
  | gt a b =>
    have iha : Sound a ∧ Overflows a := compile_verified a
    have ihb : Sound b ∧ Overflows b := compile_verified b
    constructor
    · intro bv hev pre rest m hpc
      cases heva : eval a with
      | none => simp [evalB, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [evalB, heva, hevb] at hev
        | some y =>
          have hbv : bv = decide (y < x) := by
            have h := hev
            simp only [evalB, heva, hevb] at h
            injection h with h'
            exact h'.symm
          rw [hbv]
          have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
              m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
              step (pre ++ .gt :: rest) m =
                .yield { m with stack := .bool (decide (y < x)) :: t, pc := m.pc + 1 } := by
            intro pre rest m t hpc hst
            exact step_gt hpc hst
          have hok := compose_two_sound_ok (ca := compile a) (cb := compile b) (ins := .gt)
            (oa := .u64 x) (ob := .u64 y) (res := .bool (decide (y < x)))
            (codeSound_of_sound iha.1 heva) (codeSound_of_sound ihb.1 hevb) hstep pre rest m hpc
          simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hnone : eval a = none ∨ eval b = none := by
        cases heva : eval a with
        | none => exact Or.inl rfl
        | some x =>
          cases hevb : eval b with
          | none => exact Or.inr rfl
          | some y => simp [evalB, heva, hevb] at hev
      have herr := bcompare_overflow (a := a) (b := b) (ins := .gt)
        iha.1 ihb.1 iha.2 ihb.2 hnone pre rest m hpc
      simpa only [compileB] using herr
  | ge a b =>
    have iha : Sound a ∧ Overflows a := compile_verified a
    have ihb : Sound b ∧ Overflows b := compile_verified b
    constructor
    · intro bv hev pre rest m hpc
      cases heva : eval a with
      | none => simp [evalB, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [evalB, heva, hevb] at hev
        | some y =>
          have hbv : bv = decide (y ≤ x) := by
            have h := hev
            simp only [evalB, heva, hevb] at h
            injection h with h'
            exact h'.symm
          rw [hbv]
          have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
              m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
              step (pre ++ .ge :: rest) m =
                .yield { m with stack := .bool (decide (y ≤ x)) :: t, pc := m.pc + 1 } := by
            intro pre rest m t hpc hst
            exact step_ge hpc hst
          have hok := compose_two_sound_ok (ca := compile a) (cb := compile b) (ins := .ge)
            (oa := .u64 x) (ob := .u64 y) (res := .bool (decide (y ≤ x)))
            (codeSound_of_sound iha.1 heva) (codeSound_of_sound ihb.1 hevb) hstep pre rest m hpc
          simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hnone : eval a = none ∨ eval b = none := by
        cases heva : eval a with
        | none => exact Or.inl rfl
        | some x =>
          cases hevb : eval b with
          | none => exact Or.inr rfl
          | some y => simp [evalB, heva, hevb] at hev
      have herr := bcompare_overflow (a := a) (b := b) (ins := .ge)
        iha.1 ihb.1 iha.2 ihb.2 hnone pre rest m hpc
      simpa only [compileB] using herr
  | eq a b =>
    have iha : Sound a ∧ Overflows a := compile_verified a
    have ihb : Sound b ∧ Overflows b := compile_verified b
    constructor
    · intro bv hev pre rest m hpc
      cases heva : eval a with
      | none => simp [evalB, heva] at hev
      | some x =>
        cases hevb : eval b with
        | none => simp [evalB, heva, hevb] at hev
        | some y =>
          have hbv : bv = (x == y) := by
            have h := hev
            simp only [evalB, heva, hevb] at h
            injection h with h'
            exact h'.symm
          rw [hbv]
          have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
              m.pc = pre.length → m.stack = .u64 y :: .u64 x :: t →
              step (pre ++ .eq :: rest) m =
                .yield { m with stack := .bool (x == y) :: t, pc := m.pc + 1 } := by
            intro pre rest m t hpc hst
            exact step_eq hpc hst
          have hok := compose_two_sound_ok (ca := compile a) (cb := compile b) (ins := .eq)
            (oa := .u64 x) (ob := .u64 y) (res := .bool (x == y))
            (codeSound_of_sound iha.1 heva) (codeSound_of_sound ihb.1 hevb) hstep pre rest m hpc
          simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hnone : eval a = none ∨ eval b = none := by
        cases heva : eval a with
        | none => exact Or.inl rfl
        | some x =>
          cases hevb : eval b with
          | none => exact Or.inr rfl
          | some y => simp [evalB, heva, hevb] at hev
      have herr := bcompare_overflow (a := a) (b := b) (ins := .eq)
        iha.1 ihb.1 iha.2 ihb.2 hnone pre rest m hpc
      simpa only [compileB] using herr
  | beq a b iha ihb =>
    constructor
    · intro bv hev pre rest m hpc
      cases ha : evalB a with
      | none => simp [evalB, ha] at hev
      | some x =>
        cases hb : evalB b with
        | none => simp [evalB, ha, hb] at hev
        | some y =>
          have hbv : bv = (x == y) := by
            have h := hev
            simp only [evalB, ha, hb] at h
            injection h with h'
            exact h'.symm
          rw [hbv]
          have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
              m.pc = pre.length → m.stack = .bool y :: .bool x :: t →
              step (pre ++ .eq :: rest) m =
                .yield { m with stack := .bool (x == y) :: t, pc := m.pc + 1 } := by
            intro pre rest m t hpc hst
            exact step_eq_bool hpc hst
          have hok := compose_two_sound_ok (ca := compileB a) (cb := compileB b) (ins := .eq)
            (oa := .bool x) (ob := .bool y) (res := .bool (x == y))
            (codeSound_of_bsound iha.1 ha) (codeSound_of_bsound ihb.1 hb) hstep pre rest m hpc
          simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hnone : evalB a = none ∨ evalB b = none := by
        cases ha : evalB a with
        | none => exact Or.inl rfl
        | some x =>
          cases hb : evalB b with
          | none => exact Or.inr rfl
          | some y => simp [evalB, ha, hb] at hev
      rcases hnone with ha | hb
      · have herr := compose_two_left_none (ca := compileB a) (cb := compileB b) (ins := .eq)
          (codeSound_none_of_boverflows iha.2 ha) pre rest m hpc
        simpa only [compileB] using herr
      · cases ha : evalB a with
        | none =>
          have herr := compose_two_left_none (ca := compileB a) (cb := compileB b) (ins := .eq)
            (codeSound_none_of_boverflows iha.2 ha) pre rest m hpc
          simpa only [compileB] using herr
        | some x =>
          have herr := compose_two_right_none (ca := compileB a) (cb := compileB b) (ins := .eq)
            (oa := .bool x) (codeSound_of_bsound iha.1 ha)
            (codeSound_none_of_boverflows ihb.2 hb) pre rest m hpc
          simpa only [compileB] using herr
  | not c ih =>
    constructor
    · intro bv hev pre rest m hpc
      cases hc : evalB c with
      | none => simp [evalB, hc] at hev
      | some x =>
        have hbv : bv = (!x) := by
          have h := hev
          simp only [evalB, hc] at h
          injection h with h'
          exact h'.symm
        rw [hbv]
        have hstep : ∀ (pre rest : List Ins) (m : M) (t : List Operand),
            m.pc = pre.length → m.stack = .bool x :: t →
            step (pre ++ .not :: rest) m =
              .yield { m with stack := .bool (!x) :: t, pc := m.pc + 1 } := by
          intro pre rest m t hpc hst
          exact step_not hpc hst
        have hok := compose_unary_sound_ok (c := compileB c) (ins := .not)
          (oc := .bool x) (res := .bool (!x)) (codeSound_of_bsound ih.1 hc) hstep pre rest m hpc
        simpa only [compileB] using hok
    · intro hev pre rest m hpc
      have hc : evalB c = none := by
        cases h : evalB c with
        | none => rfl
        | some x => simp [evalB, h] at hev
      have herr := compose_unary_none (c := compileB c) (ins := .not)
        (codeSound_none_of_boverflows ih.2 hc) pre rest m hpc
      simpa only [compileB] using herr

/-- Soundness of `compileB` in the value case: pushes exactly the evaluated boolean. -/
theorem compileB_sound_ok (c : BExpr) : BSound c := (compileB_verified c).1

/-- Overflow/abort soundness of `compileB`. -/
theorem compileB_sound_overflow (c : BExpr) : BOverflows c := (compileB_verified c).2

/-- Combined soundness statement for boolean expressions, matching `evalB`. -/
theorem compileB_sound (c : BExpr) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      match evalB c with
      | some b =>
        cRun (pre ++ compileB c ++ rest) (compileB c).length m =
          some { m with pc := pre.length + (compileB c).length, stack := .bool b :: m.stack }
      | none =>
        exec (pre ++ compileB c ++ rest) ((compileB c).length + 1) m = .err .arithmeticOverflow := by
  intro pre rest m hpc
  cases h : evalB c with
  | none => exact compileB_sound_overflow c h pre rest m hpc
  | some b => exact compileB_sound_ok c b h pre rest m hpc

/-! ## Conditional expressions with branches

The top-level source language `CExpr` adds `ite (c : BExpr) (t e : CExpr)` over the branch-free
value fragment `Expr` and conditions `BExpr`. `compileC base` emits code whose branch targets are
absolute pcs in a program that will place the expression at offset `base` (so `pre.length = base`
when composed after any prefix `pre`), and `CSound` is the path-sensitive soundness statement:
on `some v` there is a path of `k ≤ sizeC x` steps ending at `base + sizeC x` with the value on
top; on `none` one `exec` with `sizeC x + 1` fuel aborts `.arithmeticOverflow`. -/

/-- Conditional expressions: a branch-free `Expr`, or a typed `ite` over a `BExpr` condition and
two nested conditional expressions. -/
inductive CExpr where
  | expr (e : Expr)
  | ite (c : BExpr) (t e : CExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Evaluation of conditional expressions; only the taken branch is evaluated, so an overflow in
an untaken branch does not produce `none`. -/
def evalC : CExpr → Option UInt64
  | .expr e => eval e
  | .ite c t e =>
    match evalB c with
    | none => none
    | some true => evalC t
    | some false => evalC e

/-- Number of instructions emitted for a conditional expression (independent of `base`). -/
def sizeC : CExpr → Nat
  | .expr e => (compile e).length
  | .ite c t e => (compileB c).length + 1 + sizeC t + 1 + sizeC e

/-- Base offset of the then branch (`compileB c` plus `brFalse`). -/
def iteThenBase (base : Nat) (c : BExpr) : Nat := (base + (compileB c).length) + 1

/-- Absolute pc of the else branch (`brFalse` target), after the then branch and its `branch`. -/
def iteElseBase (base : Nat) (c : BExpr) (t : CExpr) : Nat :=
  (base + (compileB c).length + 1 + sizeC t) + 1

/-- Absolute pc just past the whole compiled conditional (the `branch` target). -/
def iteEndPc (base : Nat) (c : BExpr) (t e : CExpr) : Nat :=
  (base + (compileB c).length + 1 + sizeC t + 1 + sizeC e)

/-- Compile a conditional expression at absolute program offset `base`. Branch targets are
absolute pcs (`base + local offset`) as `Spec.step` executes them. -/
def compileC (base : Nat) : CExpr → List Ins
  | .expr e => compile e
  | .ite c t e =>
      compileB c ++
        [.brFalse (iteElseBase base c t)] ++
        compileC (iteThenBase base c) t ++
        [.branch (iteEndPc base c t e)] ++
        compileC (iteElseBase base c t) e

theorem iteThenBase_eq (base : Nat) (c : BExpr) :
    iteThenBase base c = base + (compileB c).length + 1 := rfl

theorem iteElseBase_eq (base : Nat) (c : BExpr) (t : CExpr) :
    iteElseBase base c t = base + (compileB c).length + 1 + sizeC t + 1 := rfl

theorem iteEndPc_eq (base : Nat) (c : BExpr) (t e : CExpr) :
    iteEndPc base c t e = base + sizeC (.ite c t e) := by
  simp only [iteEndPc, sizeC]
  omega

theorem compileC_length : ∀ (base : Nat) (x : CExpr), (compileC base x).length = sizeC x := by
  intro base x
  induction x generalizing base with
  | expr e => rfl
  | ite c t e iht ihe =>
    simp only [compileC, sizeC, List.length_append, List.length_singleton]
    rw [iht (iteThenBase base c)]
    rw [ihe (iteElseBase base c t)]

/-- Run a condition whose value is `true` followed by its `brFalse`: falls through to the then
branch, advancing by `(compileB c).length + 1` and dropping the condition boolean. -/
theorem cRun_bool_true_then {c : BExpr} {target : Nat} (hc : evalB c = some true)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    cRun (pre ++ compileB c ++ .brFalse target :: rest)
      ((compileB c).length + 1) m =
        some { m with pc := pre.length + (compileB c).length + 1, stack := m.stack } := by
  let m1 : M := { m with pc := pre.length + (compileB c).length, stack := .bool true :: m.stack }
  have hcond : cRun (pre ++ compileB c ++ .brFalse target :: rest) (compileB c).length m = some m1 := by
    have h := compileB_sound_ok c true hc pre (.brFalse target :: rest) m hpc
    simpa [m1, List.append_assoc] using h
  have hpc1 : m1.pc = (pre ++ compileB c).length := by
    simp [m1, List.length_append]
  have hst1 : m1.stack = .bool true :: m.stack := by simp [m1]
  have hbr := step_brFalse (pre := pre ++ compileB c) (rest := rest) (target := target)
    (x := true) hpc1 hst1
  have hstep : step (pre ++ compileB c ++ .brFalse target :: rest) m1 =
      .yield { m with pc := pre.length + (compileB c).length + 1, stack := m.stack } := by
    have hcode : pre ++ compileB c ++ .brFalse target :: rest =
        (pre ++ compileB c) ++ .brFalse target :: rest := by simp only [List.append_assoc]
    rw [hcode, hbr]
    simp [m1, Nat.add_assoc]
  have hrun := cRun_add (compileB c).length 1 m m1
    { m with pc := pre.length + (compileB c).length + 1, stack := m.stack } hcond (cRun_one hstep)
  simpa using hrun

/-- Run a condition whose value is `false` followed by its `brFalse`: jumps to `target`, with
`(compileB c).length + 1` steps and the condition boolean dropped. -/
theorem cRun_bool_false_else {c : BExpr} {target : Nat} (hc : evalB c = some false)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    cRun (pre ++ compileB c ++ .brFalse target :: rest)
      ((compileB c).length + 1) m =
        some { m with pc := target, stack := m.stack } := by
  let m1 : M := { m with pc := pre.length + (compileB c).length, stack := .bool false :: m.stack }
  have hcond : cRun (pre ++ compileB c ++ .brFalse target :: rest) (compileB c).length m = some m1 := by
    have h := compileB_sound_ok c false hc pre (.brFalse target :: rest) m hpc
    simpa [m1, List.append_assoc] using h
  have hpc1 : m1.pc = (pre ++ compileB c).length := by
    simp [m1, List.length_append]
  have hst1 : m1.stack = .bool false :: m.stack := by simp [m1]
  have hbr := step_brFalse (pre := pre ++ compileB c) (rest := rest) (target := target)
    (x := false) hpc1 hst1
  have hstep : step (pre ++ compileB c ++ .brFalse target :: rest) m1 =
      .yield { m with pc := target, stack := m.stack } := by
    have hcode : pre ++ compileB c ++ .brFalse target :: rest =
        (pre ++ compileB c) ++ .brFalse target :: rest := by simp only [List.append_assoc]
    rw [hcode, hbr]
    simp [m1]
  have hrun := cRun_add (compileB c).length 1 m m1
    { m with pc := target, stack := m.stack } hcond (cRun_one hstep)
  simpa using hrun

/-- Run `k` yielding steps then abort with extra fuel: combine a concrete `cRun` prefix with an
`exec` abort of the same code. -/
theorem exec_of_cRun_err {code : List Ins} {k F d : Nat} {m m1 : M}
    (hrun : cRun code k m = some m1)
    (herr : exec code F m1 = .err .arithmeticOverflow) :
    exec code (k + (F + d)) m = .err .arithmeticOverflow := by
  rw [cRun_exec k m m1 (F + d) hrun]
  exact exec_err_mono_overflow F m1 herr d

/-- Path-sensitive exact-effect property of `compileC` at any program offset: on `some v` there
is a path of `k ≤ sizeC x` steps ending at `pre.length + sizeC x` with the value on top; on
`none` one `exec` with `sizeC x + 1` fuel aborts `.arithmeticOverflow`. -/
def CSound (x : CExpr) : Prop :=
  ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
    match evalC x with
    | some v => ∃ k : Nat, k ≤ sizeC x ∧
        cRun (pre ++ compileC pre.length x ++ rest) k m =
          some { m with pc := pre.length + sizeC x, stack := .u64 v :: m.stack }
    | none =>
        exec (pre ++ compileC pre.length x ++ rest) (sizeC x + 1) m =
          .err .arithmeticOverflow

theorem compileC_verified (x : CExpr) : CSound x := by
  induction x with
  | expr e =>
    intro pre rest m hpc
    cases hev : eval e with
    | none =>
      simp only [evalC, hev]
      simpa only [compileC, evalC, sizeC] using compile_sound_overflow e hev pre rest m hpc
    | some v =>
      simp only [evalC, hev]
      refine ⟨sizeC (.expr e), Nat.le_refl _, ?_⟩
      simpa only [compileC, evalC, sizeC] using compile_sound_ok e v hev pre rest m hpc
  | ite c t e iht ihe =>
    intro pre rest m hpc
    have hcode : pre ++ compileC pre.length (.ite c t e) ++ rest =
        pre ++ compileB c ++ [.brFalse (iteElseBase pre.length c t)] ++
          compileC (iteThenBase pre.length c) t ++ [.branch (iteEndPc pre.length c t e)] ++
          compileC (iteElseBase pre.length c t) e ++ rest := by
      simp only [compileC, List.append_assoc]
    cases hc : evalB c with
    | none =>
      simp only [evalC, hc]
      have hcond0 := compileB_sound_overflow c hc pre
        ([.brFalse (iteElseBase pre.length c t)] ++
          compileC (iteThenBase pre.length c) t ++ [.branch (iteEndPc pre.length c t e)] ++
          compileC (iteElseBase pre.length c t) e ++ rest) m hpc
      have hcond : exec (pre ++ compileB c ++ [.brFalse (iteElseBase pre.length c t)] ++
          compileC (iteThenBase pre.length c) t ++ [.branch (iteEndPc pre.length c t e)] ++
          compileC (iteElseBase pre.length c t) e ++ rest)
          ((compileB c).length + 1) m = .err .arithmeticOverflow := by
        simpa only [List.append_assoc] using hcond0
      have hpad := exec_err_mono_overflow ((compileB c).length + 1) m hcond
        (sizeC t + 1 + sizeC e + 1)
      have hfuel : sizeC (.ite c t e) + 1 =
          ((compileB c).length + 1) + (sizeC t + 1 + sizeC e + 1) := by
        simp only [sizeC]; omega
      rw [hcode, hfuel]
      exact hpad
    | some b =>
      cases b with
      | true =>
        simp only [evalC, hc]
        let T := iteElseBase pre.length c t
        let E := iteEndPc pre.length c t e
        let bT := iteThenBase pre.length c
        let afterT : List Ins := [.branch E] ++ compileC T e ++ rest
        let Code : List Ins := pre ++ compileB c ++ .brFalse T :: (compileC bT t ++ afterT)
        let preT : List Ins := pre ++ compileB c ++ [.brFalse T]
        have hbTlen : bT = preT.length := by
          simp only [bT, preT, iteThenBase, List.length_append, List.length_singleton]
        have hCodeT : Code = preT ++ compileC preT.length t ++ afterT := by
          rw [← hbTlen]
          simp only [Code, preT, afterT, T, E, bT, List.append_assoc, List.cons_append,
            List.nil_append]
        let m2 : M := { m with pc := pre.length + (compileB c).length + 1, stack := m.stack }
        have hstepCond : cRun Code ((compileB c).length + 1) m = some m2 := by
          have h := cRun_bool_true_then (c := c) (target := T) hc pre
            (compileC bT t ++ afterT) m hpc
          simpa only [Code, m2] using h
        have hpc2 : m2.pc = preT.length := by
          simp only [m2, preT, List.length_append, List.length_singleton]
        have hgoal : pre ++ compileC pre.length (.ite c t e) ++ rest = Code := by
          rw [hcode]
          simp only [Code, T, E, bT, afterT, List.append_assoc, List.cons_append,
            List.nil_append]
        have hti := iht preT afterT m2 hpc2
        cases hct : evalC t with
        | none =>
          simp only [hct] at hti
          have htiCode : exec Code (sizeC t + 1) m2 = .err .arithmeticOverflow := by
            rw [hCodeT]
            exact hti
          have hfuel : sizeC (.ite c t e) + 1 =
              ((compileB c).length + 1) + ((sizeC t + 1) + (sizeC e + 1)) := by
            simp only [sizeC]; omega
          rw [hgoal, hfuel]
          exact exec_of_cRun_err (d := sizeC e + 1) hstepCond htiCode
        | some v =>
          simp only [hct] at hti
          rcases hti with ⟨kt, hktle, hrun_t_long⟩
          let m3 : M := { m2 with pc := preT.length + sizeC t, stack := .u64 v :: m2.stack }
          have hrun_t : cRun Code kt m2 = some m3 := by
            rw [hCodeT]
            simpa only [m3] using hrun_t_long
          have hpc3 : m3.pc = (preT ++ compileC preT.length t).length := by
            simp only [m3, List.length_append, compileC_length]
          have hbr2 := step_branch (pre := preT ++ compileC preT.length t)
            (rest := compileC T e ++ rest) (target := E) hpc3
          let mFinal : M := { m3 with pc := E }
          have hbr2Step : step Code m3 = .yield mFinal := by
            have hcode2 : Code =
                (preT ++ compileC preT.length t) ++ .branch E :: (compileC T e ++ rest) := by
              rw [hCodeT]
              simp only [afterT, List.append_assoc, List.cons_append, List.nil_append]
            rw [hcode2]
            exact hbr2
          have hrunT := cRun_add ((compileB c).length + 1) kt m m2 m3 hstepCond hrun_t
          have hrunAll := cRun_add (((compileB c).length + 1) + kt) 1 m m3 mFinal hrunT
            (cRun_one hbr2Step)
          refine ⟨(compileB c).length + 1 + kt + 1, ?_, ?_⟩
          · simp only [sizeC]; omega
          · have hmFinal : mFinal =
                { m with pc := pre.length + sizeC (.ite c t e), stack := .u64 v :: m.stack } := by
              simp only [mFinal, m3, m2, E, iteEndPc_eq]
            rw [hmFinal] at hrunAll
            rw [hgoal]
            exact hrunAll
      | false =>
        simp only [evalC, hc]
        let T := iteElseBase pre.length c t
        let E := iteEndPc pre.length c t e
        let bT := iteThenBase pre.length c
        let afterT : List Ins := [.branch E] ++ compileC T e ++ rest
        let Code : List Ins := pre ++ compileB c ++ .brFalse T :: (compileC bT t ++ afterT)
        let preE : List Ins := pre ++ compileB c ++ [.brFalse T] ++ compileC bT t ++ [.branch E]
        have hTE : T = preE.length := by
          simp only [T, preE, iteElseBase, bT, List.length_append, List.length_singleton,
            compileC_length]
        have hCodeE : Code = preE ++ compileC preE.length e ++ rest := by
          rw [← hTE]
          simp only [Code, preE, afterT, T, E, bT, List.append_assoc, List.cons_append,
            List.nil_append]
        let m2 : M := { m with pc := T, stack := m.stack }
        have hstepCond : cRun Code ((compileB c).length + 1) m = some m2 := by
          have h := cRun_bool_false_else (c := c) (target := T) hc pre
            (compileC bT t ++ afterT) m hpc
          simpa only [Code, m2] using h
        have hpc2 : m2.pc = preE.length := by
          simpa only [m2] using hTE
        have hgoal : pre ++ compileC pre.length (.ite c t e) ++ rest = Code := by
          rw [hcode]
          simp only [Code, T, E, bT, afterT, List.append_assoc, List.cons_append,
            List.nil_append]
        have hie := ihe preE rest m2 hpc2
        cases hce : evalC e with
        | none =>
          simp only [hce] at hie
          have hieCode : exec Code (sizeC e + 1) m2 = .err .arithmeticOverflow := by
            rw [hCodeE]
            exact hie
          have hfuel : sizeC (.ite c t e) + 1 =
              ((compileB c).length + 1) + ((sizeC e + 1) + (sizeC t + 1)) := by
            simp only [sizeC]; omega
          rw [hgoal, hfuel]
          exact exec_of_cRun_err (d := sizeC t + 1) hstepCond hieCode
        | some v =>
          simp only [hce] at hie
          rcases hie with ⟨ke, hkele, hrun_e_long⟩
          let m3 : M := { m2 with pc := preE.length + sizeC e, stack := .u64 v :: m2.stack }
          have hrun_e : cRun Code ke m2 = some m3 := by
            rw [hCodeE]
            simpa only [m3] using hrun_e_long
          have hrunAll := cRun_add ((compileB c).length + 1) ke m m2 m3 hstepCond hrun_e
          refine ⟨(compileB c).length + 1 + ke, ?_, ?_⟩
          · simp only [sizeC]; omega
          · have hm3 : m3 =
                { m with pc := pre.length + sizeC (.ite c t e), stack := .u64 v :: m.stack } := by
              have hpcVal : preE.length + sizeC e = pre.length + sizeC (.ite c t e) := by
                simp only [preE, sizeC, List.length_append, List.length_singleton, compileC_length]
                omega
              simp only [m3, m2, hpcVal]
            rw [hm3] at hrunAll
            rw [hgoal]
            exact hrunAll

/-- Main soundness theorem for conditional expressions: every path of `compileC` either returns
the evaluated value (at most `sizeC` steps, ending at `base + sizeC`) or aborts
`.arithmeticOverflow` within `sizeC + 1` fuel. -/
theorem compileC_sound (x : CExpr) : CSound x := compileC_verified x

/-- `exec` corollary for conditional expressions: with a leading `ret` in the suffix, one `exec`
call with `sizeC x + 1` fuel returns the value on top of the stack. -/
theorem compileC_sound_exec_ok (x : CExpr) (v : UInt64) (hev : evalC x = some v)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    exec (pre ++ compileC pre.length x ++ .ret :: rest) (sizeC x + 1) m =
      .ok { m with pc := pre.length + sizeC x, stack := .u64 v :: m.stack } := by
  have hcs := compileC_sound x pre (.ret :: rest) m hpc
  simp only [hev] at hcs
  rcases hcs with ⟨k, hkle, hrun⟩
  let m' : M := { m with pc := pre.length + sizeC x, stack := .u64 v :: m.stack }
  have hrun' : cRun (pre ++ compileC pre.length x ++ .ret :: rest) k m = some m' := by
    simpa only [m'] using hrun
  have hm'pc : m'.pc = (pre ++ compileC pre.length x).length := by
    simp only [m', List.length_append, compileC_length]
  have hget : (pre ++ compileC pre.length x ++ .ret :: rest)[m'.pc]? = some .ret := by
    rw [hm'pc]
    exact getElem?_append_self (pre := pre ++ compileC pre.length x) (ins := .ret) (rest := rest)
  have hstep : step (pre ++ compileC pre.length x ++ .ret :: rest) m' = .done m' := by
    simp only [step, hget]
  have hok := cRun_exec_ok k m m' m' hrun' hstep (sizeC x + 1) (by omega)
  simpa only [m'] using hok

/-- `exec` corollary for conditional expressions in the overflow/abort case. -/
theorem compileC_sound_exec_overflow (x : CExpr) (hev : evalC x = none)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    exec (pre ++ compileC pre.length x ++ .ret :: rest) (sizeC x + 1) m =
      .err .arithmeticOverflow := by
  have hcs := compileC_sound x pre (.ret :: rest) m hpc
  simp only [hev] at hcs
  exact hcs

/-! ## Concrete checks for the new constructs -/

/-- `7 / 2` evaluates to `3` (`u64` division). -/
theorem eval_div_7_2 : eval (.div (.const 7) (.const 2)) = some 3 := rfl

/-- Division by zero evaluates to `none` (the machine aborts `.arithmeticOverflow`). -/
theorem eval_div_zero : eval (.div (.const 7) (.const 0)) = none := rfl

/-- `1 < 2` compiles to `ldU64 1; ldU64 2; lt`. -/
theorem compileB_lt_1_2 :
    compileB (BExpr.lt (.const 1) (.const 2)) = [.ldU64 1, .ldU64 2, .lt] := rfl

/-- `evalB` of `1 < 2` is `true`. -/
theorem evalB_lt_1_2 : evalB (BExpr.lt (.const 1) (.const 2)) = some true := rfl

/-- A conditional with absolute branch targets: `brFalse` jumps to the else branch (pc 6) and
the then branch jumps to the end (pc 7). -/
theorem compileC_ite_1_2 :
    compileC 0 (.ite (BExpr.lt (.const 1) (.const 2)) (.expr (.const 7)) (.expr (.const 9))) =
      [.ldU64 1, .ldU64 2, .lt, .brFalse 6, .ldU64 7, .branch 7, .ldU64 9] := rfl

/-- `ite (1 < 2) 7 9` evaluates to `7`. -/
theorem evalC_ite_true :
    evalC (.ite (BExpr.lt (.const 1) (.const 2)) (.expr (.const 7)) (.expr (.const 9))) = some 7 :=
  rfl

/-- The taken then branch overflows: `evalC` is `none`. -/
theorem evalC_ite_taken_overflow :
    evalC (.ite (BExpr.lt (.const 1) (.const 2))
      (.expr (.div (.const 7) (.const 0))) (.expr (.const 9))) = none := rfl

/-- An overflow in the untaken then branch does not affect evaluation: the else branch wins. -/
theorem evalC_ite_untaken_overflow :
    evalC (.ite (BExpr.lt (.const 1) (.const 1))
      (.expr (.div (.const 7) (.const 0))) (.expr (.const 9))) = some 9 := rfl

/-- A condition that overflows makes the whole conditional `none`. -/
theorem evalC_ite_cond_overflow :
    evalC (.ite (BExpr.lt (.add (.const 18446744073709551615) (.const 1)) (.const 2))
      (.expr (.const 7)) (.expr (.const 9))) = none := rfl

/-- Running the compiled conditional with a trailing `ret` returns `7` at pc 7. -/
theorem execC_ite_true :
    exec (compileC 0 (.ite (BExpr.lt (.const 1) (.const 2))
        (.expr (.const 7)) (.expr (.const 9))) ++ [.ret]) 8 (callFn []) =
      .ok { (callFn []) with pc := 7, stack := [.u64 7] } := by
  simpa [compileC, compileB, compile, sizeC, iteElseBase, iteEndPc, evalC, callFn,
    List.append_assoc] using
    compileC_sound_exec_ok
      (.ite (BExpr.lt (.const 1) (.const 2)) (.expr (.const 7)) (.expr (.const 9)))
      7 rfl [] [] (callFn []) rfl

end Spec
