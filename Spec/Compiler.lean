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


/-! ## Typed `u64`/`u128` expressions with casts (extension) -/

/-! ## Typed expressions: `u64` / `u128` with casts -/

/-- Static types of the typed expression fragment. -/
inductive TTy where
  | u64
  | u128
  deriving Repr, DecidableEq, Inhabited

/-- Intrinsically typed expressions over `u64` and `u128`: constants, casts, and checked
binary arithmetic on either width. -/
inductive TExpr : TTy → Type where
  | const64 (n : UInt64) : TExpr .u64
  | const128 (n : U128) : TExpr .u128
  | castU64ToU128 (a : TExpr .u64) : TExpr .u128
  | castU128ToU64 (a : TExpr .u128) : TExpr .u64
  | add64 (a b : TExpr .u64) : TExpr .u64
  | sub64 (a b : TExpr .u64) : TExpr .u64
  | mul64 (a b : TExpr .u64) : TExpr .u64
  | div64 (a b : TExpr .u64) : TExpr .u64
  | add128 (a b : TExpr .u128) : TExpr .u128
  | sub128 (a b : TExpr .u128) : TExpr .u128
  | mul128 (a b : TExpr .u128) : TExpr .u128
  | div128 (a b : TExpr .u128) : TExpr .u128
  deriving Repr, DecidableEq

/-- Evaluate a typed expression. `some (.inl n)` is a `u64`, `some (.inr x)` a `u128`;
`none` is exactly arithmetic overflow or division by zero as `Spec.step` reports it. -/
def evalT : {t : TTy} → TExpr t → Option (UInt64 ⊕ U128)
  | _, .const64 n => some (.inl n)
  | _, .const128 n => some (.inr n)
  | _, .castU64ToU128 a =>
      match evalT a with
      | some (.inl x) => some (.inr (U128.ofU64 x))
      | _ => none
  | _, .castU128ToU64 a =>
      match evalT a with
      | some (.inr x) => some (.inl (U128.toU64 x))
      | _ => none
  | _, .add64 a b =>
      match evalT a, evalT b with
      | some (.inl x), some (.inl y) =>
          if x + y < x then none else some (.inl (x + y))
      | _, _ => none
  | _, .sub64 a b =>
      match evalT a, evalT b with
      | some (.inl x), some (.inl y) =>
          if x < y then none else some (.inl (x - y))
      | _, _ => none
  | _, .mul64 a b =>
      match evalT a, evalT b with
      | some (.inl x), some (.inl y) =>
          if x == 0 then some (.inl 0)
          else if (x * y) / x == y then some (.inl (x * y)) else none
      | _, _ => none
  | _, .div64 a b =>
      match evalT a, evalT b with
      | some (.inl x), some (.inl y) =>
          if y = 0 then none else some (.inl (x / y))
      | _, _ => none
  | _, .add128 a b =>
      match evalT a, evalT b with
      | some (.inr x), some (.inr y) =>
          if U128.addOverflow x y then none else some (.inr (U128.add x y))
      | _, _ => none
  | _, .sub128 a b =>
      match evalT a, evalT b with
      | some (.inr x), some (.inr y) =>
          if U128.subOverflow x y then none else some (.inr (U128.sub x y))
      | _, _ => none
  | _, .mul128 a b =>
      match evalT a, evalT b with
      | some (.inr x), some (.inr y) =>
          if x = 0 then some (.inr 0)
          else if U128.div (U128.mul x y) x = y then some (.inr (U128.mul x y)) else none
      | _, _ => none
  | _, .div128 a b =>
      match evalT a, evalT b with
      | some (.inr x), some (.inr y) =>
          if y = 0 then none else some (.inr (U128.div x y))
      | _, _ => none

/-- Postfix compilation of typed expressions to `Spec.Ins`. -/
def compileT : {t : TTy} → TExpr t → List Ins
  | _, .const64 n => [.ldU64 n]
  | _, .const128 n => [.ldConst128 n]
  | _, .castU64ToU128 a => compileT a ++ [.castU128]
  | _, .castU128ToU64 a => compileT a ++ [.castU64]
  | _, .add64 a b => compileT a ++ compileT b ++ [.add]
  | _, .sub64 a b => compileT a ++ compileT b ++ [.sub]
  | _, .mul64 a b => compileT a ++ compileT b ++ [.mul]
  | _, .div64 a b => compileT a ++ compileT b ++ [.div]
  | _, .add128 a b => compileT a ++ compileT b ++ [.add]
  | _, .sub128 a b => compileT a ++ compileT b ++ [.sub]
  | _, .mul128 a b => compileT a ++ compileT b ++ [.mul]
  | _, .div128 a b => compileT a ++ compileT b ++ [.div]

/-- Map a typed value to the corresponding VM operand. -/
def toOperandT : UInt64 ⊕ U128 → Operand
  | .inl x => .u64 x
  | .inr x => .u128 x

/-- Every successful typed evaluation produces the value of the expression's static type. -/
theorem evalT_type : {t : TTy} → (e : TExpr t) → ∀ v : UInt64 ⊕ U128,
    evalT e = some v →
      match t with
      | .u64 => ∃ x : UInt64, v = .inl x
      | .u128 => ∃ x : U128, v = .inr x := by
  intro t e
  induction e with
  | const64 n =>
    intro v h
    simp only [evalT, Option.some.injEq] at h
    exact ⟨n, h.symm⟩
  | const128 n =>
    intro v h
    simp only [evalT, Option.some.injEq] at h
    exact ⟨n, h.symm⟩
  | castU64ToU128 a iha =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨y, rfl⟩ := iha x ha
      simp only [evalT, ha, Option.some.injEq] at h
      exact ⟨U128.ofU64 y, h.symm⟩
  | castU128ToU64 a iha =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨y, rfl⟩ := iha x ha
      simp only [evalT, ha, Option.some.injEq] at h
      exact ⟨U128.toU64 y, h.symm⟩
  | add64 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hov : x + y < x
        · simp [evalT, ha, hb, hov] at h
        · simp only [evalT, ha, hb, hov, ite_false] at h
          rw [Option.some.injEq] at h
          exact ⟨x + y, h.symm⟩
  | sub64 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hov : x < y
        · simp [evalT, ha, hb, hov] at h
        · simp only [evalT, ha, hb, hov, ite_false] at h
          rw [Option.some.injEq] at h
          exact ⟨x - y, h.symm⟩
  | mul64 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        cases hx0 : (x == 0) with
        | true =>
          simp only [evalT, ha, hb, hx0, ite_true, Option.some.injEq] at h
          exact ⟨0, h.symm⟩
        | false =>
          cases hq : ((x * y) / x == y) with
          | true =>
            simp only [evalT, ha, hb, hx0, Bool.false_eq_true, ite_false, hq, ite_true,
              Option.some.injEq] at h
            exact ⟨x * y, h.symm⟩
          | false => simp [evalT, ha, hb, hx0, hq] at h
  | div64 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hy : y = 0
        · simp [evalT, ha, hb, hy] at h
        · simp only [evalT, ha, hb, hy, ite_false, Option.some.injEq] at h
          exact ⟨x / y, h.symm⟩
  | add128 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hov : U128.addOverflow x y = true
        · simp [evalT, ha, hb, hov] at h
        · simp only [evalT, ha, hb, hov, Bool.false_eq_true, ite_false,
            Option.some.injEq] at h
          exact ⟨U128.add x y, h.symm⟩
  | sub128 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hov : U128.subOverflow x y = true
        · simp [evalT, ha, hb, hov] at h
        · simp only [evalT, ha, hb, hov, Bool.false_eq_true, ite_false,
            Option.some.injEq] at h
          exact ⟨U128.sub x y, h.symm⟩
  | mul128 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hx0 : x = 0
        · simp only [evalT, ha, hb, hx0, ite_true, Option.some.injEq] at h
          exact ⟨0, h.symm⟩
        · by_cases hq : U128.div (U128.mul x y) x = y
          · simp only [evalT, ha, hb, hx0, ite_false, hq, ite_true,
              Option.some.injEq] at h
            exact ⟨U128.mul x y, h.symm⟩
          · simp [evalT, ha, hb, hx0, hq] at h
  | div128 a b iha ihb =>
    intro v h
    cases ha : evalT a with
    | none => simp [evalT, ha] at h
    | some x =>
      obtain ⟨x, rfl⟩ := iha x ha
      cases hb : evalT b with
      | none => simp [evalT, ha, hb] at h
      | some y =>
        obtain ⟨y, rfl⟩ := ihb y hb
        by_cases hy : y = 0
        · simp [evalT, ha, hb, hy] at h
        · simp only [evalT, ha, hb, hy, ite_false, Option.some.injEq] at h
          exact ⟨U128.div x y, h.symm⟩

/-! ### Step lemmas for typed instructions -/

theorem step_ldConst128 {pre rest : List Ins} {n : U128} {m : M}
    (hpc : m.pc = pre.length) :
    step (pre ++ .ldConst128 n :: rest) m =
      .yield { m with stack := .u128 n :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self]

theorem step_ldU128 {pre rest : List Ins} {n : U128} {m : M}
    (hpc : m.pc = pre.length) :
    step (pre ++ .ldU128 n :: rest) m =
      .yield { m with stack := .u128 n :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self]

theorem step_castU128 {pre rest : List Ins} {a : UInt64} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 a :: t) :
    step (pre ++ .castU128 :: rest) m =
      .yield { m with stack := .u128 (U128.ofU64 a) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_castU64 {pre rest : List Ins} {a : U128} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u128 a :: t) :
    step (pre ++ .castU64 :: rest) m =
      .yield { m with stack := .u64 (U128.toU64 a) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_add128 {pre rest : List Ins} {a b : U128} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u128 b :: .u128 a :: t) :
    step (pre ++ .add :: rest) m =
      if U128.addOverflow a b then .err .arithmeticOverflow
      else .yield { m with stack := .u128 (U128.add a b) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_sub128 {pre rest : List Ins} {a b : U128} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u128 b :: .u128 a :: t) :
    step (pre ++ .sub :: rest) m =
      if U128.subOverflow a b then .err .arithmeticOverflow
      else .yield { m with stack := .u128 (U128.sub a b) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_mul128 {pre rest : List Ins} {a b : U128} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u128 b :: .u128 a :: t) :
    step (pre ++ .mul :: rest) m =
      if a = 0 then .yield { m with stack := .u128 0 :: t, pc := m.pc + 1 }
      else if U128.div (U128.mul a b) a = b then
        .yield { m with stack := .u128 (U128.mul a b) :: t, pc := m.pc + 1 }
      else .err .arithmeticOverflow := by
  simp only [step, hpc, getElem?_append_self, hst]

theorem step_div128 {pre rest : List Ins} {a b : U128} {t : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u128 b :: .u128 a :: t) :
    step (pre ++ .div :: rest) m =
      if b = 0 then .err .arithmeticOverflow
      else .yield { m with stack := .u128 (U128.div a b) :: t, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]


/-! ### Soundness of typed compilation -/

def TSound {t : TTy} (e : TExpr t) : Prop :=
  ∀ v, evalT e = some v → CodeSound (compileT e) (some (toOperandT v))

def TOverflows {t : TTy} (e : TExpr t) : Prop :=
  evalT e = none → CodeSound (compileT e) none

theorem codeSound_of_tsound {t : TTy} {e : TExpr t} {v : UInt64 ⊕ U128}
    (h : TSound e) (hev : evalT e = some v) :
    CodeSound (compileT e) (some (toOperandT v)) := h v hev

theorem codeSound_none_of_toverflows {t : TTy} {e : TExpr t}
    (h : TOverflows e) (hev : evalT e = none) : CodeSound (compileT e) none := h hev

theorem tbinop_sound_ok {t : TTy} {a b e : TExpr t} {ins : Ins}
    {x y v : UInt64 ⊕ U128}
    (ha : TSound a) (hb : TSound b)
    (heva : evalT a = some x) (hevb : evalT b = some y)
    (hcompile : compileT e = compileT a ++ compileT b ++ [ins])
    (hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
      m.pc = pre.length → m.stack = toOperandT y :: toOperandT x :: ts →
      step (pre ++ ins :: rest) m =
        .yield { m with stack := toOperandT v :: ts, pc := m.pc + 1 })
    :
    CodeSound (compileT e) (some (toOperandT v)) := by
  rw [hcompile]
  exact compose_two_sound_ok (ca := compileT a) (cb := compileT b) (ins := ins)
    (oa := toOperandT x) (ob := toOperandT y) (res := toOperandT v)
    (ha x heva) (hb y hevb) hstep

theorem tbinop_sound_none {t : TTy} {a b e : TExpr t} {ins : Ins}
    (ha : TSound a) (hb : TSound b) (haN : TOverflows a) (hbN : TOverflows b)
    (hcompile : compileT e = compileT a ++ compileT b ++ [ins])
    (hstepErr : ∀ (x y : UInt64 ⊕ U128), evalT a = some x → evalT b = some y →
      evalT e = none →
      ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
        m.pc = pre.length → m.stack = toOperandT y :: toOperandT x :: ts →
        step (pre ++ ins :: rest) m = .err .arithmeticOverflow)
    (hev : evalT e = none) : CodeSound (compileT e) none := by
  intro pre rest m hpc
  have hlen : (compileT e).length = (compileT a).length + (compileT b).length + 1 := by
    rw [hcompile]; simp [List.length_append, Nat.add_assoc]
  have hgoalcode : pre ++ compileT e ++ rest =
      pre ++ compileT a ++ compileT b ++ (ins :: rest) := by
    rw [hcompile]; simp only [List.append_assoc, List.singleton_append]
  rw [hgoalcode, hlen]
  cases heva : evalT a with
  | none =>
    have h := haN heva pre (compileT b ++ ins :: rest) m hpc
    have hpad := exec_err_mono_overflow ((compileT a).length + 1) m h ((compileT b).length + 1)
    rw [show (compileT a).length + (compileT b).length + 1 + 1 =
        ((compileT a).length + 1) + ((compileT b).length + 1) by omega]
    simpa only [List.append_assoc] using hpad
  | some x =>
    cases hevb : evalT b with
    | none =>
      let m1 : M := { m with pc := pre.length + (compileT a).length,
                             stack := toOperandT x :: m.stack }
      have hpc1 : m1.pc = (pre ++ compileT a).length := by
        simp [m1, List.length_append]
      have haRun : cRun (pre ++ compileT a ++ compileT b ++ (ins :: rest))
          (compileT a).length m = some m1 := by
        have h := ha x heva pre (compileT b ++ ins :: rest) m hpc
        simpa [m1] using h
      have hbErr := hbN hevb (pre ++ compileT a) (ins :: rest) m1 hpc1
      have hpad := exec_err_mono_overflow ((compileT b).length + 1) m1 hbErr 1
      have hgoalFuel : (compileT a).length + (compileT b).length + 1 + 1 =
          (compileT a).length + ((compileT b).length + 1 + 1) := by omega
      rw [hgoalFuel]
      rw [cRun_exec (compileT a).length m m1 ((compileT b).length + 1 + 1) haRun]
      exact hpad
    | some y =>
      let m1 : M := { m with pc := pre.length + (compileT a).length,
                             stack := toOperandT x :: m.stack }
      have hpc1 : m1.pc = (pre ++ compileT a).length := by
        simp [m1, List.length_append]
      have haRun : cRun (pre ++ compileT a ++ compileT b ++ (ins :: rest))
          (compileT a).length m = some m1 := by
        have h := ha x heva pre (compileT b ++ ins :: rest) m hpc
        simpa [m1] using h
      let m2 : M := { m1 with pc := (pre ++ compileT a).length + (compileT b).length,
                               stack := toOperandT y :: m1.stack }
      have hbRun : cRun (pre ++ compileT a ++ compileT b ++ (ins :: rest))
          (compileT b).length m1 = some m2 := by
        have h := hb y hevb (pre ++ compileT a) (ins :: rest) m1 hpc1
        rw [List.append_assoc] at h
        simpa [m2] using h
      have hrun : cRun (pre ++ compileT a ++ compileT b ++ (ins :: rest))
          ((compileT a).length + (compileT b).length) m = some m2 :=
        cRun_add (compileT a).length (compileT b).length m m1 m2 haRun hbRun
      have hm2pc : m2.pc = (pre ++ compileT a ++ compileT b).length := by
        simp [m2, List.length_append, Nat.add_assoc]
      have hm2st : m2.stack = toOperandT y :: toOperandT x :: m.stack := by
        simp [m2, m1]
      have hstep := hstepErr x y heva hevb hev (pre ++ compileT a ++ compileT b)
        rest m2 m.stack hm2pc hm2st
      have hstepCanon : step (pre ++ compileT a ++ compileT b ++ (ins :: rest)) m2 =
          .err .arithmeticOverflow := by
        rw [← append_triple_step pre (compileT a) (compileT b) ins rest]
        exact hstep
      have herr2 : exec (pre ++ compileT a ++ compileT b ++ (ins :: rest)) 2 m2 =
          .err .arithmeticOverflow := by
        simp only [exec, hstepCanon]
      have hcomb := cRun_exec ((compileT a).length + (compileT b).length) m m2 2 hrun
      rw [show (compileT a).length + (compileT b).length + 1 + 1 =
          ((compileT a).length + (compileT b).length) + 2 by omega]
      rw [hcomb]
      exact herr2

theorem compileT_verified {t : TTy} (e : TExpr t) : TSound e ∧ TOverflows e := by
  induction e with
  | const64 n =>
    constructor
    · intro v hev pre rest m hpc
      have hv : v = .inl n := by
        have h := hev
        simp only [evalT, Option.some.injEq] at h
        exact h.symm
      rw [hv]
      have hrun := cRun_one (step_ldU64 (pre := pre) (rest := rest) (n := n) (m := m) hpc)
      simpa [compileT, toOperandT, hpc, List.singleton_append] using hrun
    · intro hev pre rest m hpc
      simp [evalT] at hev
  | const128 n =>
    constructor
    · intro v hev pre rest m hpc
      have hv : v = .inr n := by
        have h := hev
        simp only [evalT, Option.some.injEq] at h
        exact h.symm
      rw [hv]
      have hrun := cRun_one (step_ldConst128 (pre := pre) (rest := rest) (n := n) (m := m) hpc)
      simpa [compileT, toOperandT, hpc, List.singleton_append] using hrun
    · intro hev pre rest m hpc
      simp [evalT] at hev
  | castU64ToU128 a iha =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨y, rfl⟩ := evalT_type a x ha
        have hv : v = .inr (U128.ofU64 y) := by
          have h := hev
          simp only [evalT, ha] at h
          injection h with h'
          exact h'.symm
        rw [hv]
        have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
            m.pc = pre.length → m.stack = .u64 y :: ts →
            step (pre ++ .castU128 :: rest) m =
              .yield { m with stack := toOperandT (.inr (U128.ofU64 y)) :: ts,
                              pc := m.pc + 1 } := by
          intro pre rest m ts hpc hst
          simpa [toOperandT] using step_castU128 (pre := pre) (rest := rest)
            (a := y) (t := ts) (m := m) hpc hst
        have hok := compose_unary_sound_ok (c := compileT a) (ins := .castU128)
          (oc := .u64 y) (res := toOperandT (.inr (U128.ofU64 y)))
          (by simpa [toOperandT] using codeSound_of_tsound iha.1 ha) hstep pre rest m hpc
        simpa [compileT] using hok
    · intro hev pre rest m hpc
      cases ha : evalT a with
      | none =>
        have herr := compose_unary_none (c := compileT a) (ins := .castU128)
          (codeSound_none_of_toverflows iha.2 ha) pre rest m hpc
        simpa only [compileT, List.append_assoc] using herr
      | some x =>
        obtain ⟨y, rfl⟩ := evalT_type a x ha
        simp [evalT, ha] at hev
  | castU128ToU64 a iha =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨y, rfl⟩ := evalT_type a x ha
        have hv : v = .inl (U128.toU64 y) := by
          have h := hev
          simp only [evalT, ha] at h
          injection h with h'
          exact h'.symm
        rw [hv]
        have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
            m.pc = pre.length → m.stack = .u128 y :: ts →
            step (pre ++ .castU64 :: rest) m =
              .yield { m with stack := toOperandT (.inl (U128.toU64 y)) :: ts,
                              pc := m.pc + 1 } := by
          intro pre rest m ts hpc hst
          simpa [toOperandT] using step_castU64 (pre := pre) (rest := rest)
            (a := y) (t := ts) (m := m) hpc hst
        have hok := compose_unary_sound_ok (c := compileT a) (ins := .castU64)
          (oc := .u128 y) (res := toOperandT (.inl (U128.toU64 y)))
          (by simpa [toOperandT] using codeSound_of_tsound iha.1 ha) hstep pre rest m hpc
        simpa [compileT] using hok
    · intro hev pre rest m hpc
      cases ha : evalT a with
      | none =>
        have herr := compose_unary_none (c := compileT a) (ins := .castU64)
          (codeSound_none_of_toverflows iha.2 ha) pre rest m hpc
        simpa only [compileT, List.append_assoc] using herr
      | some x =>
        obtain ⟨y, rfl⟩ := evalT_type a x ha
        simp [evalT, ha] at hev
  | add64 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hov : x + y < x
          · simp [evalT, ha, hb, hov] at hev
          · have hv : v = .inl (x + y) := by
              have h := hev
              simp only [evalT, ha, hb, hov, ite_false] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                step (pre ++ .add :: rest) m =
                  .yield { m with stack := toOperandT (.inl (x + y)) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hov, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .add64 a b) (ins := .add)
              (x := .inl x) (y := .inl y) (v := .inl (x + y))
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
    · refine tbinop_sound_none (a := a) (b := b) (e := .add64 a b) (ins := .add)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hov : xa + ya < xa := by
        by_cases h : xa + ya < xa
        · exact h
        · have h' := hnone
          simp [evalT, heva, hevb, h] at h'
      have hst' : m.stack = .u64 ya :: .u64 xa :: ts := hst
      have h := step_add (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hov]
  | sub64 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hlt : x < y
          · simp [evalT, ha, hb, hlt] at hev
          · have hv : v = .inl (x - y) := by
              have h := hev
              simp only [evalT, ha, hb, hlt, ite_false] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                step (pre ++ .sub :: rest) m =
                  .yield { m with stack := toOperandT (.inl (x - y)) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hlt, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .sub64 a b) (ins := .sub)
              (x := .inl x) (y := .inl y) (v := .inl (x - y))
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
    · refine tbinop_sound_none (a := a) (b := b) (e := .sub64 a b) (ins := .sub)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hlt : xa < ya := by
        by_cases h : xa < ya
        · exact h
        · have h' := hnone
          simp [evalT, heva, hevb, h] at h'
      have hst' : m.stack = .u64 ya :: .u64 xa :: ts := hst
      have h := step_sub (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hlt]
  | mul64 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          cases hx0 : (x == 0) with
          | true =>
            have hv : v = .inl 0 := by
              have h := hev
              simp only [evalT, ha, hb, hx0, ite_true] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                step (pre ++ .mul :: rest) m =
                  .yield { m with stack := toOperandT (.inl 0) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hx0, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .mul64 a b) (ins := .mul)
              (x := .inl x) (y := .inl y) (v := .inl 0)
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
          | false =>
            cases hq : ((x * y) / x == y) with
            | true =>
              have hv : v = .inl (x * y) := by
                have h := hev
                simp only [evalT, ha, hb, hx0, hq, ite_true] at h
                injection h with h'
                exact h'.symm
              rw [hv]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .mul :: rest) m =
                    .yield { m with stack := toOperandT (.inl (x * y)) :: ts,
                                    pc := m.pc + 1 } := by
                intro pre rest m ts hpc hst
                have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]
                simp [hx0, hq, toOperandT]
              exact tbinop_sound_ok (a := a) (b := b) (e := .mul64 a b) (ins := .mul)
                (x := .inl x) (y := .inl y) (v := .inl (x * y))
                iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
            | false => simp [evalT, ha, hb, hx0, hq] at hev
    · refine tbinop_sound_none (a := a) (b := b) (e := .mul64 a b) (ins := .mul)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hx0 : (xa == 0) = false := by
        cases hx : (xa == 0) with
        | true =>
          have h' := hnone
          simp [evalT, heva, hevb, hx] at h'
        | false => rfl
      have hq : ((xa * ya) / xa == ya) = false := by
        cases hqx : ((xa * ya) / xa == ya) with
        | true =>
          have h' := hnone
          simp [evalT, heva, hevb, hx0, hqx] at h'
        | false => rfl
      have hst' : m.stack = .u64 ya :: .u64 xa :: ts := hst
      have h := step_mul (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hx0, hq]
  | div64 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hy : y = 0
          · simp [evalT, ha, hb, hy] at hev
          · have hv : v = .inl (x / y) := by
              have h := hev
              simp only [evalT, ha, hb, hy, ite_false] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                step (pre ++ .div :: rest) m =
                  .yield { m with stack := toOperandT (.inl (x / y)) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hy, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .div64 a b) (ins := .div)
              (x := .inl x) (y := .inl y) (v := .inl (x / y))
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
    · refine tbinop_sound_none (a := a) (b := b) (e := .div64 a b) (ins := .div)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hy0 : ya = 0 := by
        by_cases h : ya = 0
        · exact h
        · have h' := hnone
          simp [evalT, heva, hevb, h] at h'
      have hst' : m.stack = .u64 ya :: .u64 xa :: ts := hst
      have h := step_div (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hy0]
  | add128 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hov : U128.addOverflow x y = true
          · simp [evalT, ha, hb, hov] at hev
          · have hv : v = .inr (U128.add x y) := by
              have h := hev
              simp only [evalT, ha, hb, hov, Bool.false_eq_true, ite_false] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u128 y :: .u128 x :: ts →
                step (pre ++ .add :: rest) m =
                  .yield { m with stack := toOperandT (.inr (U128.add x y)) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_add128 (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hov, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .add128 a b) (ins := .add)
              (x := .inr x) (y := .inr y) (v := .inr (U128.add x y))
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
    · refine tbinop_sound_none (a := a) (b := b) (e := .add128 a b) (ins := .add)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hov : U128.addOverflow xa ya = true := by
        cases h : U128.addOverflow xa ya with
        | true => rfl
        | false =>
          have h' := hnone
          simp [evalT, heva, hevb, h] at h'
      have hst' : m.stack = .u128 ya :: .u128 xa :: ts := hst
      have h := step_add128 (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hov]
  | sub128 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hov : U128.subOverflow x y = true
          · simp [evalT, ha, hb, hov] at hev
          · have hv : v = .inr (U128.sub x y) := by
              have h := hev
              simp only [evalT, ha, hb, hov, Bool.false_eq_true, ite_false] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u128 y :: .u128 x :: ts →
                step (pre ++ .sub :: rest) m =
                  .yield { m with stack := toOperandT (.inr (U128.sub x y)) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_sub128 (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hov, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .sub128 a b) (ins := .sub)
              (x := .inr x) (y := .inr y) (v := .inr (U128.sub x y))
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
    · refine tbinop_sound_none (a := a) (b := b) (e := .sub128 a b) (ins := .sub)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hov : U128.subOverflow xa ya = true := by
        cases h : U128.subOverflow xa ya with
        | true => rfl
        | false =>
          have h' := hnone
          simp [evalT, heva, hevb, h] at h'
      have hst' : m.stack = .u128 ya :: .u128 xa :: ts := hst
      have h := step_sub128 (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hov]
  | mul128 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hx0 : x = 0
          · have hv : v = .inr 0 := by
              have h := hev
              simp only [evalT, ha, hb, hx0, ite_true] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u128 y :: .u128 x :: ts →
                step (pre ++ .mul :: rest) m =
                  .yield { m with stack := toOperandT (.inr 0) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_mul128 (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hx0, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .mul128 a b) (ins := .mul)
              (x := .inr x) (y := .inr y) (v := .inr 0)
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
          · by_cases hq : U128.div (U128.mul x y) x = y
            · have hv : v = .inr (U128.mul x y) := by
                have h := hev
                simp only [evalT, ha, hb, hx0, hq, ite_true] at h
                injection h with h'
                exact h'.symm
              rw [hv]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u128 y :: .u128 x :: ts →
                  step (pre ++ .mul :: rest) m =
                    .yield { m with stack := toOperandT (.inr (U128.mul x y)) :: ts,
                                    pc := m.pc + 1 } := by
                intro pre rest m ts hpc hst
                have h := step_mul128 (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]
                simp [hx0, hq, toOperandT]
              exact tbinop_sound_ok (a := a) (b := b) (e := .mul128 a b) (ins := .mul)
                (x := .inr x) (y := .inr y) (v := .inr (U128.mul x y))
                iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
            · simp [evalT, ha, hb, hx0, hq] at hev
    · refine tbinop_sound_none (a := a) (b := b) (e := .mul128 a b) (ins := .mul)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hx0 : xa ≠ 0 := by
        intro h0
        have h' := hnone
        simp [evalT, heva, hevb, h0] at h'
      have hq : ¬ U128.div (U128.mul xa ya) xa = ya := by
        intro hq
        have h' := hnone
        simp [evalT, heva, hevb, hx0, hq] at h'
      have hst' : m.stack = .u128 ya :: .u128 xa :: ts := hst
      have h := step_mul128 (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hx0, hq]
  | div128 a b iha ihb =>
    constructor
    · intro v hev pre rest m hpc
      cases ha : evalT a with
      | none => simp [evalT, ha] at hev
      | some x =>
        obtain ⟨x, rfl⟩ := evalT_type a x ha
        cases hb : evalT b with
        | none => simp [evalT, ha, hb] at hev
        | some y =>
          obtain ⟨y, rfl⟩ := evalT_type b y hb
          by_cases hy : y = 0
          · simp [evalT, ha, hb, hy] at hev
          · have hv : v = .inr (U128.div x y) := by
              have h := hev
              simp only [evalT, ha, hb, hy, ite_false] at h
              injection h with h'
              exact h'.symm
            rw [hv]
            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                m.pc = pre.length → m.stack = .u128 y :: .u128 x :: ts →
                step (pre ++ .div :: rest) m =
                  .yield { m with stack := toOperandT (.inr (U128.div x y)) :: ts,
                                  pc := m.pc + 1 } := by
              intro pre rest m ts hpc hst
              have h := step_div128 (pre := pre) (rest := rest) (a := x) (b := y)
                (t := ts) (m := m) hpc hst
              rw [h]
              simp [hy, toOperandT]
            exact tbinop_sound_ok (a := a) (b := b) (e := .div128 a b) (ins := .div)
              (x := .inr x) (y := .inr y) (v := .inr (U128.div x y))
              iha.1 ihb.1 ha hb rfl hstep pre rest m hpc
    · refine tbinop_sound_none (a := a) (b := b) (e := .div128 a b) (ins := .div)
        iha.1 ihb.1 iha.2 ihb.2 rfl ?_
      intro x y heva hevb hnone pre rest m ts hpc hst
      obtain ⟨xa, rfl⟩ := evalT_type a x heva
      obtain ⟨ya, rfl⟩ := evalT_type b y hevb
      have hy0 : ya = 0 := by
        by_cases h : ya = 0
        · exact h
        · have h' := hnone
          simp [evalT, heva, hevb, h] at h'
      have hst' : m.stack = .u128 ya :: .u128 xa :: ts := hst
      have h := step_div128 (pre := pre) (rest := rest) (a := xa) (b := ya)
        (t := ts) (m := m) hpc hst'
      rw [h]; simp [hy0]

theorem compileT_sound_ok {t : TTy} (e : TExpr t) : TSound e := (compileT_verified e).1
theorem compileT_sound_overflow {t : TTy} (e : TExpr t) : TOverflows e := (compileT_verified e).2

theorem compileT_sound {t : TTy} (e : TExpr t) :
    ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
      match evalT e with
      | some v =>
        cRun (pre ++ compileT e ++ rest) (compileT e).length m =
          some { m with pc := pre.length + (compileT e).length,
                        stack := toOperandT v :: m.stack }
      | none =>
        exec (pre ++ compileT e ++ rest) ((compileT e).length + 1) m =
          .err .arithmeticOverflow := by
  intro pre rest m hpc
  cases h : evalT e with
  | none => exact compileT_sound_overflow e h pre rest m hpc
  | some v => exact compileT_sound_ok e v h pre rest m hpc

/-- `exec` corollary for typed expressions with a trailing `ret`. -/
theorem compileT_sound_exec_ok {t : TTy} (e : TExpr t) (v : UInt64 ⊕ U128)
    (hev : evalT e = some v) (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    exec (pre ++ compileT e ++ .ret :: rest) ((compileT e).length + 1) m =
      .ok { m with pc := pre.length + (compileT e).length,
                    stack := toOperandT v :: m.stack } := by
  have hrun := compileT_sound_ok e v hev pre (.ret :: rest) m hpc
  let m' : M := { m with pc := pre.length + (compileT e).length, stack := toOperandT v :: m.stack }
  have hm'pc : m'.pc = (pre ++ compileT e).length := by
    simp [m', List.length_append]
  have hget : (pre ++ compileT e ++ .ret :: rest)[m'.pc]? = some .ret := by
    rw [hm'pc]
    exact getElem?_append_self
  have hstep : step (pre ++ compileT e ++ .ret :: rest) m' = .done m' := by
    simp only [step, hget]
  have hok := cRun_exec_ok (compileT e).length m m' m' hrun hstep
    ((compileT e).length + 1) (by omega)
  simpa [m'] using hok

theorem compileT_sound_exec_overflow {t : TTy} (e : TExpr t) (hev : evalT e = none)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length) :
    exec (pre ++ compileT e ++ .ret :: rest) ((compileT e).length + 1) m =
      .err .arithmeticOverflow := by
  exact compileT_sound_overflow e hev pre (.ret :: rest) m hpc

/-! ## Local variables, let bindings, and inline calls (extension) -/

open Kit

/-! ## Local variables and let bindings -/

/-- Source expressions with de Bruijn-indexed `u64` locals: `let` bindings compile to `stLoc`,
copied variables to `copyLoc`, and linear moves to `moveLoc`. -/
inductive LExpr where
  | const (n : UInt64)
  | var (i : Nat)
  | moveVar (i : Nat)
  | add (a b : LExpr)
  | sub (a b : LExpr)
  | mul (a b : LExpr)
  | div (a b : LExpr)
  | letE (v body : LExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Map a (possibly uninitialised) local slot value to a VM operand. -/
def toOperandOpt : Option UInt64 → Operand
  | some x => .u64 x
  | none => .uninit

/-- Read de Bruijn variable `i` (0 = most recently bound) from an oldest-first environment. -/
def readVar (env : List (Option UInt64)) (i : Nat) : Except Err UInt64 :=
  if i < env.length then
    match env[env.length - 1 - i]? with
    | some (some x) => .ok x
    | _ => .error (.moveAbort 0x20003)
  else .error (.moveAbort 0x20003)

/-- Evaluation with explicit local environment: `none` marks a moved (uninit) local. -/
def evalL : LExpr → List (Option UInt64) → Except Err (UInt64 × List (Option UInt64))
  | .const n, env => .ok (n, env)
  | .var i, env =>
      match readVar env i with
      | .ok x => .ok (x, env)
      | .error e => .error e
  | .moveVar i, env =>
      match readVar env i with
      | .ok x => .ok (x, env.set (env.length - 1 - i) none)
      | .error e => .error e
  | .add a b, env =>
      match evalL a env with
      | .error e => .error e
      | .ok (x, env1) =>
        match evalL b env1 with
        | .error e => .error e
        | .ok (y, env2) =>
            if x + y < x then .error .arithmeticOverflow else .ok (x + y, env2)
  | .sub a b, env =>
      match evalL a env with
      | .error e => .error e
      | .ok (x, env1) =>
        match evalL b env1 with
        | .error e => .error e
        | .ok (y, env2) =>
            if x < y then .error .arithmeticOverflow else .ok (x - y, env2)
  | .mul a b, env =>
      match evalL a env with
      | .error e => .error e
      | .ok (x, env1) =>
        match evalL b env1 with
        | .error e => .error e
        | .ok (y, env2) =>
            if x == 0 then .ok (0, env2)
            else if (x * y) / x == y then .ok (x * y, env2)
            else .error .arithmeticOverflow
  | .div a b, env =>
      match evalL a env with
      | .error e => .error e
      | .ok (x, env1) =>
        match evalL b env1 with
        | .error e => .error e
        | .ok (y, env2) =>
            if y = 0 then .error .arithmeticOverflow else .ok (x / y, env2)
  | .letE v body, env =>
      match evalL v env with
      | .error e => .error e
      | .ok (x, env1) =>
        match evalL body (env1 ++ [some x]) with
        | .error e => .error e
        | .ok (r, env2) => .ok (r, env2.take env.length)

/-- Maximal number of let-bound scratch slots a compiled expression needs beyond its depth. -/
def letDepth : LExpr → Nat
  | .const _ => 0
  | .var _ => 0
  | .moveVar _ => 0
  | .add a b => max (letDepth a) (letDepth b)
  | .sub a b => max (letDepth a) (letDepth b)
  | .mul a b => max (letDepth a) (letDepth b)
  | .div a b => max (letDepth a) (letDepth b)
  | .letE v body => max (letDepth v) (1 + letDepth body)

/-- Compile an expression at context depth `depth` to Move local instructions. Returns `none`
for an unbound de Bruijn variable. -/
def compileL (depth : Nat) : LExpr → Option (List Ins)
  | .const n => some [.ldU64 n]
  | .var i => if i < depth then some [.copyLoc (depth - 1 - i)] else none
  | .moveVar i => if i < depth then some [.moveLoc (depth - 1 - i)] else none
  | .add a b => do
      let ca ← compileL depth a
      let cb ← compileL depth b
      some (ca ++ cb ++ [.add])
  | .sub a b => do
      let ca ← compileL depth a
      let cb ← compileL depth b
      some (ca ++ cb ++ [.sub])
  | .mul a b => do
      let ca ← compileL depth a
      let cb ← compileL depth b
      some (ca ++ cb ++ [.mul])
  | .div a b => do
      let ca ← compileL depth a
      let cb ← compileL depth b
      some (ca ++ cb ++ [.div])
  | .letE v body => do
      let cv ← compileL depth v
      let cb ← compileL (depth + 1) body
      some (cv ++ [Ins.stLoc depth] ++ cb)

theorem evalL_length : ∀ (e : LExpr) (env : List (Option UInt64)) (v : UInt64)
    (env' : List (Option UInt64)),
    evalL e env = .ok (v, env') → env'.length = env.length := by
  intro e
  induction e with
  | const n => intro env v env' h; simp only [evalL, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
  | var i =>
    intro env v env' h
    unfold evalL at h
    cases hr : readVar env i with
    | error e => rw [hr] at h; simp at h
    | ok x =>
      rw [hr] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | moveVar i =>
    intro env v env' h
    unfold evalL at h
    cases hr : readVar env i with
    | error e => rw [hr] at h; simp at h
    | ok x =>
      rw [hr] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact List.length_set
  | add a b iha ihb =>
    intro env v env' h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp at h
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp at h
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          rw [ihb env1 y env2 hb, iha env x env1 ha]
  | sub a b iha ihb =>
    intro env v env' h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp at h
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp at h
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          rw [ihb env1 y env2 hb, iha env x env1 ha]
  | mul a b iha ihb =>
    intro env v env' h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp at h
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp at h
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          rw [ihb env1 y env2 hb, iha env x env1 ha]
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            rw [ihb env1 y env2 hb, iha env x env1 ha]
          · simp at h
  | div a b iha ihb =>
    intro env v env' h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp at h
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp at h
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          rw [ihb env1 y env2 hb, iha env x env1 ha]
  | letE v body ihv ihb =>
    intro env r env' h
    unfold evalL at h
    cases hv : evalL v env with
    | error e => simp only [hv] at h; simp at h
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [hv] at h
      cases hb : evalL body (env1 ++ [some x]) with
      | error e => simp only [hb] at h; simp at h
      | ok q =>
        rcases q with ⟨r', env2⟩
        simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h1 := ihv env x env1 hv
        have h2 := ihb (env1 ++ [some x]) r' env2 hb
        simp only [List.length_append, List.length_singleton] at h2
        rw [List.length_take, h2, h1]
        simp

theorem readVar_err (env : List (Option UInt64)) (i : Nat) (e : Err)
    (h : readVar env i = .error e) : e = .moveAbort 0x20003 := by
  unfold readVar at h
  split at h
  · split at h
    · simp at h
    · simp only [Except.error.injEq] at h; exact h.symm
  · simp only [Except.error.injEq] at h; exact h.symm

/-- Local evaluation only reports genuine VM errors, never fuel exhaustion. -/
theorem evalL_err_ne_fuel : ∀ (e : LExpr) (env : List (Option UInt64)) (err : Err),
    evalL e env = .error err → err ≠ .moveAbort 0xf0001 := by
  intro e
  induction e with
  | const n => intro env err h; simp [evalL] at h
  | var i =>
    intro env err h
    unfold evalL at h
    cases hr : readVar env i with
    | error e =>
      simp only [hr, Except.error.injEq] at h
      subst h
      have he := readVar_err env i e hr
      subst he
      decide
    | ok x => simp only [hr] at h; simp at h
  | moveVar i =>
    intro env err h
    unfold evalL at h
    cases hr : readVar env i with
    | error e =>
      simp only [hr, Except.error.injEq] at h
      subst h
      have he := readVar_err env i e hr
      subst he
      decide
    | ok x => simp only [hr] at h; simp at h
  | add a b iha ihb =>
    intro env err h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp only [Except.error.injEq] at h; subst h; exact iha env e ha
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp only [Except.error.injEq] at h; subst h; exact ihb env1 e hb
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h; split at h
        · simp only [Except.error.injEq] at h; subst h; decide
        · simp at h
  | sub a b iha ihb =>
    intro env err h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp only [Except.error.injEq] at h; subst h; exact iha env e ha
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp only [Except.error.injEq] at h; subst h; exact ihb env1 e hb
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h; split at h
        · simp only [Except.error.injEq] at h; subst h; decide
        · simp at h
  | mul a b iha ihb =>
    intro env err h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp only [Except.error.injEq] at h; subst h; exact iha env e ha
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp only [Except.error.injEq] at h; subst h; exact ihb env1 e hb
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h; split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.error.injEq] at h; subst h; decide
  | div a b iha ihb =>
    intro env err h
    unfold evalL at h
    cases ha : evalL a env with
    | error e => simp only [ha] at h; simp only [Except.error.injEq] at h; subst h; exact iha env e ha
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [ha] at h
      cases hb : evalL b env1 with
      | error e => simp only [hb] at h; simp only [Except.error.injEq] at h; subst h; exact ihb env1 e hb
      | ok q =>
        rcases q with ⟨y, env2⟩
        simp only [hb] at h; split at h
        · simp only [Except.error.injEq] at h; subst h; decide
        · simp at h
  | letE v body ihv ihb =>
    intro env err h
    unfold evalL at h
    cases hv : evalL v env with
    | error e => simp only [hv] at h; simp only [Except.error.injEq] at h; subst h; exact ihv env e hv
    | ok p =>
      rcases p with ⟨x, env1⟩
      simp only [hv] at h
      cases hb : evalL body (env1 ++ [some x]) with
      | error e => simp only [hb, Except.error.injEq] at h; subst h; exact ihb (env1 ++ [some x]) e hb
      | ok q => simp only [hb] at h; simp at h

/-! ### Local step lemmas -/

theorem step_copyLoc_u64 {pre rest : List Ins} {i : Nat} {x : UInt64} {m : M}
    (hpc : m.pc = pre.length) (hloc : m.locals[i]? = some (.u64 x)) :
    step (pre ++ .copyLoc i :: rest) m =
      .yield { m with stack := .u64 x :: m.stack, pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hloc]

theorem step_copyLoc_uninit {pre rest : List Ins} {i : Nat} {m : M}
    (hpc : m.pc = pre.length) (hloc : m.locals[i]? = some .uninit) :
    step (pre ++ .copyLoc i :: rest) m = .err (.moveAbort 0x20003) := by
  simp only [step, hpc, getElem?_append_self, hloc]

theorem step_moveLoc_u64 {pre rest : List Ins} {i : Nat} {x : UInt64} {m : M}
    (hpc : m.pc = pre.length) (hloc : m.locals[i]? = some (.u64 x)) :
    step (pre ++ .moveLoc i :: rest) m =
      .yield { m with stack := .u64 x :: m.stack, locals := m.locals.set i .uninit,
                      pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hloc]

theorem step_moveLoc_uninit {pre rest : List Ins} {i : Nat} {m : M}
    (hpc : m.pc = pre.length) (hloc : m.locals[i]? = some .uninit) :
    step (pre ++ .moveLoc i :: rest) m = .err (.moveAbort 0x20003) := by
  simp only [step, hpc, getElem?_append_self, hloc]

theorem step_stLoc_u64 {pre rest : List Ins} {i : Nat} {x : UInt64}
    {ts : List Operand} {m : M}
    (hpc : m.pc = pre.length) (hst : m.stack = .u64 x :: ts) :
    step (pre ++ .stLoc i :: rest) m =
      .yield { m with stack := ts, locals := m.locals.set i (.u64 x), pc := m.pc + 1 } := by
  simp only [step, hpc, getElem?_append_self, hst]

/-! ### Error monotonicity and local-state helpers -/

/-- Any genuine abort (not fuel exhaustion) is stable when extra fuel is supplied. -/
theorem exec_err_mono_gen {c : List Ins} {e : Err} (hne : e ≠ .moveAbort 0xf0001) :
    ∀ (F : Nat) (m : M), exec c F m = .err e →
      ∀ d : Nat, exec c (F + d) m = .err e := by
  intro F
  induction F with
  | zero =>
    intro m h d
    simp only [exec] at h
    injection h with he
    exact absurd he.symm hne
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
    | err e' =>
      simp only [exec, hst] at h
      injection h with he
      subst he
      rw [show F + 1 + d = (F + d) + 1 by omega]
      simp only [exec, hst]

theorem take_succ_set {α : Type} {l : List α} {i : Nat} {a : α} (h : i < l.length) :
    (l.set i a).take (i + 1) = l.take i ++ [a] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i),
      List.getElem?_set_self h]
  rfl

theorem get_of_take {env : List (Option UInt64)} {m : M} {slot : Nat}
    (htake : m.locals.take env.length = env.map toOperandOpt)
    (hslot : slot < env.length) :
    ∃ o : Option UInt64, env[slot]? = some o ∧ m.locals[slot]? = some (toOperandOpt o) := by
  have hmslot : m.locals[slot]? = (env.map toOperandOpt)[slot]? := by
    have h := congrArg (fun l : List Operand => l[slot]?) htake
    simp only [List.getElem?_take, hslot, ite_true] at h
    exact h
  have heq : env[slot]? = some env[slot] := by
    have hlen : slot < env.length := hslot
    exact List.getElem?_eq_getElem hlen
  have hmap : (env.map toOperandOpt)[slot]? = some (toOperandOpt env[slot]) := by
    rw [List.getElem?_map, heq]
    rfl
  exact ⟨env[slot], heq, hmslot.trans hmap⟩

/-- Exact-effect predicate for a local expression: success threads the local environment prefix,
failure reports the same VM error with exact abort code. -/
def LCodeSound (env : List (Option UInt64)) (need : Nat) (code : List Ins)
    (r : Except Err (UInt64 × List (Option UInt64))) : Prop :=
  match r with
  | .ok (v, env') =>
      ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
        env.length + need ≤ m.locals.length →
        m.locals.take env.length = env.map toOperandOpt →
        ∃ m', cRun (pre ++ code ++ rest) code.length m = some m' ∧
              m'.pc = pre.length + code.length ∧
              m'.stack = .u64 v :: m.stack ∧
              m'.locals.length = m.locals.length ∧
              m'.locals.take env'.length = env'.map toOperandOpt
  | .error e =>
      ∀ (pre rest : List Ins) (m : M), m.pc = pre.length →
        env.length + need ≤ m.locals.length →
        m.locals.take env.length = env.map toOperandOpt →
        exec (pre ++ code ++ rest) (code.length + 1) m = .err e

/-! ### Generic composition lemmas for local expressions -/

theorem lcompose_two_ok {env env1 env2 : List (Option UInt64)} {na nb : Nat}
    {ca cb : List Ins} {ins : Ins} {a b : LExpr} {x y v : UInt64}
    (ha : LCodeSound env na ca (.ok (x, env1)))
    (haOk : evalL a env = .ok (x, env1))
    (hb : LCodeSound env1 nb cb (.ok (y, env2)))
    (_hbOk : evalL b env1 = .ok (y, env2))
    (hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
      step (pre ++ ins :: rest) m =
        .yield { m with stack := .u64 v :: ts, pc := m.pc + 1 }) :
    LCodeSound env (max na nb) (ca ++ cb ++ [ins]) (.ok (v, env2)) := by
  intro pre rest m hpc hcap htake
  have haOK := ha pre (cb ++ ins :: rest) m hpc (by omega) htake
  rcases haOK with ⟨m1, haRun, hm1pc, hm1st, hm1len, hm1take⟩
  have hpc1 : m1.pc = (pre ++ ca).length := by
    rw [hm1pc]; simp [List.length_append]
  have henv1len : env1.length = env.length := evalL_length a env x env1 haOk
  have hcap1 : env1.length + nb ≤ m1.locals.length := by
    rw [hm1len, henv1len]; omega
  have hbOK := hb (pre ++ ca) (ins :: rest) m1 hpc1 hcap1 (by
    rw [hm1take])
  rcases hbOK with ⟨m2, hbRun, hm2pc, hm2st, hm2len, hm2take⟩
  have haRun' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) ca.length m = some m1 := by
    have h := haRun
    simpa only [List.append_assoc] using h
  have hbRun' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) cb.length m1 = some m2 := by
    have h := hbRun
    rw [List.append_assoc] at h
    simpa only [List.append_assoc] using h
  have hrun : cRun (pre ++ ca ++ cb ++ (ins :: rest)) (ca.length + cb.length) m = some m2 :=
    cRun_add ca.length cb.length m m1 m2 haRun' hbRun'
  have hm2pc' : m2.pc = (pre ++ ca ++ cb).length := by
    rw [hm2pc]; simp [List.length_append, Nat.add_assoc]
  have hm2st' : m2.stack = .u64 y :: .u64 x :: m.stack := by
    rw [hm2st, hm1st]
  have hstep' := hstep (pre ++ ca ++ cb) rest m2 m.stack hm2pc' hm2st'
  have hstepCanon : step (pre ++ ca ++ cb ++ (ins :: rest)) m2 =
      .yield { m2 with pc := pre.length + (ca.length + cb.length + 1),
                       stack := .u64 v :: m.stack } := by
    rw [← append_triple_step pre ca cb ins rest, hstep']
    congr 1
    simp [hm2pc, List.length_append, Nat.add_assoc]
  have hrunAll : cRun (pre ++ (ca ++ cb ++ [ins]) ++ rest)
      (ca.length + cb.length + 1) m =
        some { m2 with pc := pre.length + (ca.length + cb.length + 1),
                       stack := .u64 v :: m.stack } := by
    have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ cb ++ (ins :: rest) := by
      simp only [List.append_assoc, List.singleton_append]
    rw [hcode]
    have hrun1 := cRun_add (ca.length + cb.length) 1 m m2
      ({ m2 with pc := pre.length + (ca.length + cb.length + 1),
                 stack := .u64 v :: m.stack }) hrun (cRun_one hstepCanon)
    simpa only using hrun1
  refine ⟨{ m2 with pc := pre.length + (ca.length + cb.length + 1),
                    stack := .u64 v :: m.stack }, ?_, ?_, ?_, ?_, ?_⟩
  · have hlen : (ca ++ cb ++ [ins]).length = ca.length + cb.length + 1 := by
      simp [List.length_append, Nat.add_assoc]
    rw [hlen]
    exact hrunAll
  · simp [List.length_append, Nat.add_assoc]
  · rfl
  · exact hm2len.trans hm1len
  · exact hm2take

theorem lcompose_two_err_left {env : List (Option UInt64)} {e : Err} {na nb : Nat}
    {ca cb : List Ins} {ins : Ins}
    (ha : LCodeSound env na ca (.error e))
    (hne : e ≠ .moveAbort 0xf0001) :
    LCodeSound env (max na nb) (ca ++ cb ++ [ins]) (.error e) := by
  intro pre rest m hpc hcap htake
  have hlen : (ca ++ cb ++ [ins]).length + 1 = (ca.length + 1) + (cb.length + 1) := by
    simp [List.length_append]; omega
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest =
      pre ++ ca ++ (cb ++ ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  rw [hcode, hlen]
  have herr := ha pre (cb ++ ins :: rest) m hpc (by omega) htake
  exact exec_err_mono_gen hne (ca.length + 1) m herr (cb.length + 1)

theorem lcompose_two_err_right {env env1 : List (Option UInt64)} {e : Err} {na nb : Nat}
    {ca cb : List Ins} {ins : Ins} {a b : LExpr} {x : UInt64}
    (ha : LCodeSound env na ca (.ok (x, env1)))
    (haOk : evalL a env = .ok (x, env1))
    (hb : LCodeSound env1 nb cb (.error e))
    (_hbErr : evalL b env1 = .error e) (hne : e ≠ .moveAbort 0xf0001) :
    LCodeSound env (max na nb) (ca ++ cb ++ [ins]) (.error e) := by
  intro pre rest m hpc hcap htake
  have haOK := ha pre (cb ++ ins :: rest) m hpc (by omega) htake
  rcases haOK with ⟨m1, haRun, hm1pc, hm1st, hm1len, hm1take⟩
  have hpc1 : m1.pc = (pre ++ ca).length := by
    rw [hm1pc]; simp [List.length_append]
  have henv1len : env1.length = env.length := evalL_length a env x env1 haOk
  have hcap1 : env1.length + nb ≤ m1.locals.length := by
    rw [hm1len, henv1len]; omega
  have hbErr' := hb (pre ++ ca) (ins :: rest) m1 hpc1 hcap1 (by rw [hm1take])
  have hpad := exec_err_mono_gen hne (cb.length + 1) m1 hbErr' 1
  have haRun'' : cRun (pre ++ ca ++ (cb ++ ins :: rest)) ca.length m = some m1 := by
    simpa only [List.append_assoc] using haRun
  have hpad' : exec (pre ++ ca ++ (cb ++ ins :: rest)) (cb.length + 1 + 1) m1 = .err e := by
    simpa only [List.append_assoc] using hpad
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest =
      pre ++ ca ++ (cb ++ ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = ca.length + (cb.length + 1 + 1) := by
    simp [List.length_append]; omega
  rw [hcode, hfuel]
  exact (cRun_exec ca.length m m1 (cb.length + 1 + 1) haRun'').trans hpad'

theorem lcompose_two_step_abort {env env1 env2 : List (Option UInt64)} {na nb : Nat}
    {ca cb : List Ins} {ins : Ins} {a b : LExpr} {x y : UInt64}
    (ha : LCodeSound env na ca (.ok (x, env1)))
    (haOk : evalL a env = .ok (x, env1))
    (hb : LCodeSound env1 nb cb (.ok (y, env2)))
    (_hbOk : evalL b env1 = .ok (y, env2))
    (hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
      step (pre ++ ins :: rest) m = .err .arithmeticOverflow) :
    LCodeSound env (max na nb) (ca ++ cb ++ [ins]) (.error .arithmeticOverflow) := by
  intro pre rest m hpc hcap htake
  have haOK := ha pre (cb ++ ins :: rest) m hpc (by omega) htake
  rcases haOK with ⟨m1, haRun, hm1pc, hm1st, hm1len, hm1take⟩
  have hpc1 : m1.pc = (pre ++ ca).length := by
    rw [hm1pc]; simp [List.length_append]
  have henv1len : env1.length = env.length := evalL_length a env x env1 haOk
  have hcap1 : env1.length + nb ≤ m1.locals.length := by
    rw [hm1len, henv1len]; omega
  have hbOK := hb (pre ++ ca) (ins :: rest) m1 hpc1 hcap1 (by rw [hm1take])
  rcases hbOK with ⟨m2, hbRun, hm2pc, hm2st, hm2len, hm2take⟩
  have haRun' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) ca.length m = some m1 := by
    simpa only [List.append_assoc] using haRun
  have hbRun' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) cb.length m1 = some m2 := by
    rw [List.append_assoc] at hbRun
    simpa only [List.append_assoc] using hbRun
  have hrun : cRun (pre ++ ca ++ cb ++ (ins :: rest)) (ca.length + cb.length) m = some m2 :=
    cRun_add ca.length cb.length m m1 m2 haRun' hbRun'
  have hm2pc' : m2.pc = (pre ++ ca ++ cb).length := by
    rw [hm2pc]; simp [List.length_append, Nat.add_assoc]
  have hm2st' : m2.stack = .u64 y :: .u64 x :: m.stack := by rw [hm2st, hm1st]
  have hstep' := hstep (pre ++ ca ++ cb) rest m2 m.stack hm2pc' hm2st'
  have hstepCanon : step (pre ++ ca ++ cb ++ (ins :: rest)) m2 =
      .err .arithmeticOverflow := by
    rw [← append_triple_step pre ca cb ins rest]
    exact hstep'
  have herr2 : exec (pre ++ ca ++ cb ++ (ins :: rest)) 2 m2 =
      .err .arithmeticOverflow := by
    simp only [exec, hstepCanon]
  have hcomb := cRun_exec (ca.length + cb.length) m m2 2 hrun
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest =
      pre ++ ca ++ cb ++ (ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = (ca.length + cb.length) + 2 := by
    simp [List.length_append]; omega
  rw [hcode, hfuel, hcomb]
  exact herr2

theorem compileL_verified (e : LExpr) :
    ∀ (depth : Nat) (env : List (Option UInt64)) (code : List Ins),
      env.length = depth → compileL depth e = some code →
        LCodeSound env (letDepth e) code (evalL e env) := by
  induction e with
  | const n =>
    intro depth env code hlen hcomp
    simp only [compileL, Option.some.injEq] at hcomp
    subst hcomp
    simp only [LCodeSound, evalL, letDepth]
    intro pre rest m hpc hcap htake
    refine ⟨{ m with pc := pre.length + 1, stack := .u64 n :: m.stack }, ?_, ?_, ?_, ?_, ?_⟩
    · have hstep := step_ldU64 (pre := pre) (rest := rest) (n := n) (m := m) hpc
      have hrun := cRun_one hstep
      simpa [compileL, List.singleton_append, hpc] using hrun
    · simp
    · rfl
    · rfl
    · simpa using htake
  | var i =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    split at hcomp
    · rename_i hi
      simp only [Option.some.injEq] at hcomp
      subst hcomp
      have hlt : i < env.length := by omega
      have hidx : env.length - 1 - i = depth - 1 - i := by omega
      have hslot_lt : depth - 1 - i < env.length := by omega
      have heqslot : env[depth - 1 - i]? = some (env[depth - 1 - i]) :=
        List.getElem?_eq_getElem hslot_lt
      cases ho : env[depth - 1 - i] with
      | none =>
        have hreadN : readVar env i = .error (.moveAbort 0x20003) := by
          simp only [readVar, hlt, ite_true, hidx, heqslot, ho]
        simp only [LCodeSound, evalL, hreadN, letDepth]
        intro pre rest m hpc hcap htake
        obtain ⟨o, heqo, hloc⟩ := get_of_take htake hslot_lt
        have hoo : o = env[depth - 1 - i] := by
          have hs : some o = some (env[depth - 1 - i]) := heqo.symm.trans heqslot
          injection hs
        subst hoo
        have hlocU : m.locals[depth - 1 - i]? = some .uninit := by
          simpa [ho, toOperandOpt] using hloc
        have hstep := step_copyLoc_uninit (pre := pre) (rest := rest)
          (i := depth - 1 - i) (m := m) hpc hlocU
        have hcode : pre ++ [.copyLoc (depth - 1 - i)] ++ rest =
            pre ++ .copyLoc (depth - 1 - i) :: rest := by
          simp [List.append_assoc]
        rw [hcode, List.length_singleton]
        simp only [exec, hstep]
      | some x =>
        have hreadS : readVar env i = .ok x := by
          simp only [readVar, hlt, ite_true, hidx, heqslot, ho]
        simp only [LCodeSound, evalL, hreadS, letDepth]
        intro pre rest m hpc hcap htake
        obtain ⟨o, heqo, hloc⟩ := get_of_take htake hslot_lt
        have hoo : o = env[depth - 1 - i] := by
          have hs : some o = some (env[depth - 1 - i]) := heqo.symm.trans heqslot
          injection hs
        subst hoo
        have hlocU : m.locals[depth - 1 - i]? = some (.u64 x) := by
          simpa [ho, toOperandOpt] using hloc
        have hstep := step_copyLoc_u64 (pre := pre) (rest := rest)
          (i := depth - 1 - i) (x := x) (m := m) hpc hlocU
        have hrun := cRun_one hstep
        refine ⟨{ m with pc := pre.length + 1, stack := .u64 x :: m.stack }, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [List.singleton_append, hpc] using hrun
        · simp
        · rfl
        · rfl
        · simpa using htake
    · simp at hcomp
  | moveVar i =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    split at hcomp
    · rename_i hi
      simp only [Option.some.injEq] at hcomp
      subst hcomp
      have hlt : i < env.length := by omega
      have hidx : env.length - 1 - i = depth - 1 - i := by omega
      have hslot_lt : depth - 1 - i < env.length := by omega
      have heqslot : env[depth - 1 - i]? = some (env[depth - 1 - i]) :=
        List.getElem?_eq_getElem hslot_lt
      cases ho : env[depth - 1 - i] with
      | none =>
        have hreadN : readVar env i = .error (.moveAbort 0x20003) := by
          simp only [readVar, hlt, ite_true, hidx, heqslot, ho]
        simp only [LCodeSound, evalL, hreadN, letDepth]
        intro pre rest m hpc hcap htake
        obtain ⟨o, heqo, hloc⟩ := get_of_take htake hslot_lt
        have hoo : o = env[depth - 1 - i] := by
          have hs : some o = some (env[depth - 1 - i]) := heqo.symm.trans heqslot
          injection hs
        subst hoo
        have hlocU : m.locals[depth - 1 - i]? = some .uninit := by
          simpa [ho, toOperandOpt] using hloc
        have hstep := step_moveLoc_uninit (pre := pre) (rest := rest)
          (i := depth - 1 - i) (m := m) hpc hlocU
        have hcode : pre ++ [.moveLoc (depth - 1 - i)] ++ rest =
            pre ++ .moveLoc (depth - 1 - i) :: rest := by
          simp [List.append_assoc]
        rw [hcode, List.length_singleton]
        simp only [exec, hstep]
      | some x =>
        have hreadS : readVar env i = .ok x := by
          simp only [readVar, hlt, ite_true, hidx, heqslot, ho]
        simp only [LCodeSound, evalL, hreadS, letDepth]
        intro pre rest m hpc hcap htake
        obtain ⟨o, heqo, hloc⟩ := get_of_take htake hslot_lt
        have hoo : o = env[depth - 1 - i] := by
          have hs : some o = some (env[depth - 1 - i]) := heqo.symm.trans heqslot
          injection hs
        subst hoo
        have hlocU : m.locals[depth - 1 - i]? = some (.u64 x) := by
          simpa [ho, toOperandOpt] using hloc
        have hstep := step_moveLoc_u64 (pre := pre) (rest := rest)
          (i := depth - 1 - i) (x := x) (m := m) hpc hlocU
        have hrun := cRun_one hstep
        refine ⟨{ m with pc := pre.length + 1, stack := .u64 x :: m.stack,
                          locals := m.locals.set (depth - 1 - i) .uninit }, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [List.singleton_append, hpc] using hrun
        · simp
        · rfl
        · simp
        · have hlen' : (env.set (env.length - 1 - i) none).length = env.length := by simp
          have htake' : (m.locals.set (depth - 1 - i) .uninit).take
                (env.set (env.length - 1 - i) none).length =
              (env.set (env.length - 1 - i) none).map toOperandOpt := by
            rw [hlen', List.take_set, htake, List.map_set]
            rw [hidx]
            simp [toOperandOpt]
          simpa using htake'
    · simp at hcomp
  | add a b iha ihb =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    cases hca : compileL depth a with
    | none => simp [hca] at hcomp
    | some ca =>
      simp only [hca] at hcomp
      cases hcb : compileL depth b with
      | none => simp [hcb] at hcomp
      | some cb =>
        simp only [hcb] at hcomp
        simp at hcomp
        subst hcomp
        have haL := iha depth env ca hlen hca
        cases haE : evalL a env with
        | error e =>
          simp only [evalL, haE]
          have haErr : LCodeSound env (letDepth a) ca (.error e) := by
            simpa [haE] using haL
          have hne := evalL_err_ne_fuel a env e haE
          simpa [letDepth] using lcompose_two_err_left (ins := .add)
            (ca := ca) (cb := cb) (env := env) haErr hne
        | ok p =>
          rcases p with ⟨x, env1⟩
          simp only [evalL, haE]
          have henv1len : env1.length = depth := by
            have h := evalL_length a env x env1 haE
            omega
          have hbL := ihb depth env1 cb henv1len hcb
          cases hbE : evalL b env1 with
          | error e =>
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbErr : LCodeSound env1 (letDepth b) cb (.error e) := by
              simpa [hbE] using hbL
            have hne := evalL_err_ne_fuel b env1 e hbE
            simpa [letDepth] using lcompose_two_err_right (ins := .add)
              (ca := ca) (cb := cb) (env := env) (env1 := env1)
              haOk haE hbErr hbE hne
          | ok q =>
            rcases q with ⟨y, env2⟩
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbOk : LCodeSound env1 (letDepth b) cb (.ok (y, env2)) := by
              simpa [hbE] using hbL
            by_cases hov : x + y < x
            · simp only [hov, ite_true]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .add :: rest) m = .err .arithmeticOverflow := by
                intro pre rest m ts hpc hst
                have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hov]
              simpa [letDepth] using lcompose_two_step_abort (ins := .add)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                haOk haE hbOk hbE hstep
            · simp only [hov, ite_false]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .add :: rest) m =
                    .yield { m with stack := .u64 (x + y) :: ts, pc := m.pc + 1 } := by
                intro pre rest m ts hpc hst
                have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hov]
              simpa [letDepth] using lcompose_two_ok (ins := .add)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                (a := a) (b := b) (x := x) (y := y) (v := x + y)
                haOk haE hbOk hbE hstep
  | sub a b iha ihb =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    cases hca : compileL depth a with
    | none => simp [hca] at hcomp
    | some ca =>
      simp only [hca] at hcomp
      cases hcb : compileL depth b with
      | none => simp [hcb] at hcomp
      | some cb =>
        simp only [hcb] at hcomp
        simp at hcomp
        subst hcomp
        have haL := iha depth env ca hlen hca
        cases haE : evalL a env with
        | error e =>
          simp only [evalL, haE]
          have haErr : LCodeSound env (letDepth a) ca (.error e) := by
            simpa [haE] using haL
          have hne := evalL_err_ne_fuel a env e haE
          simpa [letDepth] using lcompose_two_err_left (ins := .sub)
            (ca := ca) (cb := cb) (env := env) haErr hne
        | ok p =>
          rcases p with ⟨x, env1⟩
          simp only [evalL, haE]
          have henv1len : env1.length = depth := by
            have h := evalL_length a env x env1 haE
            omega
          have hbL := ihb depth env1 cb henv1len hcb
          cases hbE : evalL b env1 with
          | error e =>
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbErr : LCodeSound env1 (letDepth b) cb (.error e) := by
              simpa [hbE] using hbL
            have hne := evalL_err_ne_fuel b env1 e hbE
            simpa [letDepth] using lcompose_two_err_right (ins := .sub)
              (ca := ca) (cb := cb) (env := env) (env1 := env1)
              haOk haE hbErr hbE hne
          | ok q =>
            rcases q with ⟨y, env2⟩
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbOk : LCodeSound env1 (letDepth b) cb (.ok (y, env2)) := by
              simpa [hbE] using hbL
            by_cases hov : x < y
            · simp only [hov, ite_true]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .sub :: rest) m = .err .arithmeticOverflow := by
                intro pre rest m ts hpc hst
                have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hov]
              simpa [letDepth] using lcompose_two_step_abort (ins := .sub)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                haOk haE hbOk hbE hstep
            · simp only [hov, ite_false]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .sub :: rest) m =
                    .yield { m with stack := .u64 (x - y) :: ts, pc := m.pc + 1 } := by
                intro pre rest m ts hpc hst
                have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hov]
              simpa [letDepth] using lcompose_two_ok (ins := .sub)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                (a := a) (b := b) (x := x) (y := y) (v := x - y)
                haOk haE hbOk hbE hstep
  | mul a b iha ihb =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    cases hca : compileL depth a with
    | none => simp [hca] at hcomp
    | some ca =>
      simp only [hca] at hcomp
      cases hcb : compileL depth b with
      | none => simp [hcb] at hcomp
      | some cb =>
        simp only [hcb] at hcomp
        simp at hcomp
        subst hcomp
        have haL := iha depth env ca hlen hca
        cases haE : evalL a env with
        | error e =>
          simp only [evalL, haE]
          have haErr : LCodeSound env (letDepth a) ca (.error e) := by
            simpa [haE] using haL
          have hne := evalL_err_ne_fuel a env e haE
          simpa [letDepth] using lcompose_two_err_left (ins := .mul)
            (ca := ca) (cb := cb) (env := env) haErr hne
        | ok p =>
          rcases p with ⟨x, env1⟩
          simp only [evalL, haE]
          have henv1len : env1.length = depth := by
            have h := evalL_length a env x env1 haE
            omega
          have hbL := ihb depth env1 cb henv1len hcb
          cases hbE : evalL b env1 with
          | error e =>
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbErr : LCodeSound env1 (letDepth b) cb (.error e) := by
              simpa [hbE] using hbL
            have hne := evalL_err_ne_fuel b env1 e hbE
            simpa [letDepth] using lcompose_two_err_right (ins := .mul)
              (ca := ca) (cb := cb) (env := env) (env1 := env1)
              haOk haE hbErr hbE hne
          | ok q =>
            rcases q with ⟨y, env2⟩
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbOk : LCodeSound env1 (letDepth b) cb (.ok (y, env2)) := by
              simpa [hbE] using hbL
            cases hx0 : (x == 0) with
            | true =>
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .mul :: rest) m =
                    .yield { m with stack := .u64 0 :: ts, pc := m.pc + 1 } := by
                intro pre rest m ts hpc hst
                have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hx0]
              simpa [letDepth] using lcompose_two_ok (ins := .mul)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                (a := a) (b := b) (x := x) (y := y) (v := 0)
                haOk haE hbOk hbE hstep
            | false =>
              cases hq : ((x * y) / x == y) with
              | true =>
                simp only [hq, ite_true]
                have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                    m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                    step (pre ++ .mul :: rest) m =
                      .yield { m with stack := .u64 (x * y) :: ts, pc := m.pc + 1 } := by
                  intro pre rest m ts hpc hst
                  have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                    (t := ts) (m := m) hpc hst
                  rw [h]; simp [hx0, hq]
                simpa [letDepth] using lcompose_two_ok (ins := .mul)
                  (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                  (a := a) (b := b) (x := x) (y := y) (v := x * y)
                  haOk haE hbOk hbE hstep
              | false =>
                simp only [hq, Bool.false_eq_true, ite_false]
                have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                    m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                    step (pre ++ .mul :: rest) m = .err .arithmeticOverflow := by
                  intro pre rest m ts hpc hst
                  have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                    (t := ts) (m := m) hpc hst
                  rw [h]; simp [hx0, hq]
                simpa [letDepth] using lcompose_two_step_abort (ins := .mul)
                  (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                  haOk haE hbOk hbE hstep
  | div a b iha ihb =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    cases hca : compileL depth a with
    | none => simp [hca] at hcomp
    | some ca =>
      simp only [hca] at hcomp
      cases hcb : compileL depth b with
      | none => simp [hcb] at hcomp
      | some cb =>
        simp only [hcb] at hcomp
        simp at hcomp
        subst hcomp
        have haL := iha depth env ca hlen hca
        cases haE : evalL a env with
        | error e =>
          simp only [evalL, haE]
          have haErr : LCodeSound env (letDepth a) ca (.error e) := by
            simpa [haE] using haL
          have hne := evalL_err_ne_fuel a env e haE
          simpa [letDepth] using lcompose_two_err_left (ins := .div)
            (ca := ca) (cb := cb) (env := env) haErr hne
        | ok p =>
          rcases p with ⟨x, env1⟩
          simp only [evalL, haE]
          have henv1len : env1.length = depth := by
            have h := evalL_length a env x env1 haE
            omega
          have hbL := ihb depth env1 cb henv1len hcb
          cases hbE : evalL b env1 with
          | error e =>
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbErr : LCodeSound env1 (letDepth b) cb (.error e) := by
              simpa [hbE] using hbL
            have hne := evalL_err_ne_fuel b env1 e hbE
            simpa [letDepth] using lcompose_two_err_right (ins := .div)
              (ca := ca) (cb := cb) (env := env) (env1 := env1)
              haOk haE hbErr hbE hne
          | ok q =>
            rcases q with ⟨y, env2⟩
            have haOk : LCodeSound env (letDepth a) ca (.ok (x, env1)) := by
              simpa [haE] using haL
            have hbOk : LCodeSound env1 (letDepth b) cb (.ok (y, env2)) := by
              simpa [hbE] using hbL
            by_cases hy : y = 0
            · simp only [hy, ite_true]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .div :: rest) m = .err .arithmeticOverflow := by
                intro pre rest m ts hpc hst
                have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hy]
              simpa [letDepth] using lcompose_two_step_abort (ins := .div)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                haOk haE hbOk hbE hstep
            · simp only [hy, ite_false]
              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                  step (pre ++ .div :: rest) m =
                    .yield { m with stack := .u64 (x / y) :: ts, pc := m.pc + 1 } := by
                intro pre rest m ts hpc hst
                have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                  (t := ts) (m := m) hpc hst
                rw [h]; simp [hy]
              simpa [letDepth] using lcompose_two_ok (ins := .div)
                (ca := ca) (cb := cb) (env := env) (env1 := env1) (env2 := env2)
                (a := a) (b := b) (x := x) (y := y) (v := x / y)
                haOk haE hbOk hbE hstep
  | letE v body ihv ihb =>
    intro depth env code hlen hcomp
    simp only [compileL] at hcomp
    cases hcv : compileL depth v with
    | none => simp [hcv] at hcomp
    | some cv =>
      simp only [hcv] at hcomp
      cases hcb : compileL (depth + 1) body with
      | none => simp [hcb] at hcomp
      | some cbody =>
        simp only [hcb] at hcomp
        simp at hcomp
        subst hcomp
        have hvL := ihv depth env cv hlen hcv
        have hbodyL : ∀ (envB : List (Option UInt64)), envB.length = depth + 1 →
            LCodeSound envB (letDepth body) cbody (evalL body envB) := by
          intro envB hB
          exact ihb (depth + 1) envB cbody hB hcb
        cases hvE : evalL v env with
        | error e =>
          simp only [evalL, hvE]
          have hvErr : LCodeSound env (letDepth v) cv (.error e) := by
            simpa [hvE] using hvL
          have hne := evalL_err_ne_fuel v env e hvE
          intro pre rest m hpc hcap htake
          simp only [letDepth] at hcap
          have herr := hvErr pre (Ins.stLoc depth :: (cbody ++ rest)) m hpc (by omega) htake
          have hpad := exec_err_mono_gen hne (cv.length + 1) m herr (cbody.length + 1)
          have hcode : pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest =
              pre ++ cv ++ (Ins.stLoc depth :: (cbody ++ rest)) := by
            simp only [List.append_assoc, List.cons_append]
          have hfuel : (cv ++ Ins.stLoc depth :: cbody).length + 1 =
              (cv.length + 1) + (cbody.length + 1) := by
            simp [List.length_append]; omega
          rw [hfuel, hcode]
          exact hpad
        | ok p =>
          rcases p with ⟨x, env1⟩
          simp only [evalL, hvE]
          have hvOk : LCodeSound env (letDepth v) cv (.ok (x, env1)) := by
            simpa [hvE] using hvL
          have henv1len : env1.length = depth := by
            have h := evalL_length v env x env1 hvE
            omega
          have hlenB : (env1 ++ [some x]).length = depth + 1 := by
            simp [henv1len]
          have hbody := hbodyL (env1 ++ [some x]) hlenB
          cases hbE : evalL body (env1 ++ [some x]) with
          | error e =>
            have hbodyErr : LCodeSound (env1 ++ [some x]) (letDepth body) cbody (.error e) := by
              simpa [hbE] using hbody
            intro pre rest m hpc hcap htake
            simp only [letDepth] at hcap
            have hcode : pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest =
                pre ++ cv ++ (Ins.stLoc depth :: (cbody ++ rest)) := by
              simp only [List.append_assoc, List.cons_append]
            have hvRun := hvOk pre (Ins.stLoc depth :: (cbody ++ rest)) m hpc (by omega) htake
            rcases hvRun with ⟨m1, hrunCV, hm1pc, hm1st, hm1len, hm1take⟩
            have hrunCV' : cRun (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest)
                cv.length m = some m1 := by
              rw [hcode]; exact hrunCV
            have hpc1 : m1.pc = (pre ++ cv).length := by
              rw [hm1pc]; simp [List.length_append]
            have hcapSt : depth < m1.locals.length := by
              rw [hm1len]; rw [hlen] at hcap
              have hmax := Nat.le_max_right (letDepth v) (1 + letDepth body)
              omega
            have hstStep := step_stLoc_u64 (pre := pre ++ cv) (rest := cbody ++ rest)
              (i := depth) (x := x) (ts := m.stack) (m := m1) hpc1 hm1st
            let m2 : M := { m1 with stack := m.stack,
                                      locals := m1.locals.set depth (.u64 x),
                                      pc := m1.pc + 1 }
            have hstStep' : step (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest) m1 =
                .yield m2 := by
              rw [hcode]
              simpa [List.append_assoc, m2] using hstStep
            have hrunSt : cRun (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest) 1 m1 =
                some m2 := cRun_one hstStep'
            have hrunPrefix := cRun_add cv.length 1 m m1 m2 hrunCV' hrunSt
            have hpc2 : m2.pc = (pre ++ cv ++ [Ins.stLoc depth]).length := by
              simp [m2, hm1pc, Nat.add_assoc]
            have hm2len : m2.locals.length = m.locals.length := by
              simp [m2, hm1len]
            have hcapB : (env1 ++ [some x]).length + letDepth body ≤ m2.locals.length := by
              rw [hm2len]; rw [hlen] at hcap; have : (env1 ++ [some x]).length = depth + 1 := hlenB; rw [this]; omega
            have htakeB : m2.locals.take (env1 ++ [some x]).length =
                (env1 ++ [some x]).map toOperandOpt := by
              have htakeDepth : m1.locals.take depth = env1.map toOperandOpt := by
                rw [← henv1len]; exact hm1take
              have ht := take_succ_set (l := m1.locals) (i := depth) (a := .u64 x) hcapSt
              rw [hlenB]
              calc
                m2.locals.take (depth + 1) = (m1.locals.set depth (.u64 x)).take (depth + 1) := by
                  simp [m2]
                _ = m1.locals.take depth ++ [.u64 x] := ht
                _ = env1.map toOperandOpt ++ [.u64 x] := by rw [htakeDepth]
                _ = (env1 ++ [some x]).map toOperandOpt := by
                  simp [List.map_append, toOperandOpt]
            have hbodyErr' := hbodyErr (pre ++ cv ++ [Ins.stLoc depth]) rest m2 hpc2 hcapB htakeB
            have hfull : pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest =
                (pre ++ cv ++ [Ins.stLoc depth]) ++ cbody ++ rest := by
              simp only [List.append_assoc, List.singleton_append]
            have hbodyErr'' : exec (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest)
                (cbody.length + 1) m2 = .err e := by
              rw [hfull]; exact hbodyErr'
            have hfuel : (cv ++ Ins.stLoc depth :: cbody).length + 1 =
                (cv.length + 1) + (cbody.length + 1) := by
              simp [List.length_append]; omega
            rw [hfuel]
            exact (cRun_exec (cv.length + 1) m m2 (cbody.length + 1) hrunPrefix).trans hbodyErr''
          | ok q =>
            rcases q with ⟨r, env2⟩
            have hbodyOk : LCodeSound (env1 ++ [some x]) (letDepth body) cbody (.ok (r, env2)) := by
              simpa [hbE] using hbody
            intro pre rest m hpc hcap htake
            simp only [letDepth] at hcap
            have hcode : pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest =
                pre ++ cv ++ (Ins.stLoc depth :: (cbody ++ rest)) := by
              simp only [List.append_assoc, List.cons_append]
            have hvRun := hvOk pre (Ins.stLoc depth :: (cbody ++ rest)) m hpc (by omega) htake
            rcases hvRun with ⟨m1, hrunCV, hm1pc, hm1st, hm1len, hm1take⟩
            have hrunCV' : cRun (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest)
                cv.length m = some m1 := by
              rw [hcode]; exact hrunCV
            have hpc1 : m1.pc = (pre ++ cv).length := by
              rw [hm1pc]; simp [List.length_append]
            have hcapSt : depth < m1.locals.length := by
              rw [hm1len]; rw [hlen] at hcap
              have hmax := Nat.le_max_right (letDepth v) (1 + letDepth body)
              omega
            have hstStep := step_stLoc_u64 (pre := pre ++ cv) (rest := cbody ++ rest)
              (i := depth) (x := x) (ts := m.stack) (m := m1) hpc1 hm1st
            let m2 : M := { m1 with stack := m.stack,
                                      locals := m1.locals.set depth (.u64 x),
                                      pc := m1.pc + 1 }
            have hstStep' : step (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest) m1 =
                .yield m2 := by
              rw [hcode]
              simpa [List.append_assoc, m2] using hstStep
            have hrunSt : cRun (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest) 1 m1 =
                some m2 := cRun_one hstStep'
            have hrunPrefix := cRun_add cv.length 1 m m1 m2 hrunCV' hrunSt
            have hpc2 : m2.pc = (pre ++ cv ++ [Ins.stLoc depth]).length := by
              simp [m2, hm1pc, Nat.add_assoc]
            have hm2len : m2.locals.length = m.locals.length := by
              simp [m2, hm1len]
            have hcapB : (env1 ++ [some x]).length + letDepth body ≤ m2.locals.length := by
              rw [hm2len]; rw [hlen] at hcap; have : (env1 ++ [some x]).length = depth + 1 := hlenB; rw [this]; omega
            have htakeB : m2.locals.take (env1 ++ [some x]).length =
                (env1 ++ [some x]).map toOperandOpt := by
              have htakeDepth : m1.locals.take depth = env1.map toOperandOpt := by
                rw [← henv1len]; exact hm1take
              have ht := take_succ_set (l := m1.locals) (i := depth) (a := .u64 x) hcapSt
              rw [hlenB]
              calc
                m2.locals.take (depth + 1) = (m1.locals.set depth (.u64 x)).take (depth + 1) := by
                  simp [m2]
                _ = m1.locals.take depth ++ [.u64 x] := ht
                _ = env1.map toOperandOpt ++ [.u64 x] := by rw [htakeDepth]
                _ = (env1 ++ [some x]).map toOperandOpt := by
                  simp [List.map_append, toOperandOpt]
            have hbodyRun := hbodyOk (pre ++ cv ++ [Ins.stLoc depth]) rest m2 hpc2 hcapB htakeB
            rcases hbodyRun with ⟨m3, hrunBody, hm3pc, hm3st, hm3len, hm3take⟩
            have hfull : pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest =
                (pre ++ cv ++ [Ins.stLoc depth]) ++ cbody ++ rest := by
              simp only [List.append_assoc, List.singleton_append]
            have hrunBody' : cRun (pre ++ (cv ++ Ins.stLoc depth :: cbody) ++ rest)
                cbody.length m2 = some m3 := by
              rw [hfull]; exact hrunBody
            have hrunAll := cRun_add (cv.length + 1) cbody.length m m2 m3
              hrunPrefix hrunBody'
            have henv2len : env2.length = env1.length + 1 := by
              have h := evalL_length body (env1 ++ [some x]) r env2 hbE
              simpa using h
            have henv2len' : env2.length = depth + 1 := by
              rw [henv2len, henv1len]
            have henvOutLen : (env2.take env.length).length = env.length := by
              rw [List.length_take]
              have hle : env.length ≤ env2.length := by
                rw [henv2len', hlen]; omega
              rw [Nat.min_eq_left hle]
            have hm3len' : m3.locals.length = m.locals.length := by
              rw [hm3len, hm2len]
            have hm3takeOut : m3.locals.take (env2.take env.length).length =
                (env2.take env.length).map toOperandOpt := by
              calc
                m3.locals.take (env2.take env.length).length =
                    m3.locals.take env.length := by rw [henvOutLen]
                _ = (m3.locals.take env2.length).take env.length := by
                  rw [List.take_take]
                  have hle : env.length ≤ env2.length := by
                    rw [henv2len', hlen]; omega
                  rw [Nat.min_eq_left hle]
                _ = (env2.map toOperandOpt).take env.length := by rw [hm3take]
                _ = (env2.take env.length).map toOperandOpt := by
                  rw [← List.map_take]
            have hpcFinal : m3.pc = pre.length + (cv ++ Ins.stLoc depth :: cbody).length := by
              rw [hm3pc]
              simp [List.length_append]
              omega
            refine ⟨m3, ?_, hpcFinal, ?_, hm3len', ?_⟩
            · have hfuelLen : (cv ++ Ins.stLoc depth :: cbody).length =
                  cv.length + 1 + cbody.length := by
                simp [List.length_append]
                omega
              rw [hfuelLen]
              exact hrunAll
            · rw [hm3st, show m2.stack = m.stack from rfl]
            · simpa [List.length_append] using hm3takeOut


/-- Soundness of local-expression compilation at any context depth. -/
theorem compileL_sound (e : LExpr) :
    ∀ (depth : Nat) (env : List (Option UInt64)) (code : List Ins),
      env.length = depth → compileL depth e = some code →
        LCodeSound env (letDepth e) code (evalL e env) :=
  compileL_verified e

/-- Closed-expression soundness starting with an empty local environment. -/
theorem compileL_sound_closed (e : LExpr) (code : List Ins)
    (hcode : compileL 0 e = some code) :
    LCodeSound [] (letDepth e) code (evalL e []) :=
  compileL_verified e 0 [] code rfl hcode

/-- `exec` corollary for a closed local expression with a trailing `ret`. -/
theorem compileL_sound_exec_ok (e : LExpr) (code : List Ins)
    (hcode : compileL 0 e = some code) (v : UInt64) (env' : List (Option UInt64))
    (hev : evalL e [] = .ok (v, env'))
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length)
    (hcap : letDepth e ≤ m.locals.length) :
    ∃ m', cRun (pre ++ code ++ rest) code.length m = some m' ∧
      m'.pc = pre.length + code.length ∧
      m'.stack = .u64 v :: m.stack ∧
      m'.locals.length = m.locals.length ∧
      m'.locals.take env'.length = env'.map toOperandOpt := by
  have h := compileL_verified e 0 [] code rfl hcode
  rw [hev] at h
  exact h pre rest m hpc (by simpa using hcap) rfl

/-- `exec` corollary for a closed local expression's error case. -/
theorem compileL_sound_exec_error (e : LExpr) (code : List Ins)
    (hcode : compileL 0 e = some code) (err : Err)
    (hev : evalL e [] = .error err)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length)
    (hcap : letDepth e ≤ m.locals.length) :
    exec (pre ++ code ++ rest) (code.length + 1) m = .err err := by
  have h := compileL_verified e 0 [] code rfl hcode
  rw [hev] at h
  exact h pre rest m hpc (by simpa using hcap) rfl

/-! ### Concrete local examples -/

/-- `let x = 2 in x + 3` compiles to `ldU64 2; stLoc 0; copyLoc 0; ldU64 3; add`. -/
theorem compileL_let_add :
    compileL 0 (.letE (.const 2) (.add (.var 0) (.const 3))) =
      some [.ldU64 2, .stLoc 0, .copyLoc 0, .ldU64 3, .add] := rfl

theorem evalL_let_add :
    evalL (.letE (.const 2) (.add (.var 0) (.const 3))) [] = .ok (5, []) := rfl

/-- Shadowing uses de Bruijn indices: `let a = 1 in let b = 2 in b + a = 3`. -/
theorem compileL_shadow :
    compileL 0 (.letE (.const 1) (.letE (.const 2) (.add (.var 0) (.var 1)))) =
      some [.ldU64 1, .stLoc 0, .ldU64 2, .stLoc 1, .copyLoc 1, .copyLoc 0, .add] := rfl

theorem evalL_shadow :
    evalL (.letE (.const 1) (.letE (.const 2) (.add (.var 0) (.var 1)))) [] =
      .ok (3, []) := rfl

/-- Moving a local twice aborts with the VM's uninitialised-local code `0x20003`. -/
theorem evalL_double_move :
    evalL (.letE (.const 1) (.letE (.const 2)
      (.add (.moveVar 1) (.moveVar 1)))) [] = .error (.moveAbort 0x20003) := rfl

/-- Running the compiled `let x = 2 in x + 3` with a trailing `ret` pushes `5` at pc 5. -/
theorem execL_let_add :
    exec [.ldU64 2, .stLoc 0, .copyLoc 0, .ldU64 3, .add, .ret] 6 (callFnN 2 []) =
      .ok { (callFnN 2 []) with pc := 5, locals := [.u64 2, .uninit], stack := [.u64 5] } := by
  decide

/-! ## Named pure functions resolved by compile-time inlining -/

/-- Source expressions with named pure function calls. A `param i` is the `i`-th parameter of
the enclosing function definition. -/
inductive FExpr where
  | const (n : UInt64)
  | param (i : Nat)
  | add (a b : FExpr)
  | sub (a b : FExpr)
  | mul (a b : FExpr)
  | div (a b : FExpr)
  | call (name : String) (args : List FExpr)
  deriving Repr, Inhabited

/-- A named pure function with `arity` parameters and a body. -/
structure FDef where
  name : String
  arity : Nat
  body : FExpr
  deriving Repr, Inhabited

mutual
/-- Fueled evaluation of named pure functions with call-by-value arguments. `none` on
arithmetic overflow, division by zero, a missing definition, arity mismatch, an out-of-scope
parameter, or exhausted call fuel. -/
def evalF (prog : List FDef) : Nat → List UInt64 → FExpr → Option UInt64
  | _, _, .const n => some n
  | _, env, .param i => env[i]?
  | fuel, env, .add a b =>
      match evalF prog fuel env a, evalF prog fuel env b with
      | some x, some y => if x + y < x then none else some (x + y)
      | _, _ => none
  | fuel, env, .sub a b =>
      match evalF prog fuel env a, evalF prog fuel env b with
      | some x, some y => if x < y then none else some (x - y)
      | _, _ => none
  | fuel, env, .mul a b =>
      match evalF prog fuel env a, evalF prog fuel env b with
      | some x, some y =>
          if x == 0 then some 0
          else if (x * y) / x == y then some (x * y) else none
      | _, _ => none
  | fuel, env, .div a b =>
      match evalF prog fuel env a, evalF prog fuel env b with
      | some x, some y => if y = 0 then none else some (x / y)
      | _, _ => none
  | 0, _, .call _ _ => none
  | fuel + 1, env, .call name args =>
      match prog.find? (fun d => d.name == name) with
      | none => none
      | some d =>
          if args.length = d.arity then
            match evalArgs prog fuel env args with
            | some vals => evalF prog fuel vals d.body
            | none => none
          else none

/-- Evaluate a call's argument list left-to-right. -/
def evalArgs (prog : List FDef) (fuel : Nat) (env : List UInt64) :
    List FExpr → Option (List UInt64)
  | [] => some []
  | a :: as =>
      match evalF prog fuel env a with
      | none => none
      | some v =>
          match evalArgs prog fuel env as with
          | none => none
          | some vs => some (v :: vs)
end

/-! Compile a parameterised pure expression to `Spec.Ins`, using `param i` at local slot
`base + i` and allocating fresh call-argument locals from `next` upward. Returns the code and
the next free local slot. `none` for unresolved calls, arity mismatch, out-of-scope parameters or
exhausted call fuel. -/
mutual
def compileF (prog : List FDef) :
    Nat → Nat → Nat → Nat → FExpr → Option (List Ins × Nat)
  | _, _, _, next, .const n => some ([.ldU64 n], next)
  | _, arity, base, next, .param i =>
      if i < arity then some ([.copyLoc (base + i)], next) else none
  | fuel, arity, base, next, .add a b =>
      match compileF prog fuel arity base next a with
      | none => none
      | some (ca, n1) =>
          match compileF prog fuel arity base n1 b with
          | none => none
          | some (cb, n2) => some (ca ++ cb ++ [.add], n2)
  | fuel, arity, base, next, .sub a b =>
      match compileF prog fuel arity base next a with
      | none => none
      | some (ca, n1) =>
          match compileF prog fuel arity base n1 b with
          | none => none
          | some (cb, n2) => some (ca ++ cb ++ [.sub], n2)
  | fuel, arity, base, next, .mul a b =>
      match compileF prog fuel arity base next a with
      | none => none
      | some (ca, n1) =>
          match compileF prog fuel arity base n1 b with
          | none => none
          | some (cb, n2) => some (ca ++ cb ++ [.mul], n2)
  | fuel, arity, base, next, .div a b =>
      match compileF prog fuel arity base next a with
      | none => none
      | some (ca, n1) =>
          match compileF prog fuel arity base n1 b with
          | none => none
          | some (cb, n2) => some (ca ++ cb ++ [.div], n2)
  | 0, _, _, _, .call _ _ => none
  | fuel + 1, arity, base, next, .call name args =>
      match prog.find? (fun d => d.name == name) with
      | none => none
      | some d =>
          if args.length = d.arity then
            let scratch := next + args.length
            match compileArgs prog fuel arity base next scratch next args with
            | none => none
            | some (cargs, outArgs) =>
                match compileF prog fuel d.arity next outArgs d.body with
                | none => none
                | some (cbody, outBody) => some (cargs ++ cbody, outBody)
          else none

/-- Compile a call's argument list: each argument is evaluated at `scratch` (fresh temporaries),
then stored into the reserved parameter slots starting at `slot`; all arguments share the same
`scratch` because their stack effects are sequential. -/
def compileArgs (prog : List FDef) (fuel : Nat) (arity base next scratch : Nat)
    (slot : Nat) : List FExpr → Option (List Ins × Nat)
  | [] => some ([], scratch)
  | a :: as =>
      match compileF prog fuel arity base scratch a with
      | none => none
      | some (ca, out1) =>
          match compileArgs prog fuel arity base next scratch (slot + 1) as with
          | none => none
          | some (cas, outRest) => some (ca ++ [.stLoc slot] ++ cas, max out1 outRest)
end



/-- Structural induction over `FExpr` without recursing into call-argument lists (calls are
resolved with call fuel, not structurally). -/
theorem FExpr_ind {motive : FExpr → Prop}
    (hconst : ∀ n, motive (.const n))
    (hparam : ∀ i, motive (.param i))
    (hadd : ∀ a b, motive a → motive b → motive (.add a b))
    (hsub : ∀ a b, motive a → motive b → motive (.sub a b))
    (hmul : ∀ a b, motive a → motive b → motive (.mul a b))
    (hdiv : ∀ a b, motive a → motive b → motive (.div a b))
    (hcall : ∀ name args, motive (.call name args)) :
    ∀ e : FExpr, motive e := by
  intro e
  refine FExpr.rec (motive_1 := motive) (motive_2 := fun _ => True)
    hconst hparam hadd hsub hmul hdiv (fun name args _ => hcall name args) trivial ?_ e
  intro _ _ _ _; trivial

/-! ### Local-slot allocation bounds -/

theorem compileArgs_ge (prog : List FDef) (fuel : Nat)
    (hF : ∀ (e : FExpr) (arity base next : Nat) (code : List Ins) (out : Nat),
      compileF prog fuel arity base next e = some (code, out) → next ≤ out) :
    ∀ (args : List FExpr) (arity base next scratch slot : Nat) (code : List Ins) (out : Nat),
      compileArgs prog fuel arity base next scratch slot args = some (code, out) →
      scratch ≤ out := by
  intro args
  induction args with
  | nil =>
      intro arity base next scratch slot code out h
      simp only [compileArgs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Nat.le_refl _
  | cons a as _ih =>
      intro arity base next scratch slot code out h
      simp only [compileArgs] at h
      cases hca : compileF prog fuel arity base scratch a with
      | none => simp [hca] at h
      | some p =>
          rcases p with ⟨ca, out1⟩
          simp only [hca] at h
          cases hcs : compileArgs prog fuel arity base next scratch (slot + 1) as with
          | none => simp [hcs] at h
          | some q =>
              rcases q with ⟨cas, outRest⟩
              simp only [hcs, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have h1 : scratch ≤ out1 := hF a arity base scratch ca out1 hca
              exact Nat.le_trans h1 (Nat.le_max_left out1 outRest)

theorem compileF_ge (prog : List FDef) (fuel : Nat) :
    ∀ (e : FExpr) (arity base next : Nat) (code : List Ins) (out : Nat),
      compileF prog fuel arity base next e = some (code, out) → next ≤ out := by
  induction fuel with
  | zero =>
      intro e
      induction e using FExpr_ind with
      | hconst n =>
          intro arity base next code out h
          simp only [compileF, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | hparam i =>
          intro arity base next code out h
          simp only [compileF] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact Nat.le_refl _
          · simp at h
      | hadd a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hsub a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hmul a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hdiv a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hcall name args =>
          intro arity base next code out h
          simp [compileF] at h
  | succ f ihf =>
      intro e
      induction e using FExpr_ind with
      | hconst n =>
          intro arity base next code out h
          simp only [compileF, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | hparam i =>
          intro arity base next code out h
          simp only [compileF] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact Nat.le_refl _
          · simp at h
      | hadd a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hsub a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hmul a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hdiv a b iha ihb =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at h
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at h
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at h
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := iha arity base next ca n1 hca
                  have h2 := ihb arity base n1 cb n2 hcb
                  omega
      | hcall name args =>
          intro arity base next code out h
          simp only [compileF] at h
          cases hfind : prog.find? (fun d => d.name == name) with
          | none => simp [hfind] at h
          | some d =>
              simp only [hfind] at h
              split at h
              · rename_i harity
                cases hca : compileArgs prog f arity base next (next + args.length) next args with
                | none => simp [hca] at h
                | some qa =>
                    rcases qa with ⟨cargs, outArgs⟩
                    simp only [hca] at h
                    cases hcb : compileF prog f d.arity next outArgs d.body with
                    | none => simp [hcb] at h
                    | some qb =>
                        rcases qb with ⟨cbody, outBody⟩
                        simp only [hcb, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        have hArgsGe : next + args.length ≤ outArgs :=
                          compileArgs_ge prog f ihf args arity base next
                            (next + args.length) next cargs outArgs hca
                        have hBodyGe := ihf d.body d.arity next outArgs cbody outBody hcb
                        omega
              · simp at h


/-! ### Soundness of inline call compilation -/

/-- The parameter slots of a function body: `env` has length `arity` and lives in contiguous
local slots `base .. base + arity - 1`. -/
def FEnv (arity base : Nat) (env : List UInt64) (m : M) : Prop :=
  env.length = arity ∧
  ∀ (i : Nat) (v : UInt64), env[i]? = some v → m.locals[base + i]? = some (.u64 v)

theorem FEnv_get {arity base : Nat} {env : List UInt64} {m : M}
    (h : FEnv arity base env m) {i : Nat} {v : UInt64} (hi : i < arity)
    (hv : env[i]? = some v) : m.locals[base + i]? = some (.u64 v) := by
  have hi' : i < env.length := by rw [h.1]; exact hi
  exact h.2 i v hv

theorem FEnv_set_fresh {arity base : Nat} {env : List UInt64} {m : M}
    {s : Nat} {val : Operand} (h : FEnv arity base env m)
    (hba : base + arity ≤ s) :
    FEnv arity base env { m with locals := m.locals.set s val } := by
  constructor
  · exact h.1
  · intro i v hv
    have hi : i < arity := by
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv
      rw [h.1] at hi; exact hi
    have hne : s ≠ base + i := by omega
    rw [List.getElem?_set_ne hne]
    exact h.2 i v hv

/-- Exact-effect predicate for compiled pure expressions with local slots: `next` is the first
slot the code may write and `limit` bounds all slots it can touch (the compiler's final next-slot
counter); parameters `base .. base + arity - 1` lie in the untouched prefix `< next`. -/
def FCodeSound (arity base : Nat) (env : List UInt64) (next limit : Nat)
    (code : List Ins) (r : Option UInt64) : Prop :=
  match r with
  | some v =>
      ∀ (pre rest : List Ins) (m : M),
        m.pc = pre.length →
        FEnv arity base env m →
        base + arity ≤ next →
        next ≤ limit →
        m.locals.length ≥ limit →
        ∃ m',
          cRun (pre ++ code ++ rest) code.length m = some m' ∧
          m'.pc = pre.length + code.length ∧
          m'.stack = .u64 v :: m.stack ∧
          m'.locals.length = m.locals.length ∧
          m'.locals.take next = m.locals.take next ∧
          FEnv arity base env m'
  | none =>
      ∀ (pre rest : List Ins) (m : M),
        m.pc = pre.length →
        FEnv arity base env m →
        base + arity ≤ next →
        next ≤ limit →
        m.locals.length ≥ limit →
        exec (pre ++ code ++ rest) (code.length + 1) m = .err .arithmeticOverflow

theorem fcompose_two_ok {arity base : Nat} {env : List UInt64}
    {next limit nextB : Nat} {ca cb : List Ins} {ins : Ins} {x y v : UInt64}
    (ha : FCodeSound arity base env next limit ca (some x))
    (hb : FCodeSound arity base env nextB limit cb (some y))
    (hnextB : next ≤ nextB) (hnextBLim : nextB ≤ limit)
    (hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
      step (pre ++ ins :: rest) m =
        .yield { m with stack := .u64 v :: ts, pc := m.pc + 1 }) :
    FCodeSound arity base env next limit (ca ++ cb ++ [ins]) (some v) := by
  intro pre rest m hpc hF hba hnextLim hlen
  have haRun := ha pre (cb ++ ins :: rest) m hpc hF hba hnextLim hlen
  rcases haRun with ⟨m1, hrunA, hm1pc, hm1st, hm1len, hm1take, hm1F⟩
  have hpc1 : m1.pc = (pre ++ ca).length := by
    rw [hm1pc]; simp [List.length_append]
  have hbaB : base + arity ≤ nextB := Nat.le_trans hba hnextB
  have hlen1 : m1.locals.length ≥ limit := by rw [hm1len]; exact hlen
  have hbRun := hb (pre ++ ca) (ins :: rest) m1 hpc1 hm1F hbaB hnextBLim hlen1
  rcases hbRun with ⟨m2, hrunB, hm2pc, hm2st, hm2len, hm2takeB, hm2F⟩
  have hrunA' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) ca.length m = some m1 := by
    simpa only [List.append_assoc] using hrunA
  have hrunB' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) cb.length m1 = some m2 := by
    have h := hrunB
    rw [List.append_assoc] at h
    simpa only [List.append_assoc] using h
  have hrun : cRun (pre ++ ca ++ cb ++ (ins :: rest)) (ca.length + cb.length) m = some m2 :=
    cRun_add ca.length cb.length m m1 m2 hrunA' hrunB'
  have hm2pc' : m2.pc = (pre ++ ca ++ cb).length := by
    rw [hm2pc]; simp [List.length_append, Nat.add_assoc]
  have hm2st' : m2.stack = .u64 y :: .u64 x :: m.stack := by
    rw [hm2st, hm1st]
  have hstep' := hstep (pre ++ ca ++ cb) rest m2 m.stack hm2pc' hm2st'
  have hstepCanon : step (pre ++ ca ++ cb ++ (ins :: rest)) m2 =
      .yield { m2 with pc := pre.length + (ca.length + cb.length + 1),
                       stack := .u64 v :: m.stack } := by
    rw [← append_triple_step pre ca cb ins rest, hstep']
    congr 1
    simp [hm2pc, List.length_append, Nat.add_assoc]
  have hrunAll : cRun (pre ++ (ca ++ cb ++ [ins]) ++ rest)
      (ca.length + cb.length + 1) m =
        some { m2 with pc := pre.length + (ca.length + cb.length + 1),
                       stack := .u64 v :: m.stack } := by
    have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ cb ++ (ins :: rest) := by
      simp only [List.append_assoc, List.singleton_append]
    rw [hcode]
    have hrun1 := cRun_add (ca.length + cb.length) 1 m m2
      ({ m2 with pc := pre.length + (ca.length + cb.length + 1),
                 stack := .u64 v :: m.stack }) hrun (cRun_one hstepCanon)
    simpa only using hrun1
  have hm2takeNext : m2.locals.take next = m1.locals.take next := by
    calc
      m2.locals.take next = (m2.locals.take nextB).take next := by
        rw [List.take_take, Nat.min_eq_left hnextB]
      _ = (m1.locals.take nextB).take next := by rw [hm2takeB]
      _ = m1.locals.take next := by rw [List.take_take, Nat.min_eq_left hnextB]
  refine ⟨{ m2 with pc := pre.length + (ca.length + cb.length + 1),
                    stack := .u64 v :: m.stack }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlenCode : (ca ++ cb ++ [ins]).length = ca.length + cb.length + 1 := by
      simp [List.length_append, Nat.add_assoc]
    rw [hlenCode]
    exact hrunAll
  · simp [List.length_append, Nat.add_assoc]
  · rfl
  · exact hm2len.trans hm1len
  · exact hm2takeNext.trans hm1take
  · exact hm2F

theorem fcompose_two_left_none {arity base : Nat} {env : List UInt64}
    {next limit : Nat} {ca cb : List Ins} {ins : Ins}
    (ha : FCodeSound arity base env next limit ca none) :
    FCodeSound arity base env next limit (ca ++ cb ++ [ins]) none := by
  intro pre rest m hpc hF hba hnextLim hlen
  have hlenCode : (ca ++ cb ++ [ins]).length + 1 = (ca.length + 1) + (cb.length + 1) := by
    simp [List.length_append]; omega
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ (cb ++ ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  rw [hcode, hlenCode]
  have herr := ha pre (cb ++ ins :: rest) m hpc hF hba hnextLim hlen
  exact exec_err_mono_overflow (ca.length + 1) m herr (cb.length + 1)

theorem fcompose_two_right_none {arity base : Nat} {env : List UInt64}
    {next limit nextB : Nat} {ca cb : List Ins} {ins : Ins} {x : UInt64}
    (ha : FCodeSound arity base env next limit ca (some x))
    (hb : FCodeSound arity base env nextB limit cb none)
    (hnextB : next ≤ nextB) (hnextBLim : nextB ≤ limit) :
    FCodeSound arity base env next limit (ca ++ cb ++ [ins]) none := by
  intro pre rest m hpc hF hba hnextLim hlen
  have haRun := ha pre (cb ++ ins :: rest) m hpc hF hba hnextLim hlen
  rcases haRun with ⟨m1, hrunA, hm1pc, hm1st, hm1len, hm1take, hm1F⟩
  have hpc1 : m1.pc = (pre ++ ca).length := by
    rw [hm1pc]; simp [List.length_append]
  have hbaB : base + arity ≤ nextB := Nat.le_trans hba hnextB
  have hlen1 : m1.locals.length ≥ limit := by rw [hm1len]; exact hlen
  have hbErr := hb (pre ++ ca) (ins :: rest) m1 hpc1 hm1F hbaB hnextBLim hlen1
  have hpad := exec_err_mono_overflow (cb.length + 1) m1 hbErr 1
  have haRun' : cRun (pre ++ ca ++ (cb ++ ins :: rest)) ca.length m = some m1 := by
    simpa only [List.append_assoc] using hrunA
  have hpad' : exec (pre ++ ca ++ (cb ++ ins :: rest)) (cb.length + 1 + 1) m1 =
      .err .arithmeticOverflow := by
    simpa only [List.append_assoc] using hpad
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ (cb ++ ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = ca.length + (cb.length + 1 + 1) := by
    simp [List.length_append]; omega
  rw [hcode, hfuel]
  exact (cRun_exec ca.length m m1 (cb.length + 1 + 1) haRun').trans hpad'

theorem fcompose_two_step_abort {arity base : Nat} {env : List UInt64}
    {next limit nextB : Nat} {ca cb : List Ins} {ins : Ins} {x y : UInt64}
    (ha : FCodeSound arity base env next limit ca (some x))
    (hb : FCodeSound arity base env nextB limit cb (some y))
    (hnextB : next ≤ nextB) (hnextBLim : nextB ≤ limit)
    (hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
      step (pre ++ ins :: rest) m = .err .arithmeticOverflow) :
    FCodeSound arity base env next limit (ca ++ cb ++ [ins]) none := by
  intro pre rest m hpc hF hba hnextLim hlen
  have haRun := ha pre (cb ++ ins :: rest) m hpc hF hba hnextLim hlen
  rcases haRun with ⟨m1, hrunA, hm1pc, hm1st, hm1len, hm1take, hm1F⟩
  have hpc1 : m1.pc = (pre ++ ca).length := by
    rw [hm1pc]; simp [List.length_append]
  have hbaB : base + arity ≤ nextB := Nat.le_trans hba hnextB
  have hlen1 : m1.locals.length ≥ limit := by rw [hm1len]; exact hlen
  have hbRun := hb (pre ++ ca) (ins :: rest) m1 hpc1 hm1F hbaB hnextBLim hlen1
  rcases hbRun with ⟨m2, hrunB, hm2pc, hm2st, hm2len, hm2takeB, hm2F⟩
  have hrunA' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) ca.length m = some m1 := by
    simpa only [List.append_assoc] using hrunA
  have hrunB' : cRun (pre ++ ca ++ cb ++ (ins :: rest)) cb.length m1 = some m2 := by
    have h := hrunB
    rw [List.append_assoc] at h
    simpa only [List.append_assoc] using h
  have hrun : cRun (pre ++ ca ++ cb ++ (ins :: rest)) (ca.length + cb.length) m = some m2 :=
    cRun_add ca.length cb.length m m1 m2 hrunA' hrunB'
  have hm2pc' : m2.pc = (pre ++ ca ++ cb).length := by
    rw [hm2pc]; simp [List.length_append, Nat.add_assoc]
  have hm2st' : m2.stack = .u64 y :: .u64 x :: m.stack := by rw [hm2st, hm1st]
  have hstep' := hstep (pre ++ ca ++ cb) rest m2 m.stack hm2pc' hm2st'
  have hstepCanon : step (pre ++ ca ++ cb ++ (ins :: rest)) m2 =
      .err .arithmeticOverflow := by
    rw [← append_triple_step pre ca cb ins rest]
    exact hstep'
  have herr2 : exec (pre ++ ca ++ cb ++ (ins :: rest)) 2 m2 =
      .err .arithmeticOverflow := by
    simp only [exec, hstepCanon]
  have hcomb := cRun_exec (ca.length + cb.length) m m2 2 hrun
  have hcode : pre ++ (ca ++ cb ++ [ins]) ++ rest = pre ++ ca ++ cb ++ (ins :: rest) := by
    simp only [List.append_assoc, List.singleton_append]
  have hfuel : (ca ++ cb ++ [ins]).length + 1 = (ca.length + cb.length) + 2 := by
    simp [List.length_append]; omega
  rw [hcode, hfuel, hcomb]
  exact herr2


theorem evalArgs_length (prog : List FDef) (fuel : Nat) :
    ∀ (args : List FExpr) (env : List UInt64) (vs : List UInt64),
      evalArgs prog fuel env args = some vs → vs.length = args.length := by
  intro args
  induction args with
  | nil =>
      intro env vs h
      simp only [evalArgs, Option.some.injEq] at h
      subst h
      rfl
  | cons a as ih =>
      intro env vs h
      simp only [evalArgs] at h
      cases ha : evalF prog fuel env a with
      | none => simp [ha] at h
      | some x =>
          simp only [ha] at h
          cases ht : evalArgs prog fuel env as with
          | none => simp [ht] at h
          | some vsTail =>
              simp only [ht, Option.some.injEq] at h
              subst h
              simp only [List.length_cons]
              rw [ih env vsTail ht]

theorem getElem?_of_take_eq {l1 l2 : List Operand} {n j : Nat}
    (h : l1.take n = l2.take n) (hj : j < n) : l1[j]? = l2[j]? := by
  have h1 := congrArg (fun l : List Operand => l[j]?) h
  simp only [List.getElem?_take, hj, ite_true] at h1
  exact h1

/-- Soundness predicate for compiling an argument list: on success it preserves the caller
frame/stack, stores each evaluated argument in consecutive slots from `slot`, and leaves slots
below `slot` untouched; on overflow it aborts `.arithmeticOverflow`. -/
def FArgsSound (arity base : Nat) (env : List UInt64) (slot scratch limit : Nat)
    (count : Nat) (r : Option (List UInt64)) (code : List Ins) : Prop :=
  match r with
  | some vals =>
      vals.length = count ∧
      ∀ (pre rest : List Ins) (m : M),
        m.pc = pre.length →
        FEnv arity base env m →
        base + arity ≤ slot →
        slot + count ≤ scratch →
        scratch ≤ limit →
        m.locals.length ≥ limit →
        ∃ m',
          cRun (pre ++ code ++ rest) code.length m = some m' ∧
          m'.pc = pre.length + code.length ∧
          m'.stack = m.stack ∧
          m'.locals.length = m.locals.length ∧
          FEnv arity base env m' ∧
          (∀ (j : Nat) (v : UInt64), vals[j]? = some v →
            m'.locals[slot + j]? = some (.u64 v)) ∧
          m'.locals.take slot = m.locals.take slot
  | none =>
      ∀ (pre rest : List Ins) (m : M),
        m.pc = pre.length →
        FEnv arity base env m →
        base + arity ≤ slot →
        slot + count ≤ scratch →
        scratch ≤ limit →
        m.locals.length ≥ limit →
        exec (pre ++ code ++ rest) (code.length + 1) m = .err .arithmeticOverflow

theorem compileArgs_sound (prog : List FDef) (fuel : Nat)
    (hCompF : ∀ (e : FExpr) (arity base next : Nat) (code : List Ins) (out : Nat)
        (env : List UInt64) (limit : Nat),
      compileF prog fuel arity base next e = some (code, out) → out ≤ limit →
        FCodeSound arity base env next limit code (evalF prog fuel env e)) :
    ∀ (args : List FExpr) (arity base next scratch slot : Nat)
      (code : List Ins) (out : Nat) (env : List UInt64) (limit : Nat),
      compileArgs prog fuel arity base next scratch slot args = some (code, out) →
      out ≤ limit →
      FArgsSound arity base env slot scratch limit args.length
        (evalArgs prog fuel env args) code := by
  intro args
  induction args with
  | nil =>
      intro arity base next scratch slot code out env limit hca hlim
      simp only [compileArgs, Option.some.injEq, Prod.mk.injEq] at hca
      rcases hca with ⟨rfl, rfl⟩
      simp only [evalArgs, FArgsSound, List.length_nil, Nat.add_zero]
      refine ⟨trivial, ?_⟩
      intro pre rest m hpc hF hbas hscrs hscrl hlen
      refine ⟨m, ?_, ?_, rfl, rfl, hF, ?_, rfl⟩
      · simp only [cRun]
      · simp [hpc]
      · intro j v hv; simp at hv
  | cons a as ih =>
      intro arity base next scratch slot code out env limit hca hlim
      simp only [compileArgs] at hca
      cases hFst : compileF prog fuel arity base scratch a with
      | none => simp [hFst] at hca
      | some p =>
          rcases p with ⟨ca, out1⟩
          simp only [hFst] at hca
          cases hRest : compileArgs prog fuel arity base next scratch (slot + 1) as with
          | none => simp [hRest] at hca
          | some q =>
              rcases q with ⟨cas, outRest⟩
              simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hca
              rcases hca with ⟨rfl, rfl⟩
              have hout1le : out1 ≤ limit :=
                Nat.le_trans (Nat.le_max_left out1 outRest) hlim
              have houtRestle : outRest ≤ limit :=
                Nat.le_trans (Nat.le_max_right out1 outRest) hlim
              have ihSound := ih arity base next scratch (slot + 1) cas outRest env limit
                hRest houtRestle
              cases heva : evalF prog fuel env a with
              | none =>
                  simp only [evalArgs, heva, FArgsSound]
                  intro pre rest m hpc hF hbas hscrs hscrl hlen
                  have hscrs' : slot + (as.length + 1) ≤ scratch := by
                    simpa only [List.length_cons, Nat.add_assoc] using hscrs
                  have hFarg : FCodeSound arity base env scratch limit ca none := by
                    simpa [heva] using hCompF a arity base scratch ca out1 env limit hFst hout1le
                  have hbaScratch : base + arity ≤ scratch := by omega
                  have herr := hFarg pre (Ins.stLoc slot :: (cas ++ rest)) m hpc hF hbaScratch hscrl hlen
                  have hcode : pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest =
                      pre ++ ca ++ (Ins.stLoc slot :: (cas ++ rest)) := by
                    simp [List.append_assoc]
                  have hfuel : (ca ++ [Ins.stLoc slot] ++ cas).length + 1 =
                      (ca.length + 1) + (cas.length + 1) := by
                    simp [List.length_append]; omega
                  rw [hcode, hfuel]
                  exact exec_err_mono_overflow (ca.length + 1) m herr (cas.length + 1)
              | some x =>
                  simp only [evalArgs, heva]
                  have hFarg : FCodeSound arity base env scratch limit ca (some x) := by
                    simpa [heva] using hCompF a arity base scratch ca out1 env limit hFst hout1le
                  have hPrefix : ∀ (pre rest : List Ins) (m : M),
                      m.pc = pre.length → FEnv arity base env m →
                      base + arity ≤ slot → slot + (as.length + 1) ≤ scratch →
                      scratch ≤ limit → m.locals.length ≥ limit →
                      ∃ m2,
                        cRun (pre ++ (ca ++ [Ins.stLoc slot]) ++ rest) (ca.length + 1) m = some m2 ∧
                        m2.pc = pre.length + (ca.length + 1) ∧
                        m2.stack = m.stack ∧
                        m2.locals.length = m.locals.length ∧
                        FEnv arity base env m2 ∧
                        m2.locals[slot]? = some (.u64 x) ∧
                        m2.locals.take slot = m.locals.take slot := by
                    intro pre rest m hpc hF hbas hscrs hscrl hlen
                    have hbaScratch : base + arity ≤ scratch := by
                      have : slot < scratch := by omega
                      omega
                    have hrunA := hFarg pre (Ins.stLoc slot :: rest) m hpc hF hbaScratch hscrl hlen
                    rcases hrunA with ⟨m1, hrun1, hm1pc, hm1st, hm1len, hm1take, hm1F⟩
                    have hpc1 : m1.pc = (pre ++ ca).length := by
                      rw [hm1pc]; simp [List.length_append]
                    have hslotlt : slot < m1.locals.length := by
                      rw [hm1len]
                      have : slot < limit := by omega
                      omega
                    have hstep := step_stLoc_u64 (pre := pre ++ ca) (rest := rest)
                      (i := slot) (x := x) (ts := m.stack) (m := m1) hpc1 hm1st
                    let m2 : M := { m1 with stack := m.stack,
                                              locals := m1.locals.set slot (.u64 x),
                                              pc := m1.pc + 1 }
                    have hstep' : step (pre ++ ca ++ (Ins.stLoc slot :: rest)) m1 = .yield m2 := by
                      simpa [m2] using hstep
                    have hcodePrefix : pre ++ (ca ++ [Ins.stLoc slot]) ++ rest =
                        pre ++ ca ++ (Ins.stLoc slot :: rest) := by
                      simp [List.append_assoc]
                    have hrun2 := cRun_add ca.length 1 m m1 m2 hrun1 (cRun_one hstep')
                    have hslotVal : m2.locals[slot]? = some (.u64 x) := by
                      have hself := List.getElem?_set_self (l := m1.locals) (i := slot)
                        (a := (.u64 x)) hslotlt
                      simpa [m2] using hself
                    have hm1takeSlot : m1.locals.take slot = m.locals.take slot := by
                      have hle : slot ≤ scratch := by omega
                      calc
                        m1.locals.take slot = (m1.locals.take scratch).take slot := by
                          rw [List.take_take, Nat.min_eq_left hle]
                        _ = (m.locals.take scratch).take slot := by rw [hm1take]
                        _ = m.locals.take slot := by
                          rw [List.take_take, Nat.min_eq_left hle]
                    have hm2takeSlot : m2.locals.take slot = m.locals.take slot := by
                      have ht := List.take_set_of_le (l := m1.locals) (i := slot)
                        (j := slot) (a := (.u64 x)) (Nat.le_refl slot)
                      simp only [m2]
                      rw [ht]
                      exact hm1takeSlot
                    refine ⟨m2, ?_, ?_, rfl, ?_, ?_, hslotVal, hm2takeSlot⟩
                    · rw [hcodePrefix]; exact hrun2
                    · simp [m2, hm1pc, Nat.add_assoc]
                    · simp [m2, hm1len]
                    · exact FEnv_set_fresh hm1F hbas
                  cases hvTail : evalArgs prog fuel env as with
                  | none =>
                      simp only [FArgsSound]
                      intro pre rest m hpc hF hbas hscrs hscrl hlen
                      have hscrs' : slot + (as.length + 1) ≤ scratch := by
                        simpa only [List.length_cons, Nat.add_assoc] using hscrs
                      have hrunPrefix := hPrefix pre (cas ++ rest) m hpc hF hbas
                        hscrs' hscrl hlen
                      rcases hrunPrefix with ⟨m2, hrunP, hm2pc, hm2st, hm2len, hm2F, hm2slot, hm2take⟩
                      have hTailErr : FArgsSound arity base env (slot + 1) scratch limit
                          as.length none cas := by
                        simpa [hvTail] using ihSound
                      have hpc2 : m2.pc = (pre ++ (ca ++ [Ins.stLoc slot])).length := by
                        rw [hm2pc]; simp [List.length_append]
                      have htErr := hTailErr (pre ++ (ca ++ [Ins.stLoc slot])) rest m2
                        hpc2 hm2F (by omega) (by omega) hscrl (by rw [hm2len]; exact hlen)
                      have hfull : pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest =
                          (pre ++ (ca ++ [Ins.stLoc slot])) ++ cas ++ rest := by
                        simp only [List.append_assoc]
                      have htErr' : exec (pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest)
                          (cas.length + 1) m2 = .err .arithmeticOverflow := by
                        rw [hfull]; exact htErr
                      have hfuel : (ca ++ [Ins.stLoc slot] ++ cas).length + 1 =
                          (ca.length + 1) + (cas.length + 1) := by
                        simp [List.length_append]; omega
                      rw [hfuel]
                      have hrunP' : cRun (pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest)
                          (ca.length + 1) m = some m2 := by
                        have hcp : pre ++ (ca ++ [Ins.stLoc slot]) ++ (cas ++ rest) =
                            pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest := by
                          simp only [List.append_assoc]
                        rw [hcp] at hrunP
                        exact hrunP
                      exact (cRun_exec (ca.length + 1) m m2 (cas.length + 1) hrunP').trans htErr'
                  | some vsTail =>
                      simp only [FArgsSound]
                      have hvalsLen : (x :: vsTail).length = (a :: as).length := by
                        simp only [List.length_cons]
                        rw [evalArgs_length prog fuel as env vsTail hvTail]
                      refine ⟨hvalsLen, ?_⟩
                      intro pre rest m hpc hF hbas hscrs hscrl hlen
                      have hscrs' : slot + (as.length + 1) ≤ scratch := by
                        simpa only [List.length_cons, Nat.add_assoc] using hscrs
                      have hrunPrefix := hPrefix pre (cas ++ rest) m hpc hF hbas
                        hscrs' hscrl hlen
                      rcases hrunPrefix with ⟨m2, hrunP, hm2pc, hm2st, hm2len, hm2F, hm2slot, hm2take⟩
                      have ihSome : FArgsSound arity base env (slot + 1) scratch limit
                          as.length (some vsTail) cas := by
                        simpa [hvTail] using ihSound
                      rcases ihSome with ⟨_, hTailOk⟩
                      have hpc2 : m2.pc = (pre ++ (ca ++ [Ins.stLoc slot])).length := by
                        rw [hm2pc]; simp [List.length_append]
                      have hTail := hTailOk (pre ++ (ca ++ [Ins.stLoc slot])) rest m2
                        hpc2 hm2F (by omega) (by omega) hscrl (by rw [hm2len]; exact hlen)
                      rcases hTail with ⟨m3, hrunT, hm3pc, hm3st, hm3len, hm3F, hm3stores, hm3take⟩
                      have hrunP' : cRun (pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest)
                          (ca.length + 1) m = some m2 := by
                        have hcp : pre ++ (ca ++ [Ins.stLoc slot]) ++ (cas ++ rest) =
                            pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest := by
                          simp only [List.append_assoc]
                        rw [hcp] at hrunP
                        exact hrunP
                      have hrunT' : cRun (pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest)
                          cas.length m2 = some m3 := by
                        have hfull : pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest =
                            (pre ++ (ca ++ [Ins.stLoc slot])) ++ cas ++ rest := by
                          simp only [List.append_assoc]
                        rw [hfull]; exact hrunT
                      have hrunAll := cRun_add (ca.length + 1) cas.length m m2 m3 hrunP' hrunT'
                      have hpcFinal : m3.pc =
                          pre.length + (ca ++ [Ins.stLoc slot] ++ cas).length := by
                        rw [hm3pc]
                        simp [List.length_append]
                        omega
                      have hm3len' : m3.locals.length = m.locals.length := by
                        rw [hm3len, hm2len]
                      have hstores : ∀ (j : Nat) (v : UInt64),
                          (x :: vsTail)[j]? = some v →
                            m3.locals[slot + j]? = some (.u64 v) := by
                        intro j v hv
                        cases j with
                        | zero =>
                            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
                            subst hv
                            have hm3takeS1 : m3.locals.take (slot + 1) =
                                m2.locals.take (slot + 1) := hm3take
                            have hget := getElem?_of_take_eq hm3takeS1
                              (l1 := m3.locals) (l2 := m2.locals) (n := slot + 1)
                              (j := slot) (Nat.lt_succ_self slot)
                            rw [Nat.add_zero, hget]
                            exact hm2slot
                        | succ j' =>
                            simp only [List.getElem?_cons_succ] at hv
                            have htj := hm3stores j' v hv
                            have hidx : slot + (j' + 1) = (slot + 1) + j' := by omega
                            rw [hidx]
                            exact htj
                      have htakeFinal : m3.locals.take slot = m.locals.take slot := by
                        have h1 : m3.locals.take slot =
                            (m3.locals.take (slot + 1)).take slot := by
                          rw [List.take_take, Nat.min_eq_left (Nat.le_succ slot)]
                        have h2 : (m2.locals.take (slot + 1)).take slot =
                            m2.locals.take slot := by
                          rw [List.take_take, Nat.min_eq_left (Nat.le_succ slot)]
                        rw [h1, hm3take, h2, hm2take]
                      refine ⟨m3, ?_, hpcFinal, ?_, hm3len', hm3F, hstores, htakeFinal⟩
                      · have hlenCode : (ca ++ [Ins.stLoc slot] ++ cas).length =
                            ca.length + 1 + cas.length := by
                          simp [List.length_append]
                          omega
                        have hrunAll' : cRun (pre ++ (ca ++ [Ins.stLoc slot] ++ cas) ++ rest)
                            (ca.length + 1 + cas.length) m = some m3 := hrunAll
                        rw [hlenCode]
                        exact hrunAll'
                      · rw [hm3st, hm2st]


theorem FEnv_of_take {arity base : Nat} {env : List UInt64} {m1 m2 : M} {n : Nat}
    (hF : FEnv arity base env m1) (hba : base + arity ≤ n)
    (htake : m2.locals.take n = m1.locals.take n) : FEnv arity base env m2 := by
  constructor
  · exact hF.1
  · intro i v hv
    have hi : i < arity := by
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv
      rw [hF.1] at hi; exact hi
    have hbi : base + i < n := by omega
    have hget := getElem?_of_take_eq (l1 := m2.locals) (l2 := m1.locals)
      (n := n) (j := base + i) htake hbi
    rw [hget]
    exact hF.2 i v hv

theorem take_of_take_eq {l1 l2 : List Operand} {m n : Nat} (hmn : m ≤ n)
    (h : l2.take n = l1.take n) : l2.take m = l1.take m := by
  calc
    l2.take m = (l2.take n).take m := by
      rw [List.take_take, Nat.min_eq_left hmn]
    _ = (l1.take n).take m := by rw [h]
    _ = l1.take m := by
      rw [List.take_take, Nat.min_eq_left hmn]

theorem compileF_verified (prog : List FDef) (fuel : Nat) :
    ∀ (e : FExpr) (arity base next : Nat) (code : List Ins) (out : Nat)
      (env : List UInt64) (limit : Nat),
      compileF prog fuel arity base next e = some (code, out) → out ≤ limit →
        FCodeSound arity base env next limit code (evalF prog fuel env e) := by
  induction fuel with
  | zero =>
      intro e
      induction e using FExpr_ind with
      | hconst n =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF, Option.some.injEq, Prod.mk.injEq] at hcomp
          rcases hcomp with ⟨rfl, rfl⟩
          simp only [evalF, FCodeSound]
          intro pre rest m hpc hF hba hnextLim hlen
          have hstep := step_ldU64 (pre := pre) (rest := rest) (n := n) (m := m) hpc
          refine ⟨{ m with stack := .u64 n :: m.stack, pc := pre.length + 1 },
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hrun := cRun_one hstep
            simpa [List.singleton_append, hpc] using hrun
          · simp
          · rfl
          · rfl
          · rfl
          · exact hF
      | hparam i =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          split at hcomp
          · rename_i hi
            simp only [Option.some.injEq, Prod.mk.injEq] at hcomp
            rcases hcomp with ⟨rfl, rfl⟩
            cases hv : env[i]? with
            | none =>
                simp only [evalF, hv, FCodeSound]
                intro pre rest m hpc hF hba hnextLim hlen
                have hiLen : i < env.length := by rw [hF.1]; exact hi
                have hsome : env[i]? = some env[i] := List.getElem?_eq_getElem hiLen
                rw [hv] at hsome
                simp at hsome
            | some v =>
                simp only [evalF, hv, FCodeSound]
                intro pre rest m hpc hF hba hnextLim hlen
                have hloc := FEnv_get hF hi hv
                have hstep := step_copyLoc_u64 (pre := pre) (rest := rest)
                  (i := base + i) (x := v) (m := m) hpc hloc
                refine ⟨{ m with stack := .u64 v :: m.stack, pc := pre.length + 1 },
                  ?_, ?_, ?_, ?_, ?_, ?_⟩
                · have hrun := cRun_one hstep
                  simpa [List.singleton_append, hpc] using hrun
                · simp
                · rfl
                · rfl
                · rfl
                · exact hF
          · simp at hcomp
      | hadd a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog 0 a arity base next ca n1 hca
                  have hgeB := compileF_ge prog 0 b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog 0 env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .add)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog 0 env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .add)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          by_cases hov : x + y < x
                          · simp only [hov, ite_true]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .add :: rest) m = .err .arithmeticOverflow := by
                              intro pre rest m ts hpc hst
                              have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_step_abort (ins := .add)
                              (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
                          · simp only [hov, ite_false]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .add :: rest) m =
                                  .yield { m with stack := .u64 (x + y) :: ts,
                                                  pc := m.pc + 1 } := by
                              intro pre rest m ts hpc hst
                              have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_ok (ins := .add)
                              (ca := ca) (cb := cb) (x := x) (y := y) (v := x + y)
                              haOk hbOk hgeA hlim1 hstep
      | hsub a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog 0 a arity base next ca n1 hca
                  have hgeB := compileF_ge prog 0 b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog 0 env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .sub)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog 0 env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .sub)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          by_cases hov : x < y
                          · simp only [hov, ite_true]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .sub :: rest) m = .err .arithmeticOverflow := by
                              intro pre rest m ts hpc hst
                              have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_step_abort (ins := .sub)
                              (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
                          · simp only [hov, ite_false]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .sub :: rest) m =
                                  .yield { m with stack := .u64 (x - y) :: ts,
                                                  pc := m.pc + 1 } := by
                              intro pre rest m ts hpc hst
                              have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_ok (ins := .sub)
                              (ca := ca) (cb := cb) (x := x) (y := y) (v := x - y)
                              haOk hbOk hgeA hlim1 hstep
      | hmul a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog 0 a arity base next ca n1 hca
                  have hgeB := compileF_ge prog 0 b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog 0 env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .mul)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog 0 env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .mul)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          cases hx0 : (x == 0) with
                          | true =>
                              simp only [ite_true]
                              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                  step (pre ++ .mul :: rest) m =
                                    .yield { m with stack := .u64 0 :: ts,
                                                    pc := m.pc + 1 } := by
                                intro pre rest m ts hpc hst
                                have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                                  (t := ts) (m := m) hpc hst
                                rw [h]; simp [hx0]
                              simpa only using fcompose_two_ok (ins := .mul)
                                (ca := ca) (cb := cb) (x := x) (y := y) (v := 0)
                                haOk hbOk hgeA hlim1 hstep
                          | false =>
                              cases hq : ((x * y) / x == y) with
                              | true =>
                                  simp only [Bool.false_eq_true, ite_false, ite_true]
                                  have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                      step (pre ++ .mul :: rest) m =
                                        .yield { m with stack := .u64 (x * y) :: ts,
                                                        pc := m.pc + 1 } := by
                                    intro pre rest m ts hpc hst
                                    have h := step_mul (pre := pre) (rest := rest)
                                      (a := x) (b := y) (t := ts) (m := m) hpc hst
                                    rw [h]; simp [hx0, hq]
                                  simpa only using fcompose_two_ok (ins := .mul)
                                    (ca := ca) (cb := cb) (x := x) (y := y) (v := x * y)
                                    haOk hbOk hgeA hlim1 hstep
                              | false =>
                                  simp only [Bool.false_eq_true, ite_false]
                                  have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                      step (pre ++ .mul :: rest) m = .err .arithmeticOverflow := by
                                    intro pre rest m ts hpc hst
                                    have h := step_mul (pre := pre) (rest := rest)
                                      (a := x) (b := y) (t := ts) (m := m) hpc hst
                                    rw [h]; simp [hx0, hq]
                                  simpa only using fcompose_two_step_abort (ins := .mul)
                                    (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
      | hdiv a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog 0 arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog 0 arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog 0 a arity base next ca n1 hca
                  have hgeB := compileF_ge prog 0 b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog 0 env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .div)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog 0 env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .div)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          by_cases hy : y = 0
                          · simp only [hy, ite_true]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .div :: rest) m = .err .arithmeticOverflow := by
                              intro pre rest m ts hpc hst
                              have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hy]
                            simpa only using fcompose_two_step_abort (ins := .div)
                              (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
                          · simp only [hy, ite_false]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .div :: rest) m =
                                  .yield { m with stack := .u64 (x / y) :: ts,
                                                  pc := m.pc + 1 } := by
                              intro pre rest m ts hpc hst
                              have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hy]
                            simpa only using fcompose_two_ok (ins := .div)
                              (ca := ca) (cb := cb) (x := x) (y := y) (v := x / y)
                              haOk hbOk hgeA hlim1 hstep
      | hcall name args =>
          intro arity base next code out env limit hcomp hlim
          simp [compileF] at hcomp
  | succ f ihf =>
      intro e
      induction e using FExpr_ind with
      | hconst n =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF, Option.some.injEq, Prod.mk.injEq] at hcomp
          rcases hcomp with ⟨rfl, rfl⟩
          simp only [evalF, FCodeSound]
          intro pre rest m hpc hF hba hnextLim hlen
          have hstep := step_ldU64 (pre := pre) (rest := rest) (n := n) (m := m) hpc
          refine ⟨{ m with stack := .u64 n :: m.stack, pc := pre.length + 1 },
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hrun := cRun_one hstep
            simpa [List.singleton_append, hpc] using hrun
          · simp
          · rfl
          · rfl
          · rfl
          · exact hF
      | hparam i =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          split at hcomp
          · rename_i hi
            simp only [Option.some.injEq, Prod.mk.injEq] at hcomp
            rcases hcomp with ⟨rfl, rfl⟩
            cases hv : env[i]? with
            | none =>
                simp only [evalF, hv, FCodeSound]
                intro pre rest m hpc hF hba hnextLim hlen
                have hiLen : i < env.length := by rw [hF.1]; exact hi
                have hsome : env[i]? = some env[i] := List.getElem?_eq_getElem hiLen
                rw [hv] at hsome
                simp at hsome
            | some v =>
                simp only [evalF, hv, FCodeSound]
                intro pre rest m hpc hF hba hnextLim hlen
                have hloc := FEnv_get hF hi hv
                have hstep := step_copyLoc_u64 (pre := pre) (rest := rest)
                  (i := base + i) (x := v) (m := m) hpc hloc
                refine ⟨{ m with stack := .u64 v :: m.stack, pc := pre.length + 1 },
                  ?_, ?_, ?_, ?_, ?_, ?_⟩
                · have hrun := cRun_one hstep
                  simpa [List.singleton_append, hpc] using hrun
                · simp
                · rfl
                · rfl
                · rfl
                · exact hF
          · simp at hcomp
      | hadd a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog (f + 1) a arity base next ca n1 hca
                  have hgeB := compileF_ge prog (f + 1) b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog (f + 1) env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .add)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog (f + 1) env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .add)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          by_cases hov : x + y < x
                          · simp only [hov, ite_true]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .add :: rest) m = .err .arithmeticOverflow := by
                              intro pre rest m ts hpc hst
                              have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_step_abort (ins := .add)
                              (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
                          · simp only [hov, ite_false]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .add :: rest) m =
                                  .yield { m with stack := .u64 (x + y) :: ts,
                                                  pc := m.pc + 1 } := by
                              intro pre rest m ts hpc hst
                              have h := step_add (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_ok (ins := .add)
                              (ca := ca) (cb := cb) (x := x) (y := y) (v := x + y)
                              haOk hbOk hgeA hlim1 hstep
      | hsub a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog (f + 1) a arity base next ca n1 hca
                  have hgeB := compileF_ge prog (f + 1) b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog (f + 1) env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .sub)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog (f + 1) env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .sub)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          by_cases hov : x < y
                          · simp only [hov, ite_true]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .sub :: rest) m = .err .arithmeticOverflow := by
                              intro pre rest m ts hpc hst
                              have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_step_abort (ins := .sub)
                              (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
                          · simp only [hov, ite_false]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .sub :: rest) m =
                                  .yield { m with stack := .u64 (x - y) :: ts,
                                                  pc := m.pc + 1 } := by
                              intro pre rest m ts hpc hst
                              have h := step_sub (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hov]
                            simpa only using fcompose_two_ok (ins := .sub)
                              (ca := ca) (cb := cb) (x := x) (y := y) (v := x - y)
                              haOk hbOk hgeA hlim1 hstep
      | hmul a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog (f + 1) a arity base next ca n1 hca
                  have hgeB := compileF_ge prog (f + 1) b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog (f + 1) env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .mul)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog (f + 1) env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .mul)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          cases hx0 : (x == 0) with
                          | true =>
                              simp only [ite_true]
                              have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                  m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                  step (pre ++ .mul :: rest) m =
                                    .yield { m with stack := .u64 0 :: ts,
                                                    pc := m.pc + 1 } := by
                                intro pre rest m ts hpc hst
                                have h := step_mul (pre := pre) (rest := rest) (a := x) (b := y)
                                  (t := ts) (m := m) hpc hst
                                rw [h]; simp [hx0]
                              simpa only using fcompose_two_ok (ins := .mul)
                                (ca := ca) (cb := cb) (x := x) (y := y) (v := 0)
                                haOk hbOk hgeA hlim1 hstep
                          | false =>
                              cases hq : ((x * y) / x == y) with
                              | true =>
                                  simp only [Bool.false_eq_true, ite_false, ite_true]
                                  have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                      step (pre ++ .mul :: rest) m =
                                        .yield { m with stack := .u64 (x * y) :: ts,
                                                        pc := m.pc + 1 } := by
                                    intro pre rest m ts hpc hst
                                    have h := step_mul (pre := pre) (rest := rest)
                                      (a := x) (b := y) (t := ts) (m := m) hpc hst
                                    rw [h]; simp [hx0, hq]
                                  simpa only using fcompose_two_ok (ins := .mul)
                                    (ca := ca) (cb := cb) (x := x) (y := y) (v := x * y)
                                    haOk hbOk hgeA hlim1 hstep
                              | false =>
                                  simp only [Bool.false_eq_true, ite_false]
                                  have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                      m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                      step (pre ++ .mul :: rest) m = .err .arithmeticOverflow := by
                                    intro pre rest m ts hpc hst
                                    have h := step_mul (pre := pre) (rest := rest)
                                      (a := x) (b := y) (t := ts) (m := m) hpc hst
                                    rw [h]; simp [hx0, hq]
                                  simpa only using fcompose_two_step_abort (ins := .mul)
                                    (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
      | hdiv a b iha ihb =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hca : compileF prog (f + 1) arity base next a with
          | none => simp [hca] at hcomp
          | some p =>
              rcases p with ⟨ca, n1⟩
              simp only [hca] at hcomp
              cases hcb : compileF prog (f + 1) arity base n1 b with
              | none => simp [hcb] at hcomp
              | some q =>
                  rcases q with ⟨cb, n2⟩
                  simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hcomp
                  rcases hcomp with ⟨rfl, rfl⟩
                  have hgeA := compileF_ge prog (f + 1) a arity base next ca n1 hca
                  have hgeB := compileF_ge prog (f + 1) b arity base n1 cb n2 hcb
                  have hlim1 : n1 ≤ limit := Nat.le_trans hgeB hlim
                  have haS := iha arity base next ca n1 env limit hca hlim1
                  have hbS := ihb arity base n1 cb n2 env limit hcb hlim
                  cases heva : evalF prog (f + 1) env a with
                  | none =>
                      simp only [evalF, heva]
                      have haN : FCodeSound arity base env next limit ca none := by
                        simpa [heva] using haS
                      simpa only using fcompose_two_left_none (ins := .div)
                        (ca := ca) (cb := cb) haN
                  | some x =>
                      cases hevb : evalF prog (f + 1) env b with
                      | none =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbN : FCodeSound arity base env n1 limit cb none := by
                            simpa [hevb] using hbS
                          simpa only using fcompose_two_right_none (ins := .div)
                            (ca := ca) (cb := cb) haOk hbN hgeA hlim1
                      | some y =>
                          simp only [evalF, heva, hevb]
                          have haOk : FCodeSound arity base env next limit ca (some x) := by
                            simpa [heva] using haS
                          have hbOk : FCodeSound arity base env n1 limit cb (some y) := by
                            simpa [hevb] using hbS
                          by_cases hy : y = 0
                          · simp only [hy, ite_true]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .div :: rest) m = .err .arithmeticOverflow := by
                              intro pre rest m ts hpc hst
                              have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hy]
                            simpa only using fcompose_two_step_abort (ins := .div)
                              (ca := ca) (cb := cb) haOk hbOk hgeA hlim1 hstep
                          · simp only [hy, ite_false]
                            have hstep : ∀ (pre rest : List Ins) (m : M) (ts : List Operand),
                                m.pc = pre.length → m.stack = .u64 y :: .u64 x :: ts →
                                step (pre ++ .div :: rest) m =
                                  .yield { m with stack := .u64 (x / y) :: ts,
                                                  pc := m.pc + 1 } := by
                              intro pre rest m ts hpc hst
                              have h := step_div (pre := pre) (rest := rest) (a := x) (b := y)
                                (t := ts) (m := m) hpc hst
                              rw [h]; simp [hy]
                            simpa only using fcompose_two_ok (ins := .div)
                              (ca := ca) (cb := cb) (x := x) (y := y) (v := x / y)
                              haOk hbOk hgeA hlim1 hstep
      | hcall name args =>
          intro arity base next code out env limit hcomp hlim
          simp only [compileF] at hcomp
          cases hfind : prog.find? (fun d => d.name == name) with
          | none => simp [hfind] at hcomp
          | some d =>
              simp only [hfind] at hcomp
              split at hcomp
              · rename_i harity
                cases hArgs : compileArgs prog f arity base next (next + args.length) next args with
                | none => simp [hArgs] at hcomp
                | some qa =>
                    rcases qa with ⟨cargs, outArgs⟩
                    simp only [hArgs] at hcomp
                    cases hBody : compileF prog f d.arity next outArgs d.body with
                    | none => simp [hBody] at hcomp
                    | some qb =>
                        rcases qb with ⟨cbody, outBody⟩
                        simp only [hBody, Option.some.injEq, Prod.mk.injEq] at hcomp
                        rcases hcomp with ⟨rfl, rfl⟩
                        have hArgsGe : next + args.length ≤ outArgs :=
                          compileArgs_ge prog f
                            (fun e arity base next code out h =>
                              compileF_ge prog f e arity base next code out h)
                            args arity base next (next + args.length) next cargs outArgs hArgs
                        have hBodyGe := compileF_ge prog f d.body d.arity next outArgs cbody outBody hBody
                        have hLimArgs : outArgs ≤ limit := Nat.le_trans hBodyGe hlim
                        have hLimScratch : next + args.length ≤ limit :=
                          Nat.le_trans hArgsGe hLimArgs
                        have hArgsS := compileArgs_sound prog f ihf args arity base next
                          (next + args.length) next cargs outArgs env limit hArgs hLimArgs
                        cases hvArgs : evalArgs prog f env args with
                        | none =>
                            simp only [evalF, hfind, harity, hvArgs]
                            have hArgsN : FArgsSound arity base env next (next + args.length)
                                limit args.length none cargs := by
                              simpa [hvArgs] using hArgsS
                            intro pre rest m hpc hF hba hnextLim hlen
                            have hErr := hArgsN pre (cbody ++ rest) m hpc hF hba
                              (Nat.le_refl _) hLimScratch hlen
                            have hcode : pre ++ (cargs ++ cbody) ++ rest =
                                pre ++ cargs ++ (cbody ++ rest) := by
                              simp only [List.append_assoc]
                            have hfuel : (cargs ++ cbody).length + 1 =
                                (cargs.length + 1) + cbody.length := by
                              simp [List.length_append]; omega
                            rw [hcode, hfuel]
                            exact exec_err_mono_overflow (cargs.length + 1) m hErr cbody.length
                        | some vals =>
                            have hArgsOk : FArgsSound arity base env next (next + args.length)
                                limit args.length (some vals) cargs := by
                              simpa [hvArgs] using hArgsS
                            rcases hArgsOk with ⟨hvalsLen, hArgsRun⟩
                            have hvalsArity : vals.length = d.arity := by
                              rw [hvalsLen, harity]
                            have hBodyS := ihf d.body d.arity next outArgs cbody outBody
                              vals limit hBody hlim
                            cases hvBody : evalF prog f vals d.body with
                            | none =>
                                simp only [evalF, hfind, harity, hvArgs, hvBody]
                                intro pre rest m hpc hF hba hnextLim hlen
                                have hArgsRun' := hArgsRun pre (cbody ++ rest) m hpc hF hba
                                  (Nat.le_refl _) hLimScratch hlen
                                rcases hArgsRun' with ⟨m1, hrunA, hm1pc, hm1st, hm1len,
                                  hm1F, hm1stored, hm1take⟩
                                have hFEnv1 : FEnv d.arity next vals m1 := by
                                  constructor
                                  · exact hvalsArity
                                  · intro i v hv
                                    exact hm1stored i v hv
                                have hpc1 : m1.pc = (pre ++ cargs).length := by
                                  rw [hm1pc]; simp [List.length_append]
                                have hbaBody : next + d.arity ≤ outArgs := by
                                  have := hArgsGe
                                  have harl : args.length = d.arity := harity
                                  omega
                                have hnextBody : outArgs ≤ limit := hLimArgs
                                have hlen1 : m1.locals.length ≥ limit := by
                                  rw [hm1len]; exact hlen
                                have hBodyN : FCodeSound d.arity next vals outArgs limit cbody none := by
                                  simpa [hvBody] using hBodyS
                                have hBodyErr := hBodyN (pre ++ cargs) rest m1 hpc1 hFEnv1
                                  hbaBody hnextBody hlen1
                                have hcode : pre ++ (cargs ++ cbody) ++ rest =
                                    (pre ++ cargs) ++ cbody ++ rest := by
                                  simp only [List.append_assoc]
                                have hfuel : (cargs ++ cbody).length + 1 =
                                    cargs.length + (cbody.length + 1) := by
                                  simp [List.length_append]; omega
                                have hrunA' : cRun (pre ++ (cargs ++ cbody) ++ rest)
                                    cargs.length m = some m1 := by
                                  have hcp : pre ++ cargs ++ (cbody ++ rest) =
                                      pre ++ (cargs ++ cbody) ++ rest := by
                                    simp only [List.append_assoc]
                                  rw [hcp] at hrunA
                                  exact hrunA
                                have hBodyErr' : exec (pre ++ (cargs ++ cbody) ++ rest)
                                    (cbody.length + 1) m1 = .err .arithmeticOverflow := by
                                  have hfull : pre ++ (cargs ++ cbody) ++ rest =
                                      (pre ++ cargs) ++ cbody ++ rest := by
                                    simp only [List.append_assoc]
                                  rw [hfull]; exact hBodyErr
                                rw [hfuel]
                                exact (cRun_exec cargs.length m m1 (cbody.length + 1) hrunA').trans hBodyErr'
                            | some res =>
                                simp only [evalF, hfind, harity, hvArgs, hvBody]
                                have hBodyO : FCodeSound d.arity next vals outArgs limit
                                    cbody (some res) := by
                                  simpa [hvBody] using hBodyS
                                intro pre rest m hpc hF hba hnextLim hlen
                                have hArgsRun' := hArgsRun pre (cbody ++ rest) m hpc hF hba
                                  (Nat.le_refl _) hLimScratch hlen
                                rcases hArgsRun' with ⟨m1, hrunA, hm1pc, hm1st, hm1len,
                                  hm1F, hm1stored, hm1take⟩
                                have hFEnv1 : FEnv d.arity next vals m1 := by
                                  constructor
                                  · exact hvalsArity
                                  · intro i v hv
                                    exact hm1stored i v hv
                                have hpc1 : m1.pc = (pre ++ cargs).length := by
                                  rw [hm1pc]; simp [List.length_append]
                                have hbaBody : next + d.arity ≤ outArgs := by
                                  have := hArgsGe
                                  have harl : args.length = d.arity := harity
                                  omega
                                have hnextBody : outArgs ≤ limit := hLimArgs
                                have hlen1 : m1.locals.length ≥ limit := by
                                  rw [hm1len]; exact hlen
                                have hBodyRun := hBodyO (pre ++ cargs) rest m1 hpc1 hFEnv1
                                  hbaBody hnextBody hlen1
                                rcases hBodyRun with ⟨m2, hrunB, hm2pc, hm2st, hm2len,
                                  hm2take, hm2F⟩
                                have hrunA' : cRun (pre ++ (cargs ++ cbody) ++ rest)
                                    cargs.length m = some m1 := by
                                  have hcp : pre ++ cargs ++ (cbody ++ rest) =
                                      pre ++ (cargs ++ cbody) ++ rest := by
                                    simp only [List.append_assoc]
                                  rw [hcp] at hrunA
                                  exact hrunA
                                have hrunB' : cRun (pre ++ (cargs ++ cbody) ++ rest)
                                    cbody.length m1 = some m2 := by
                                  have hfull : pre ++ (cargs ++ cbody) ++ rest =
                                      (pre ++ cargs) ++ cbody ++ rest := by
                                    simp only [List.append_assoc]
                                  rw [hfull]; exact hrunB
                                have hrunAll := cRun_add cargs.length cbody.length m m1 m2
                                  hrunA' hrunB'
                                have hpcFinal : m2.pc =
                                    pre.length + (cargs ++ cbody).length := by
                                  rw [hm2pc]
                                  simp [List.length_append]
                                  omega
                                have hm2len' : m2.locals.length = m.locals.length := by
                                  rw [hm2len, hm1len]
                                have hnextLeOut : next ≤ outArgs := by omega
                                have hm2takeNext : m2.locals.take next =
                                    m1.locals.take next :=
                                  take_of_take_eq hnextLeOut hm2take
                                have htakeFinal : m2.locals.take next =
                                    m.locals.take next :=
                                  hm2takeNext.trans hm1take
                                have hFEnvFinal : FEnv arity base env m2 :=
                                  FEnv_of_take hm1F hba hm2takeNext
                                refine ⟨m2, ?_, hpcFinal, ?_, hm2len', htakeFinal, hFEnvFinal⟩
                                · have hlenCode : (cargs ++ cbody).length =
                                      cargs.length + cbody.length := by
                                    simp [List.length_append]
                                  rw [hlenCode]
                                  exact hrunAll
                                · rw [hm2st, hm1st]
              · simp at hcomp

/-- Main soundness theorem for the inline call compiler. -/
theorem compileF_sound (prog : List FDef) (fuel : Nat) :
    ∀ (e : FExpr) (arity base next : Nat) (code : List Ins) (out : Nat)
      (env : List UInt64) (limit : Nat),
      compileF prog fuel arity base next e = some (code, out) → out ≤ limit →
        FCodeSound arity base env next limit code (evalF prog fuel env e) :=
  compileF_verified prog fuel

/-! ## Concrete examples for typed `u64`/`u128`, casts, locals and inline calls -/

theorem compileT_add64_2_3 :
    compileT (TExpr.add64 (TExpr.const64 2) (TExpr.const64 3)) =
      [.ldU64 2, .ldU64 3, .add] := rfl

theorem evalT_add64_2_3 :
    evalT (TExpr.add64 (TExpr.const64 2) (TExpr.const64 3)) = some (.inl 5) := rfl

theorem compileT_cast_7 :
    compileT (TExpr.castU64ToU128 (TExpr.const64 7)) =
      [.ldU64 7, .castU128] := rfl

theorem evalT_cast_7 :
    evalT (TExpr.castU64ToU128 (TExpr.const64 7)) = some (.inr (U128.ofU64 7)) := rfl

theorem compileT_div128 :
    compileT (TExpr.div128
      (TExpr.mul128 (TExpr.castU64ToU128 (TExpr.const64 100))
        (TExpr.const128 (U128.ofNat 3)))
      (TExpr.const128 (U128.ofNat 4))) =
      [.ldU64 100, .castU128, .ldConst128 (U128.ofNat 3), .mul,
       .ldConst128 (U128.ofNat 4), .div] := rfl

theorem evalT_div128 :
    evalT (TExpr.div128
      (TExpr.mul128 (TExpr.castU64ToU128 (TExpr.const64 100))
        (TExpr.const128 (U128.ofNat 3)))
      (TExpr.const128 (U128.ofNat 4))) = some (.inr (U128.ofNat 75)) := rfl

theorem evalT_div128_by_zero :
    evalT (TExpr.div128 (TExpr.const128 (U128.ofNat 7))
      (TExpr.const128 (U128.ofNat 0))) = none := rfl

/-- Two named pure functions: `double(x) = x + x` and `doublePlusOne(x) = double(x) + 1`. -/
def callProgram : List FDef :=
  [ { name := "double", arity := 1,
      body := FExpr.add (FExpr.param 0) (FExpr.param 0) },
    { name := "doublePlusOne", arity := 1,
      body := FExpr.add (FExpr.call "double" [FExpr.param 0]) (FExpr.const 1) } ]


theorem evalF_call_double :
    evalF callProgram 1 [] (FExpr.call "double" [FExpr.const 21]) = some 42 := by
  simp [callProgram, evalF, evalArgs]

theorem evalF_call_nested :
    evalF callProgram 2 [] (FExpr.call "doublePlusOne" [FExpr.const 20]) = some 41 := by
  simp [callProgram, evalF, evalArgs]

theorem compileF_call_double :
    compileF callProgram 1 0 0 0 (FExpr.call "double" [FExpr.const 21]) =
      some ([.ldU64 21, .stLoc 0, .copyLoc 0, .copyLoc 0, .add], 1) := by
  simp [callProgram, compileF, compileArgs]

theorem compileF_call_nested :
    compileF callProgram 2 0 0 0 (FExpr.call "doublePlusOne" [FExpr.const 20]) =
      some ([.ldU64 20, .stLoc 0, .copyLoc 0, .stLoc 1, .copyLoc 1, .copyLoc 1, .add,
             .ldU64 1, .add], 2) := by
  simp [callProgram, compileF, compileArgs]

/-- `exec`/`cRun` corollary for a successful compiled pure expression with locals. -/
theorem compileF_sound_exec_ok (prog : List FDef) (fuel : Nat) (e : FExpr)
    (arity base next : Nat) (code : List Ins) (out : Nat)
    (hcode : compileF prog fuel arity base next e = some (code, out))
    (env : List UInt64) (limit : Nat) (hlim : out ≤ limit)
    (v : UInt64) (hev : evalF prog fuel env e = some v)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length)
    (hF : FEnv arity base env m) (hba : base + arity ≤ next)
    (hnextLim : next ≤ limit) (hlen : m.locals.length ≥ limit) :
    ∃ m', cRun (pre ++ code ++ rest) code.length m = some m' ∧
      m'.pc = pre.length + code.length ∧
      m'.stack = .u64 v :: m.stack ∧
      m'.locals.length = m.locals.length ∧
      m'.locals.take next = m.locals.take next ∧
      FEnv arity base env m' := by
  have h := compileF_sound prog fuel e arity base next code out env limit hcode hlim
  rw [hev] at h
  exact h pre rest m hpc hF hba hnextLim hlen

/-- `exec` corollary for a compiled pure expression that overflows. -/
theorem compileF_sound_exec_overflow (prog : List FDef) (fuel : Nat) (e : FExpr)
    (arity base next : Nat) (code : List Ins) (out : Nat)
    (hcode : compileF prog fuel arity base next e = some (code, out))
    (env : List UInt64) (limit : Nat) (hlim : out ≤ limit)
    (hev : evalF prog fuel env e = none)
    (pre rest : List Ins) (m : M) (hpc : m.pc = pre.length)
    (hF : FEnv arity base env m) (hba : base + arity ≤ next)
    (hnextLim : next ≤ limit) (hlen : m.locals.length ≥ limit) :
    exec (pre ++ code ++ rest) (code.length + 1) m = .err .arithmeticOverflow := by
  have h := compileF_sound prog fuel e arity base next code out env limit hcode hlim
  rw [hev] at h
  exact h pre rest m hpc hF hba hnextLim hlen

/- Concrete evaluation / compilation checks for the new typed and local fragments. -/
#eval evalT (TExpr.div128
  (TExpr.mul128 (TExpr.castU64ToU128 (TExpr.const64 100))
    (TExpr.const128 (U128.ofNat 3)))
  (TExpr.const128 (U128.ofNat 4)))
#eval compileT (TExpr.castU64ToU128 (TExpr.const64 7))
#eval evalL (.letE (.const 1) (.letE (.const 2) (.add (.var 0) (.var 1)))) []
#eval compileL 0 (.letE (.const 2) (.add (.var 0) (.const 3)))
#eval evalF callProgram 2 [] (FExpr.call "doublePlusOne" [FExpr.const 20])
#eval compileF callProgram 2 0 0 0 (FExpr.call "doublePlusOne" [FExpr.const 20])

end Spec
