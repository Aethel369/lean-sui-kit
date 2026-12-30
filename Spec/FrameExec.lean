import Spec.FrameGeneral
import Spec.FrameAccrueTerm
import Spec.MarketModule
import Spec.MarketWithdraw

/-!
# Layer 6: nested call-frame execution semantics for `perps::market`

This file replaces the summary local-call arms of `Spec.MoveVM` by a real
stack of call frames.  A frame state holds the current program (`code`), the
current machine (`m`), the current frame's remaining instruction fuel, a
nesting level, and the stack of saved caller frames.  On one of the nine
local-call instructions (when `frameFor` succeeds) the machine pushes a caller
frame and enters the callee program at its entry state (with the callee's own
fuel from `frameFor`).  On `ret` of a frame it splices the callee result back
into the caller with the frame's `returnTo` and resumes the caller at
`retPc = caller.pc + 1`.  Thus nested calls (e.g. `accrue` calling
`funding_rate`/`funding_delta`) execute by nested frames.

`frameExec_simulates` proves that this stack machine agrees with the summary
`Spec.exec` on every state where the per-call frame side conditions
(`CallSide`, i.e. the conclusions of `Spec.FrameGeneral`) hold along the
reachable frame states.
-/

namespace Spec
open Kit

/-- The nine local-call instruction arms with a call frame. -/
def isLocalCallArm : Ins → Bool
  | .callPnl | .callEquity | .callFundingRate | .callFundingOwed
  | .callFundingDelta | .callNotional | .callPriceChecked | .callAccrue
  | .callSettleClose => true
  | _ => false

/-- Nesting rank of the callee entered by a local call.  Leaf callees have
rank 0; `equity`, `accrue` and `settle_close` have rank 1. -/
def calleeDepth : Ins → Nat
  | .callEquity | .callAccrue | .callSettleClose => 1
  | _ => 0

/-- Leaf callee programs (they contain no local-call instruction). -/
def leafPrograms : List (List Ins) :=
  [pnlProgram, fundingRateProgram, fundingOwedProgram, fundingDeltaProgram,
   notionalProgram, priceCheckedProgram]

/-- Non-leaf callee programs (they only call leaf programs). -/
def midPrograms : List (List Ins) :=
  [equityProgram, accrueProgram, settleCloseProgram]

/-- Does a program contain any local-call instruction? -/
def hasLocalCall (code : List Ins) : Bool :=
  code.any isLocalCallArm

/-- A program/level pairing admitted by the frame machine.  Level 2 is the
top-level (arbitrary) program; level 1 is a mid callee; level 0 is a leaf
callee with no local calls. -/
def levelOK (code : List Ins) (level : Nat) : Bool :=
  if level = 2 then true
  else if level = 1 then decide (code ∈ midPrograms)
  else if level = 0 then decide (code ∈ leafPrograms) && !hasLocalCall code
  else false

/-- A saved caller frame: the caller program and machine at the call site,
the return pc, the caller's level and remaining instruction fuel, the callee
entry (used by `returnTo`), and the splice function. -/
structure CallerFrame where
  code : List Ins
  m : M
  retPc : Nat
  level : Nat
  fuel : Nat
  entry : M
  returnTo : M → M → Option M

/-- The current frame plus the stack of saved caller frames. -/
structure FrameState where
  code : List Ins
  m : M
  fuel : Nat
  level : Nat
  frames : List CallerFrame

/-- Initial frame state for running `code` with `fuel` from `m` at top level. -/
def frameInit (code : List Ins) (fuel : Nat) (m : M) : FrameState :=
  { code := code, m := m, fuel := fuel, level := 2, frames := [] }

/-- Result of one frame-machine step. -/
inductive FStep where
  | yield (s : FrameState)
  | done (m : M)
  | err (e : Err)

/-- Apply the summary `step` (for non-local instructions or the fallback). -/
def applySummaryStep (s : FrameState) : FStep :=
  match step s.code s.m with
  | .yield m' => .yield { s with m := m', fuel := s.fuel - 1 }
  | .done m' => .done m'
  | .err e => .err e

/-- One step of the nested frame machine. -/
def frameStep (s : FrameState) : FStep :=
  if s.fuel = 0 then .err (.moveAbort 0xf0001)
  else
    match s.code[s.m.pc]? with
    | none => .err (.moveAbort 0xff)
    | some .ret =>
        match s.frames with
        | [] => .done s.m
        | cf :: rest =>
            match cf.returnTo cf.entry s.m with
            | some m' => .yield
                { code := cf.code, m := m', fuel := cf.fuel, level := cf.level, frames := rest }
            | none => .err (.moveAbort 0x20002)
    | some ins =>
        if isLocalCallArm ins then
          match frameFor ins s.m with
          | some f =>
              if calleeDepth ins < s.level then
                .yield
                  { code := f.callee, m := f.entry, fuel := f.fuel, level := calleeDepth ins,
                    frames := { code := s.code, m := s.m, retPc := s.m.pc + 1,
                                level := s.level, fuel := s.fuel - 1,
                                entry := f.entry, returnTo := f.returnTo } :: s.frames }
              else applySummaryStep s
          | none => applySummaryStep s
        else applySummaryStep s

/-- Single-step frame transition relation. -/
def FrameStepRel (s t : FrameState) : Prop := frameStep s = .yield t

/-- Reflexive-transitive reachability under the frame machine. -/
inductive FrameReach : FrameState → FrameState → Prop
  | refl (s : FrameState) : FrameReach s s
  | tail {s t u : FrameState} : FrameReach s t → FrameStepRel t u → FrameReach s u

/-- Frame side conditions: the existing `FrameGeneral` conclusions for the
local call (if any) at the current program position. -/
def CallSide (code : List Ins) (m : M) : Prop :=
  match code[m.pc]? with
  | none => True
  | some ins =>
      if isLocalCallArm ins then
        match frameFor ins m with
        | none => True
        | some f =>
            (∀ r : M, exec f.callee f.fuel f.entry = .ok r →
              match f.returnTo f.entry r with
              | some m' => step code m = .yield m'
              | none => step code m = .err (.moveAbort 0x20002)) ∧
            (∀ e : Err, exec f.callee f.fuel f.entry = .err e → step code m = .err e)
      else True

/-- The continuation after a frame returns `.ok r`, in terms of a supplied
frame executor `run`. -/
def resumeWith (run : FrameState → Out) (r : M) : List CallerFrame → Out
  | [] => .ok r
  | cf :: rest =>
      match cf.returnTo cf.entry r with
      | some m' => run { code := cf.code, m := m', fuel := cf.fuel, level := cf.level, frames := rest }
      | none => .err (.moveAbort 0x20002)

/-- Level weight for the termination measure. -/
def levelWeight (l : Nat) : Nat := 1000 ^ (l + 1)

theorem levelWeight_pos (l : Nat) : 0 < levelWeight l := by
  unfold levelWeight
  exact Nat.pow_pos (a := 1000) (n := l + 1) (by decide)

theorem levelWeight_mul_lt {d l k : Nat} (hd : d < l) (hk : k ≤ 246) :
    levelWeight d * k < levelWeight l := by
  unfold levelWeight
  have hk' : k < 1000 := by omega
  have h1 : 1000 ^ (d + 1) * k < 1000 ^ (d + 1) * 1000 :=
    Nat.mul_lt_mul_of_pos_left hk' (Nat.pow_pos (a := 1000) (n := d + 1) (by decide))
  have h2 : 1000 ^ (d + 1) * 1000 = 1000 ^ (d + 2) := by
    rw [← Nat.pow_succ]
  have h3 : 1000 ^ (d + 2) ≤ 1000 ^ (l + 1) :=
    Nat.pow_le_pow_right (n := 1000) (hx := by decide) (by omega)
  omega

def frameListMeasure (fs : List CallerFrame) : Nat :=
  (fs.map (fun cf => levelWeight cf.level * cf.fuel)).sum

def frameMeasure (s : FrameState) : Nat :=
  levelWeight s.level * s.fuel + frameListMeasure s.frames

theorem calleeDepth_le_one (ins : Ins) : calleeDepth ins ≤ 1 := by
  cases ins <;> simp [calleeDepth]

theorem frameFor_fuel_le (ins : Ins) (m : M) (f : CallFrame)
    (h : frameFor ins m = some f) : f.fuel ≤ 246 := by
  cases ins <;> simp only [frameFor] at h
  all_goals try contradiction
  all_goals split at h <;> try contradiction
  all_goals injection h with h'; subst h'; simp

theorem summary_yield_decrease (s : FrameState) (m' : M) (hfuel : s.fuel ≠ 0) :
    frameMeasure { s with m := m', fuel := s.fuel - 1 } < frameMeasure s := by
  have hk : 0 < s.fuel := Nat.pos_of_ne_zero hfuel
  have hnew : frameMeasure { s with m := m', fuel := s.fuel - 1 } =
      levelWeight s.level * (s.fuel - 1) + frameListMeasure s.frames := by
    simp [frameMeasure]
  have hold : frameMeasure s =
      levelWeight s.level * s.fuel + frameListMeasure s.frames := rfl
  rw [hnew, hold]
  have hk1 : s.fuel = (s.fuel - 1) + 1 := by omega
  have hwk : levelWeight s.level * s.fuel =
      levelWeight s.level * (s.fuel - 1) + levelWeight s.level :=
    (congrArg (fun x => levelWeight s.level * x) hk1).trans
      (by rw [Nat.mul_add, Nat.mul_one])
  rw [hwk]
  have hw := levelWeight_pos s.level
  omega

theorem frameStep_yield_lt (s s' : FrameState) (h : frameStep s = .yield s') :
    frameMeasure s' < frameMeasure s := by
  unfold frameStep at h
  by_cases hfuel : s.fuel = 0
  · simp [hfuel] at h
  · simp only [hfuel, ite_false] at h
    cases hcode : s.code[s.m.pc]? with
    | none => simp [hcode] at h
    | some ins =>
      by_cases hretins : ins = .ret
      · subst ins
        simp only [hcode] at h
        cases hframes : s.frames with
        | nil => simp [hframes] at h
        | cons cf rest =>
          simp only [hframes] at h
          cases hret : cf.returnTo cf.entry s.m with
          | none => simp [hret] at h
          | some m' =>
            simp only [hret] at h
            injection h with hs
            subst hs
            have hnew : frameMeasure
                { code := cf.code, m := m', fuel := cf.fuel, level := cf.level, frames := rest } =
                levelWeight cf.level * cf.fuel + frameListMeasure rest := rfl
            have hold : frameMeasure s =
                levelWeight s.level * s.fuel + (levelWeight cf.level * cf.fuel + frameListMeasure rest) := by
              simp [frameMeasure, hframes, frameListMeasure, List.map_cons, List.sum_cons]
            rw [hnew, hold]
            have hw := levelWeight_pos s.level
            have hk := Nat.pos_of_ne_zero hfuel
            have hmul : 0 < levelWeight s.level * s.fuel := Nat.mul_pos hw hk
            omega
      · simp only [hcode] at h
        cases hloc : isLocalCallArm ins with
        | false =>
          simp only [hloc, applySummaryStep] at h
          cases hstep : step s.code s.m with
          | yield m' =>
            simp only [hstep] at h
            injection h with hs
            subst hs
            exact summary_yield_decrease s m' hfuel
          | done m' => simp only [hstep] at h; cases h
          | err e => simp only [hstep] at h; cases h
        | true =>
          simp only [hloc, ite_true] at h
          cases hff : frameFor ins s.m with
          | none =>
            simp only [hff, applySummaryStep] at h
            cases hstep : step s.code s.m with
            | yield m' =>
              simp only [hstep] at h
              injection h with hs
              subst hs
              exact summary_yield_decrease s m' hfuel
            | done m' => simp only [hstep] at h; cases h
            | err e => simp only [hstep] at h; cases h
          | some f =>
            simp only [hff] at h
            by_cases hd : calleeDepth ins < s.level
            · rw [ite_eq_left hd] at h
              injection h with hs
              subst hs
              have hnew : frameMeasure
                  { code := f.callee, m := f.entry, fuel := f.fuel, level := calleeDepth ins,
                    frames := { code := s.code, m := s.m, retPc := s.m.pc + 1,
                                level := s.level, fuel := s.fuel - 1,
                                entry := f.entry, returnTo := f.returnTo } :: s.frames } =
                  levelWeight (calleeDepth ins) * f.fuel +
                    (levelWeight s.level * (s.fuel - 1) + frameListMeasure s.frames) := by
                simp [frameMeasure, frameListMeasure, List.map_cons, List.sum_cons]
              have hold : frameMeasure s =
                  levelWeight s.level * s.fuel + frameListMeasure s.frames := rfl
              rw [hnew, hold]
              have hk1 : s.fuel = (s.fuel - 1) + 1 := by omega
              have hwk : levelWeight s.level * s.fuel =
                  levelWeight s.level * (s.fuel - 1) + levelWeight s.level :=
                (congrArg (fun x => levelWeight s.level * x) hk1).trans
                  (by rw [Nat.mul_add, Nat.mul_one])
              rw [hwk]
              have hfuel_le := frameFor_fuel_le ins s.m f hff
              have hlt := levelWeight_mul_lt hd hfuel_le
              omega
            · rw [ite_eq_right hd] at h
              simp only [applySummaryStep] at h
              cases hstep : step s.code s.m with
              | yield m' =>
                simp only [hstep] at h
                injection h with hs
                subst hs
                exact summary_yield_decrease s m' hfuel
              | done m' => simp only [hstep] at h; cases h
              | err e => simp only [hstep] at h; cases h

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem step_done_iff (code : List Ins) (m m' : M) :
    step code m = .done m' ↔ code[m.pc]? = some .ret ∧ m' = m := by
  unfold step
  cases h : code[m.pc]? with
  | none => simp
  | some ins =>
    cases ins <;> simp only [h]
    all_goals repeat' split
    all_goals simp [eq_comm]

theorem levelOK_two (code : List Ins) : levelOK code 2 = true := by
  simp [levelOK]

theorem levelOK_zero_no_local {code : List Ins} {m : M} {ins : Ins}
    (hl : levelOK code 0 = true) (hget : code[m.pc]? = some ins) :
    isLocalCallArm ins = false := by
  simp [levelOK] at hl
  obtain ⟨_, hnone⟩ := hl
  have hmem : ins ∈ code := List.mem_iff_getElem?.mpr ⟨m.pc, hget⟩
  have hnot := List.any_eq_false.mp hnone ins hmem
  cases h : isLocalCallArm ins <;> simp_all

theorem frameFor_eq_none_of_not_local (ins : Ins) (m : M)
    (h : isLocalCallArm ins = false) : frameFor ins m = none := by
  cases ins <;> simp [isLocalCallArm, frameFor] at h ⊢

set_option maxRecDepth 20000 in
theorem midPrograms_all (c : List Ins) (h : c ∈ midPrograms) :
    c.all (fun ins => !isLocalCallArm ins || (calleeDepth ins == 0)) = true := by
  simp only [midPrograms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem levelOK_one_calleeDepth {code : List Ins} {m : M} {ins : Ins} {f : CallFrame}
    (hl : levelOK code 1 = true) (hget : code[m.pc]? = some ins)
    (hf : frameFor ins m = some f) : calleeDepth ins = 0 := by
  simp [levelOK] at hl
  have hmem : ins ∈ code := List.mem_iff_getElem?.mpr ⟨m.pc, hget⟩
  have hall := List.all_eq_true.mp (midPrograms_all code hl) ins hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hall
  rcases hall with hf' | hd
  · exfalso
    have hnone := frameFor_eq_none_of_not_local ins m hf'
    rw [hnone] at hf
    cases hf
  · exact beq_iff_eq.mp hd

set_option maxRecDepth 20000 in
theorem frameFor_callee_levelOK (ins : Ins) (m : M) (f : CallFrame)
    (h : frameFor ins m = some f) : levelOK f.callee (calleeDepth ins) = true := by
  cases ins <;> simp only [frameFor] at h
  all_goals try contradiction
  all_goals split at h <;> try contradiction
  all_goals injection h with h'; subst h'
  all_goals dsimp only
  all_goals decide

/-- Run the nested frame machine to completion. -/
def frameExec (s : FrameState) : Out :=
  match _h : frameStep s with
  | .done m => .ok m
  | .err e => .err e
  | .yield s' => frameExec s'
termination_by frameMeasure s
decreasing_by
  exact frameStep_yield_lt s s' (by assumption)

theorem frameExec_done (s : FrameState) (m : M) (h : frameStep s = .done m) :
    frameExec s = .ok m := by
  rw [frameExec.eq_1, h]

theorem frameExec_err (s : FrameState) (e : Err) (h : frameStep s = .err e) :
    frameExec s = .err e := by
  rw [frameExec.eq_1, h]

theorem frameExec_yield (s t : FrameState) (h : frameStep s = .yield t) :
    frameExec s = frameExec t := by
  rw [frameExec.eq_1, h]

theorem frameStep_done_facts (s : FrameState) (m : M)
    (h : frameStep s = .done m) :
    s.frames = [] ∧ s.code[s.m.pc]? = some .ret ∧ s.fuel ≠ 0 ∧ m = s.m ∧
      exec s.code s.fuel s.m = .ok s.m := by
  unfold frameStep at h
  by_cases hfuel : s.fuel = 0
  · simp [hfuel] at h
  · simp only [hfuel, ite_false] at h
    cases hcode : s.code[s.m.pc]? with
    | none => simp [hcode] at h
    | some ins =>
      by_cases hir : ins = .ret
      · subst hir
        simp only [hcode] at h
        cases hframes : s.frames with
        | nil =>
          simp only [hframes] at h
          injection h with hm
          refine ⟨rfl, rfl, hfuel, hm.symm, ?_⟩
          have hstepret : step s.code s.m = .done s.m := by
            simp only [step, hcode]
          have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
          rw [hsuffy]
          simp only [exec, hstepret]
        | cons cf rest =>
          cases hret : cf.returnTo cf.entry s.m with
          | none => simp [hframes, hret] at h
          | some m' => simp [hframes, hret] at h
      · simp only [hcode] at h
        cases hloc : isLocalCallArm ins with
        | false =>
          simp only [hloc, applySummaryStep] at h
          cases hst : step s.code s.m with
          | yield m' => simp only [hst] at h; cases h
          | err e => simp only [hst] at h; cases h
          | done m' =>
            have hd := (step_done_iff s.code s.m m').mp hst
            rw [hcode] at hd
            exact absurd (Option.some.inj hd.1) hir
        | true =>
          simp only [hloc, ite_true] at h
          cases hff : frameFor ins s.m with
          | none =>
            simp only [hff, applySummaryStep] at h
            cases hst : step s.code s.m with
            | yield m' => simp only [hst] at h; cases h
            | err e => simp only [hst] at h; cases h
            | done m' =>
              have hd := (step_done_iff s.code s.m m').mp hst
              rw [hcode] at hd
              exact absurd (Option.some.inj hd.1) hir
          | some f =>
            simp only [hff] at h
            by_cases hd : calleeDepth ins < s.level
            · rw [ite_eq_left hd] at h
              cases h
            · rw [ite_eq_right hd] at h
              simp only [applySummaryStep] at h
              cases hst : step s.code s.m with
              | yield m' => simp only [hst] at h; cases h
              | err e => simp only [hst] at h; cases h
              | done m' =>
                have hd' := (step_done_iff s.code s.m m').mp hst
                rw [hcode] at hd'
                exact absurd (Option.some.inj hd'.1) hir

theorem frameStep_err_cases (s : FrameState) (e : Err)
    (h : frameStep s = .err e) :
    (exec s.code s.fuel s.m = .err e) ∨
    (∃ (cf : CallerFrame) (rest : List CallerFrame),
        s.fuel ≠ 0 ∧ s.code[s.m.pc]? = some .ret ∧ s.frames = cf :: rest ∧
        cf.returnTo cf.entry s.m = none ∧ e = .moveAbort 0x20002 ∧
        exec s.code s.fuel s.m = .ok s.m) := by
  unfold frameStep at h
  by_cases hfuel : s.fuel = 0
  · left
    have he : e = .moveAbort 0xf0001 := by
      simp [hfuel] at h
      exact h.symm
    rw [hfuel, he]
    rfl
  · have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
    simp only [hfuel, ite_false] at h
    cases hcode : s.code[s.m.pc]? with
    | none =>
      left
      have he : e = .moveAbort 0xff := by
        simp only [hcode] at h
        injection h with he
        exact he.symm
      have hstepnone : step s.code s.m = .err (.moveAbort 0xff) := by
        simp only [step, hcode]
      rw [he, hsuffy]
      simp only [exec, hstepnone]
    | some ins =>
      by_cases hir : ins = .ret
      · subst hir
        simp only [hcode] at h
        cases hframes : s.frames with
        | nil => simp [hframes] at h
        | cons cf rest =>
          simp only [hframes] at h
          cases hret : cf.returnTo cf.entry s.m with
          | some m' => simp [hret] at h
          | none =>
            simp only [hret] at h
            injection h with he
            right
            refine ⟨cf, rest, hfuel, rfl, rfl, hret, he.symm, ?_⟩
            have hstepret : step s.code s.m = .done s.m := by
              simp only [step, hcode]
            rw [hsuffy]
            simp only [exec, hstepret]
      · simp only [hcode] at h
        cases hloc : isLocalCallArm ins with
        | false =>
          simp only [hloc, applySummaryStep] at h
          cases hst : step s.code s.m with
          | yield m' => simp only [hst] at h; cases h
          | err e' =>
            simp only [hst] at h
            injection h with he
            left
            rw [he.symm, hsuffy]
            simp only [exec, hst]
          | done m' => simp only [hst] at h; cases h
        | true =>
          simp only [hloc, ite_true] at h
          cases hff : frameFor ins s.m with
          | none =>
            simp only [hff, applySummaryStep] at h
            cases hst : step s.code s.m with
            | yield m' => simp only [hst] at h; cases h
            | err e' =>
              simp only [hst] at h
              injection h with he
              left
              rw [he.symm, hsuffy]
              simp only [exec, hst]
            | done m' => simp only [hst] at h; cases h
          | some f =>
            simp only [hff] at h
            by_cases hd : calleeDepth ins < s.level
            · rw [ite_eq_left hd] at h
              cases h
            · rw [ite_eq_right hd] at h
              simp only [applySummaryStep] at h
              cases hst : step s.code s.m with
              | yield m' => simp only [hst] at h; cases h
              | err e' =>
                simp only [hst] at h
                injection h with he
                left
                rw [he.symm, hsuffy]
                simp only [exec, hst]
              | done m' => simp only [hst] at h; cases h

/-- The invariant on a frame state: its program/level pairing is admitted and
all saved caller frames are admitted. -/
def GoodFrame (cf : CallerFrame) : Prop := levelOK cf.code cf.level = true

def framesOK : List CallerFrame → Prop
  | [] => True
  | cf :: rest => GoodFrame cf ∧ framesOK rest

def InvState (s : FrameState) : Prop :=
  levelOK s.code s.level = true ∧ framesOK s.frames

/-- Abstract execution reachability used for the side-condition hypothesis:
record `frameStep` yields and the splice of a frame returning `.ok`. -/
inductive ExecReach : FrameState → FrameState → Prop
  | refl (s : FrameState) : ExecReach s s
  | step {s t : FrameState} : frameStep s = .yield t → ExecReach s t
  | ret {s : FrameState} {r : M} {cf : CallerFrame} {rest : List CallerFrame} {m' : M} :
      s.frames = cf :: rest → exec s.code s.fuel s.m = .ok r →
      cf.returnTo cf.entry r = some m' →
      ExecReach s { code := cf.code, m := m', fuel := cf.fuel, level := cf.level, frames := rest }
  | tail {s t u : FrameState} : ExecReach s t → ExecReach t u → ExecReach s u

def GoodExec (s : FrameState) : Prop :=
  ∀ t, ExecReach s t → CallSide t.code t.m

def SimOK (s : FrameState) : Prop :=
  frameExec s =
    match exec s.code s.fuel s.m with
    | .ok r => resumeWith frameExec r s.frames
    | .err e => .err e

theorem goodExec_step {s t : FrameState} (hgood : GoodExec s)
    (hstep : frameStep s = .yield t) : GoodExec t := by
  intro u hu
  exact hgood u (ExecReach.tail (ExecReach.step hstep) hu)

theorem goodExec_ret {s : FrameState} {r : M} {cf : CallerFrame} {rest : List CallerFrame}
    {m' : M} (hgood : GoodExec s) (hfr : s.frames = cf :: rest)
    (hexec : exec s.code s.fuel s.m = .ok r)
    (hret : cf.returnTo cf.entry r = some m') :
    GoodExec { code := cf.code, m := m', fuel := cf.fuel, level := cf.level, frames := rest } := by
  intro u hu
  exact hgood u (ExecReach.tail (ExecReach.ret hfr hexec hret) hu)

theorem inv_step_yield {s t : FrameState} (hinv : InvState s)
    (hstep : frameStep s = .yield t) : InvState t := by
  obtain ⟨hlvl, hfr⟩ := hinv
  unfold frameStep at hstep
  by_cases hfuel : s.fuel = 0
  · simp [hfuel] at hstep
  · simp only [hfuel, ite_false] at hstep
    cases hcode : s.code[s.m.pc]? with
    | none => simp [hcode] at hstep
    | some ins =>
      by_cases hir : ins = .ret
      · subst hir
        simp only [hcode] at hstep
        cases hframes : s.frames with
        | nil => simp [hframes] at hstep
        | cons cf rest =>
          simp only [hframes] at hstep
          cases hret : cf.returnTo cf.entry s.m with
          | none => simp [hret] at hstep
          | some m' =>
            simp only [hret] at hstep
            injection hstep with ht
            subst ht
            rw [hframes] at hfr
            simp only [framesOK] at hfr
            exact ⟨hfr.1, hfr.2⟩
      · simp only [hcode] at hstep
        cases hloc : isLocalCallArm ins with
        | false =>
          simp only [hloc, applySummaryStep] at hstep
          cases hst : step s.code s.m with
          | yield m' =>
            simp only [hst] at hstep
            injection hstep with ht; subst ht
            exact ⟨hlvl, hfr⟩
          | done m' => simp only [hst] at hstep; cases hstep
          | err e => simp only [hst] at hstep; cases hstep
        | true =>
          simp only [hloc, ite_true] at hstep
          cases hff : frameFor ins s.m with
          | none =>
            simp only [hff, applySummaryStep] at hstep
            cases hst : step s.code s.m with
            | yield m' =>
              simp only [hst] at hstep
              injection hstep with ht; subst ht
              exact ⟨hlvl, hfr⟩
            | done m' => simp only [hst] at hstep; cases hstep
            | err e => simp only [hst] at hstep; cases hstep
          | some f =>
            simp only [hff] at hstep
            by_cases hd : calleeDepth ins < s.level
            · rw [ite_eq_left hd] at hstep
              injection hstep with ht
              subst ht
              refine ⟨frameFor_callee_levelOK ins s.m f hff, ?_⟩
              simp only [framesOK]
              exact ⟨hlvl, hfr⟩
            · rw [ite_eq_right hd] at hstep
              simp only [applySummaryStep] at hstep
              cases hst : step s.code s.m with
              | yield m' =>
                simp only [hst] at hstep
                injection hstep with ht; subst ht
                exact ⟨hlvl, hfr⟩
              | done m' => simp only [hst] at hstep; cases hstep
              | err e => simp only [hst] at hstep; cases hstep


theorem sim_of_summary_yield (s t : FrameState) (m' : M)
    (hstep : frameStep s = .yield t)
    (hst : step s.code s.m = .yield m')
    (ht : t = { s with m := m', fuel := s.fuel - 1 })
    (hfuel : s.fuel ≠ 0) (iht : SimOK t) : SimOK s := by
  have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
  have hexecs : exec s.code s.fuel s.m = exec s.code (s.fuel - 1) m' := by
    calc
      exec s.code s.fuel s.m = exec s.code ((s.fuel - 1) + 1) s.m :=
        congrArg (fun k => exec s.code k s.m) hsuffy
      _ = exec s.code (s.fuel - 1) m' := by simp only [exec, hst]
  unfold SimOK at iht ⊢
  rw [frameExec_yield s t hstep, hexecs]
  rw [ht] at iht ⊢
  exact iht

theorem sim_of_ret_splice (s t : FrameState) (cf : CallerFrame) (rest : List CallerFrame)
    (m' : M) (hstep : frameStep s = .yield t)
    (hcode : s.code[s.m.pc]? = some .ret) (hframes : s.frames = cf :: rest)
    (hret : cf.returnTo cf.entry s.m = some m') (hfuel : s.fuel ≠ 0)
    (ht : t = { code := cf.code, m := m', fuel := cf.fuel, level := cf.level, frames := rest }) :
    SimOK s := by
  have hstepret : step s.code s.m = .done s.m := by
    simp only [step, hcode]
  have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
  have hexecs : exec s.code s.fuel s.m = .ok s.m := by
    rw [hsuffy]
    simp only [exec, hstepret]
  unfold SimOK
  rw [frameExec_yield s t hstep, hexecs, hframes]
  simp only [resumeWith, hret]
  rw [ht]

theorem frameExec_simulates_state (s : FrameState)
    (hinv : InvState s) (hgood : GoodExec s) : SimOK s := by
  suffices ∀ n, ∀ s : FrameState, frameMeasure s ≤ n → InvState s → GoodExec s → SimOK s from
    this (frameMeasure s) s (Nat.le_refl _) hinv hgood
  intro n
  induction n with
  | zero =>
    intro s hle hinv hgood
    have hfuel0 : s.fuel = 0 := by
      have hw := levelWeight_pos s.level
      unfold frameMeasure frameListMeasure at hle
      have hsum : 0 ≤ (List.map (fun cf : CallerFrame => levelWeight cf.level * cf.fuel) s.frames).sum :=
        Nat.zero_le _
      by_cases hf : s.fuel = 0
      · exact hf
      · exfalso
        have hp : 0 < s.fuel := Nat.pos_of_ne_zero hf
        have : 0 < levelWeight s.level * s.fuel := Nat.mul_pos hw hp
        omega
    have hfs : frameStep s = .err (.moveAbort 0xf0001) := by simp [frameStep, hfuel0]
    have hexec : exec s.code s.fuel s.m = .err (.moveAbort 0xf0001) := by
      rw [hfuel0]
      rfl
    unfold SimOK
    rw [frameExec_err s _ hfs, hexec]
  | succ n ih =>
    intro s hle hinv hgood
    have ih' : ∀ t, frameMeasure t < frameMeasure s → InvState t → GoodExec t → SimOK t :=
      fun t hlt hi hg => ih t (by omega) hi hg
    cases hstep0 : frameStep s with
    | done m =>
      obtain ⟨hfr, hcode, hfuel, hm, hexec⟩ := frameStep_done_facts s m hstep0
      unfold SimOK
      rw [frameExec_done s m hstep0, hexec, hfr]
      simp [resumeWith, hm]
    | err e =>
      unfold SimOK
      rw [frameExec_err s e hstep0]
      rcases frameStep_err_cases s e hstep0 with hsum | ⟨cf, rest, hfuel, hcode, hfr, hret, he, hexec⟩
      · rw [hsum]
      · subst he
        rw [hexec]
        simp only [resumeWith, hfr, hret]
    | yield t =>
      have hlt : frameMeasure t < frameMeasure s := frameStep_yield_lt s t hstep0
      have hinvt := inv_step_yield hinv hstep0
      have hgoodt := goodExec_step hgood hstep0
      have iht := ih' t hlt hinvt hgoodt
      have hstep := hstep0
      unfold frameStep at hstep
      by_cases hfuel : s.fuel = 0
      · simp [hfuel] at hstep
      · simp only [hfuel, ite_false] at hstep
        cases hcode : s.code[s.m.pc]? with
        | none => simp [hcode] at hstep
        | some ins =>
          by_cases hir : ins = .ret
          · subst hir
            simp only [hcode] at hstep
            cases hframes : s.frames with
            | nil => simp [hframes] at hstep
            | cons cf rest =>
              simp only [hframes] at hstep
              cases hret : cf.returnTo cf.entry s.m with
              | none => simp [hret] at hstep
              | some m' =>
                simp only [hret] at hstep
                injection hstep with ht
                exact sim_of_ret_splice s t cf rest m' hstep0 hcode hframes hret hfuel ht.symm
          · simp only [hcode] at hstep
            cases hloc : isLocalCallArm ins with
            | false =>
              simp only [hloc, applySummaryStep] at hstep
              cases hst : step s.code s.m with
              | yield m' =>
                simp only [hst] at hstep
                injection hstep with ht
                exact sim_of_summary_yield s t m' hstep0 hst ht.symm hfuel iht
              | done m' => simp only [hst] at hstep; cases hstep
              | err e => simp only [hst] at hstep; cases hstep
            | true =>
              simp only [hloc, ite_true] at hstep
              cases hff : frameFor ins s.m with
              | none =>
                simp only [hff, applySummaryStep] at hstep
                cases hst : step s.code s.m with
                | yield m' =>
                  simp only [hst] at hstep
                  injection hstep with ht
                  exact sim_of_summary_yield s t m' hstep0 hst ht.symm hfuel iht
                | done m' => simp only [hst] at hstep; cases hstep
                | err e => simp only [hst] at hstep; cases hstep
              | some f =>
                simp only [hff] at hstep
                by_cases hd : calleeDepth ins < s.level
                · rw [ite_eq_left hd] at hstep
                  injection hstep with ht
                  have hcs := hgood s (ExecReach.refl s)
                  unfold CallSide at hcs
                  rw [hcode] at hcs
                  simp only [hloc, ite_true, hff] at hcs
                  cases hres : exec f.callee f.fuel f.entry with
                  | ok r =>
                    have hstepc := hcs.1 r hres
                    cases hret : f.returnTo f.entry r with
                    | none =>
                      rw [hret] at hstepc
                      have hft : frameExec t = .err (.moveAbort 0x20002) := by
                        unfold SimOK at iht
                        rw [← ht] at iht
                        rw [hres] at iht
                        rw [← ht]
                        rw [iht]
                        simp only [resumeWith, hret]
                      unfold SimOK
                      rw [frameExec_yield s t hstep0, hft]
                      have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
                      have hexecs : exec s.code s.fuel s.m = .err (.moveAbort 0x20002) := by
                        rw [hsuffy]
                        simp only [exec, hstepc]
                      rw [hexecs]
                    | some m' =>
                      rw [hret] at hstepc
                      let sr : FrameState := { s with m := m', fuel := s.fuel - 1 }
                      have hft : frameExec t = frameExec sr := by
                        unfold SimOK at iht
                        rw [← ht] at iht
                        rw [hres] at iht
                        rw [← ht]
                        rw [iht]
                        simp only [resumeWith, hret]
                        dsimp [sr]
                      have hmsr : frameMeasure sr < frameMeasure s := by
                        have := summary_yield_decrease s m' (by omega)
                        simpa [sr] using this
                      have hinvsr : InvState sr := by
                        unfold InvState at hinv ⊢
                        simpa [sr] using hinv
                      have hgoods : GoodExec sr := by
                        have hgoodp := hgoodt
                        rw [← ht] at hgoodp
                        have hg := goodExec_ret
                          (s := { code := f.callee, m := f.entry, fuel := f.fuel,
                                  level := calleeDepth ins,
                                  frames := { code := s.code, m := s.m, retPc := s.m.pc + 1,
                                              level := s.level, fuel := s.fuel - 1,
                                              entry := f.entry, returnTo := f.returnTo } :: s.frames })
                          (r := r)
                          (cf := { code := s.code, m := s.m, retPc := s.m.pc + 1,
                                   level := s.level, fuel := s.fuel - 1,
                                   entry := f.entry, returnTo := f.returnTo })
                          (rest := s.frames) (m' := m') hgoodp rfl hres hret
                        simpa [sr] using hg
                      have hsimsr := ih' sr hmsr hinvsr hgoods
                      unfold SimOK at hsimsr
                      dsimp only [sr] at hsimsr
                      unfold SimOK
                      rw [frameExec_yield s t hstep0, hft]
                      have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
                      have hexecs : exec s.code s.fuel s.m = exec s.code (s.fuel - 1) m' := by
                        calc
                          exec s.code s.fuel s.m = exec s.code ((s.fuel - 1) + 1) s.m :=
                            congrArg (fun k => exec s.code k s.m) hsuffy
                          _ = exec s.code (s.fuel - 1) m' := by simp only [exec, hstepc]
                      rw [hexecs]
                      exact hsimsr
                  | err e =>
                    have hstepc := hcs.2 e hres
                    have hft : frameExec t = .err e := by
                      unfold SimOK at iht
                      rw [← ht] at iht
                      rw [hres] at iht
                      rw [← ht]
                      rw [iht]
                    unfold SimOK
                    rw [frameExec_yield s t hstep0, hft]
                    have hsuffy : s.fuel = (s.fuel - 1) + 1 := by omega
                    have hexecs : exec s.code s.fuel s.m = .err e := by
                      rw [hsuffy]
                      simp only [exec, hstepc]
                    rw [hexecs]
                · rw [ite_eq_right hd] at hstep
                  simp only [applySummaryStep] at hstep
                  cases hst : step s.code s.m with
                  | yield m' =>
                    simp only [hst] at hstep
                    injection hstep with ht
                    exact sim_of_summary_yield s t m' hstep0 hst ht.symm hfuel iht
                  | done m' => simp only [hst] at hstep; cases hstep
                  | err e => simp only [hst] at hstep; cases hstep

theorem frameExec_simulates (code : List Ins) (m : M) (fuel : Nat)
    (hside : ∀ t : FrameState, ExecReach (frameInit code fuel m) t → CallSide t.code t.m) :
    frameExec (frameInit code fuel m) =
      match exec code fuel m with
      | .ok r => .ok r
      | .err e => .err e := by
  have hinv : InvState (frameInit code fuel m) := ⟨levelOK_two code, trivial⟩
  have h := frameExec_simulates_state (frameInit code fuel m) hinv hside
  unfold SimOK at h
  simp only [frameInit] at h ⊢
  cases hres : exec code fuel m with
  | ok r =>
    rw [hres] at h
    rw [h]
    simp [resumeWith]
  | err e =>
    rw [hres] at h
    rw [h]

theorem frameExec_of_exec_ok (code : List Ins) (m : M) (fuel : Nat) (m' : M)
    (hside : ∀ t : FrameState, ExecReach (frameInit code fuel m) t → CallSide t.code t.m)
    (h : exec code fuel m = .ok m') :
    frameExec (frameInit code fuel m) = .ok m' := by
  have hs := frameExec_simulates code m fuel hside
  rw [h] at hs
  exact hs

theorem frameExec_of_exec_err (code : List Ins) (m : M) (fuel : Nat) (e : Err)
    (hside : ∀ t : FrameState, ExecReach (frameInit code fuel m) t → CallSide t.code t.m)
    (h : exec code fuel m = .err e) :
    frameExec (frameInit code fuel m) = .err e := by
  have hs := frameExec_simulates code m fuel hside
  rw [h] at hs
  exact hs

/-- End-to-end: every `open` model result is realized by the frame machine. -/
theorem open_frame_exec (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now size : UInt64) (isLong : Bool)
    (hside : ∀ t : FrameState,
      ExecReach (frameInit openProgram 310 (openInit s a present p ts ma now size isLong)) t →
        CallSide t.code t.m) :
    match openModel s a present p ts ma now size isLong with
    | .ok (mkt', a') =>
        ∃ m', frameExec (frameInit openProgram 310
            (openInit s a present p ts ma now size isLong)) = .ok m' ∧
          m'.pc = 309 ∧ m'.stack = [] ∧ m'.mkt = mkt' ∧ m'.acct = a'
    | .error e =>
        frameExec (frameInit openProgram 310
            (openInit s a present p ts ma now size isLong)) = .err e := by
  cases hm : openModel s a present p ts ma now size isLong with
  | ok pair =>
    rcases pair with ⟨mkt', a'⟩
    have h := open_exec s a present p ts ma now size isLong
    rw [hm] at h
    simp only [OpenExec] at h
    rcases h with ⟨m', hexec, hpc, hst, hmkt, hacct⟩
    exact ⟨m', frameExec_of_exec_ok openProgram _ 310 m' hside hexec, hpc, hst, hmkt, hacct⟩
  | error e =>
    have h := open_exec s a present p ts ma now size isLong
    rw [hm] at h
    simp only [OpenExec] at h
    exact frameExec_of_exec_err openProgram _ 310 e hside h

/-- End-to-end: every `liquidate` model result is realized by the frame machine. -/
theorem liquidate_frame_exec (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now : UInt64)
    (hmulMMR : ∀ s1, accrueModel s p now = .ok s1 →
      notionalResult a.size p = 0 ∨
        U128.div (U128.mul (notionalResult a.size p) (U128.ofU64 s1.mmrBps))
          (notionalResult a.size p) = U128.ofU64 s1.mmrBps)
    (hmul100 : notionalResult a.size p = 0 ∨
      U128.div (U128.mul (notionalResult a.size p) (U128.ofU64 100))
        (notionalResult a.size p) = U128.ofU64 100)
    (hside : ∀ t : FrameState,
      ExecReach (frameInit liquidateProgram 290
        (liquidateInit s a present p ts ma now)) t → CallSide t.code t.m) :
    match liquidateModel s a present p ts ma now with
    | .ok (mkt', a', pay) =>
        ∃ m', frameExec (frameInit liquidateProgram 290
            (liquidateInit s a present p ts ma now)) = .ok m' ∧
          m'.pc = 289 ∧ m'.stack = [.coin pay] ∧ m'.mkt = mkt' ∧ m'.acct = a'
    | .error e =>
        frameExec (frameInit liquidateProgram 290
            (liquidateInit s a present p ts ma now)) = .err e := by
  cases hm : liquidateModel s a present p ts ma now with
  | ok triple =>
    rcases triple with ⟨mkt', a', pay⟩
    have h := liquidate_exec s a present p ts ma now hmulMMR hmul100
    rw [hm] at h
    simp only [LiqExec] at h
    rcases h with ⟨m', hexec, hpc, hst, hmkt, hacct⟩
    exact ⟨m', frameExec_of_exec_ok liquidateProgram _ 290 m' hside hexec,
      hpc, hst, hmkt, hacct⟩
  | error e =>
    have h := liquidate_exec s a present p ts ma now hmulMMR hmul100
    rw [hm] at h
    simp only [LiqExec] at h
    exact frameExec_of_exec_err liquidateProgram _ 290 e hside h

/-- End-to-end: every `withdraw` model result is realized by the frame machine. -/
theorem withdraw_frame_exec (s : MarketState) (a : AccountState) (present : Bool)
    (p ts ma now amount : UInt64)
    (hside : ∀ t : FrameState,
      ExecReach (frameInit withdrawProgram 200
        (withdrawInit s a present p ts ma now amount)) t → CallSide t.code t.m) :
    match withdrawModel s a present p ts ma now amount with
    | .ok (s', a') =>
        ∃ m', frameExec (frameInit withdrawProgram 200
            (withdrawInit s a present p ts ma now amount)) = .ok m' ∧
          m'.pc = 171 ∧ m'.stack = [.coin amount] ∧ m'.mkt = s' ∧ m'.acct = a' ∧
          m'.acctPresent = true
    | .error e =>
        frameExec (frameInit withdrawProgram 200
            (withdrawInit s a present p ts ma now amount)) = .err e := by
  cases hm : withdrawModel s a present p ts ma now amount with
  | ok pair =>
    rcases pair with ⟨s', a'⟩
    have h := withdraw_exec s a present p ts ma now amount
    rw [hm] at h
    rcases h with ⟨m', hexec, hpc, hst, hmkt, hacct, hpres⟩
    exact ⟨m', frameExec_of_exec_ok withdrawProgram _ 200 m' hside hexec,
      hpc, hst, hmkt, hacct, hpres⟩
  | error e =>
    have h := withdraw_exec s a present p ts ma now amount
    rw [hm] at h
    exact frameExec_of_exec_err withdrawProgram _ 200 e hside h

/-- End-to-end: every `settle_close` model result is realized by the frame machine. -/
theorem settleClose_frame_exec (s : MarketState) (a : AccountState) (price : UInt64)
    (hside : ∀ t : FrameState,
      ExecReach (frameInit settleCloseProgram 246 (scEntry s a true price)) t →
        CallSide t.code t.m) :
    match settleCloseModel s a price with
    | .ok (mkt', pay) =>
        ∃ m', frameExec (frameInit settleCloseProgram 246 (scEntry s a true price)) = .ok m' ∧
          m'.pc = 245 ∧ m'.stack = [.coin pay] ∧ m'.mkt = mkt' ∧
          m'.acct = settleCloseAcct a
    | .error e =>
        frameExec (frameInit settleCloseProgram 246 (scEntry s a true price)) = .err e := by
  cases hm : settleCloseModel s a price with
  | ok pair =>
    rcases pair with ⟨mkt', pay⟩
    have h := settleClose_exec s a price
    rw [hm] at h
    simp only [ExecOutcome] at h
    rcases h with ⟨m', hexec, hpc, hst, hmkt, hacct⟩
    exact ⟨m', frameExec_of_exec_ok settleCloseProgram _ 246 m' hside hexec,
      hpc, hst, hmkt, hacct⟩
  | error e =>
    have h := settleClose_exec s a price
    rw [hm] at h
    simp only [ExecOutcome] at h
    exact frameExec_of_exec_err settleCloseProgram _ 246 e hside h

end Spec
