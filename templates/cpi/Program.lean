import Kit

/-!
# A payment, proven

The `--cpi` template: a block that pays `amt` out of a coin and sends the new coin to `recipient`, using the PTB's
native `SplitCoins` and `TransferObjects` (the "call" leaves Move altogether). The theorem says the block creates and
destroys no money: the supply of every coin type is the same before and after.
-/

namespace Program

open Kit

/-- The coin type this template pays in. -/
def suiTy : String := "0x2::sui::SUI"

/-- `SplitCoins` of one amount: the new coin's id. -/
def splitOne (coin : ObjectId) (amt : UInt64) : PTBM ObjectId := do
  let outs ← splitCoin coin [amt]
  match outs with
  | [c] => return c
  | _ => PTBM.fail .unexpectedSplitResult

/-- The block: split `amt` off `coin` and send the new coin to `recipient`. -/
def payPTB (coin : ObjectId) (amt : UInt64) (recipient : Address) : PTBM Unit := do
  let c ← splitOne coin amt
  transferObject c recipient

theorem splitOne_ok {coin : ObjectId} {amt : UInt64} {c : ObjectId} {s s' : PTBState}
    (h : splitOne coin amt s = .ok c s') :
    ∃ outs, splitCoin coin [amt] s = .ok outs s' ∧ c ∈ outs := by
  unfold splitOne at h
  obtain ⟨outs, s1, h1, h2⟩ := PTBM.bind_ok h
  refine ⟨outs, h1, ?_⟩
  cases outs with
  | nil => simp [PTBM.fail_apply] at h2
  | cons c' t =>
    cases t with
    | nil =>
      simp only [PTBM.pure_apply] at h2
      injection h2 with h2
      subst h2
      exact List.mem_cons_self ..
    | cons _ _ => simp [PTBM.fail_apply] at h2

/-- A successful payment conserves the supply of every coin: the block mints and burns nothing. -/
theorem pay_supply {coin : ObjectId} {amt : UInt64} {recipient : Address} {s s' : PTBState} {u : Unit}
    (hwf : s.WF) (h : payPTB coin amt recipient s = .ok u s') : ∀ ty, supply ty s' = supply ty s := by
  intro ty
  unfold payPTB at h
  obtain ⟨c, s1, h1, h2⟩ := PTBM.bind_ok h
  obtain ⟨outs, hsplit, _⟩ := splitOne_ok h1
  obtain ⟨_, _, _, _, _, _, _, _, _, hwf1, hsup1⟩ := splitCoin_ok hwf hsplit
  obtain ⟨_, _, _, hsup2, _⟩ := transferObject_ok hwf1 h2
  rw [hsup2 ty, hsup1 ty]

end Program
