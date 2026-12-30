import Spec.MoveVM

/-!
# Verified Move bytecode instruction/body codec

This file gives a machine-checked, byte-level encoder/decoder for the `Spec.Ins` subset used by the
Lean-to-Move compiler (`Spec.MoveEmit`), together with general round-trip theorems over `List UInt8`.

## Supported subset (`Encodable` / `EncodableBody`)

The codec handles exactly the `Spec.MoveEmit` body fragment:

* zero-operand opcodes: `pop` `ret` `ldTrue` `ldFalse` `readRef` `writeRef` `add` `sub` `mul`
  `div` `not` `eq` `lt` `gt` `le` `ge` `freezeRef` `castU64` `castU128`;
* ULEB128-indexed opcodes: `brTrue` `brFalse` `branch` (target), `copyLoc` `moveLoc` `stLoc`
  `mutBorrowLoc` `immBorrowLoc`, `mutBorrowField` `immBorrowField`;
* fixed-width immediates: `ldU64` (8-byte little-endian), `ldU128` (16-byte little-endian);
* the inlined constant form of `ldConst128` (see deviations below);
* `abort`, encoded as the Move v7 pair `LdU64 code; Abort`.

Every opcode number is the one in `Move.Format` (`Move/Format.lean`, the port of Mysten's
`move-binary-format`): `pop` 0x01, `ret` 0x02, `brTrue` 0x03, `brFalse` 0x04, `branch` 0x05,
`ldU64` 0x06, `ldConst` 0x07, `ldTrue` 0x08, `ldFalse` 0x09, `copyLoc` 0x0A, `moveLoc` 0x0B,
`stLoc` 0x0C, `mutBorrowLoc` 0x0D, `immBorrowLoc` 0x0E, `mutBorrowField` 0x0F,
`immBorrowField` 0x10, `readRef` 0x14, `writeRef` 0x15, `add` 0x16, `sub` 0x17, `mul` 0x18,
`div` 0x1A, `not` 0x20, `eq` 0x21, `lt` 0x23, `gt` 0x24, `le` 0x25, `ge` 0x26, `abort` 0x27,
`freezeRef` 0x2E, `ldU128` 0x32, `castU64` 0x34, `castU128` 0x35.

Note on the real Move layout (checked against `Move.Format.loadInstr`): `LdU64` is opcode 0x06
followed by a **fixed 8-byte little-endian** immediate (not ULEB), `LdU128` is opcode 0x32 followed
by 16 little-endian bytes, and only indices/branch targets are ULEB128. This file follows the real
layout. `abort` is a zero-operand opcode in v7, so `.abort c` is encoded as `LdU64 c; Abort`; the
decoder collapses that pair back to `.abort c` (and therefore requires the byte after a decoded
`ldU64` not to be the `Abort` opcode).

## Deviations / boundaries at the instruction level

* `ldConst128 v`: the real container stores `v` in the module's constant pool and emits
  `LdConst` (0x07) with a ULEB constant-pool index. Here the same opcode 0x07 and index 0 are
  followed by the 16 little-endian bytes immediately, i.e. the constant-pool entry is inlined.
  The decoder accepts only index 0 (the codec's own canonical form).
* Branch targets in `brTrue`/`brFalse`/`branch` are encoded/decoded literally as the `Nat` operand.
  In `MoveEmit`, `Ins` branch targets are instruction indices and are remapped to bytecode offsets
  before serialization; that remapping is not part of this codec and is not proved here.
* The decoder is a verified inverse of the encoder on the supported subset. It is not a full Move
  verifier: table-index bounds, version gating, non-canonical ULEB rejection and the section-table
  container are not proved or reproduced here.

## Proven results

* `readUlebAux_uleb`, `readLeAux_leBytes`: ULEB128 and fixed-LE byte readers invert their encoders.
* `decodeIns_append_encode`: for every `Encodable` instruction `i` and byte tail not starting with
  `0x27`, `decodeIns (encodeIns i ++ tail) = some (i, tail)`.
* `decodeIns_encodeIns (i) (h : Encodable i) : decodeIns (encodeIns i) = some (i, [])`.
* `decodeBody_encodeBody (prog) (h : EncodableBody prog) : decodeBody (encodeBody prog) = some prog`.
* `arithBody_roundtrip`: every body in the `Spec.Compiler.compile` fragment (`ldU64`, `add`, `sub`,
  `mul`) round-trips; the explicit predicate `ArithBody` is proved equivalent for a local mirror
  (`ArithExpr.compile`) without importing `Spec.Compiler` (concurrent edits to that file).
* Concrete checks: `exampleBody` roundtrip theorem and `#eval`s.

## Trusted computing base

This file is a verified **instruction/body codec** matching the Move opcode encodings; it does not
replace the full `.mv` container layer. In `Spec.MoveEmit`, `Move.Format.serialize` /
`Move.Format.deserialize` (section tables, identifiers, type/function/struct tables, constant pool,
wide array, metadata) remain leansui-trusted and executable-tested, not formally proved here. The
link from `MoveEmit.emitModuleNamed` / `buildBody` (including constant-pool/wide interning and
branch-offset remapping) to this codec is by matching opcode/operand conventions, not a theorem.
No `sorry`, `native_decide` or new axioms are used; the roundtrip theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Spec
namespace MoveCodec

/-! ## ULEB128 -/

def ulebEnc (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else (n % 128 + 128).toUInt8 :: ulebEnc (n / 128)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

def readUlebAux : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | _, _, [] => none
  | acc, shift, b :: rest =>
      if b.toNat < 128 then some (acc + b.toNat * 2 ^ shift, rest)
      else readUlebAux (acc + (b.toNat - 128) * 2 ^ shift) (shift + 7) rest

theorem toUInt8_toNat_of_lt {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  show (UInt8.ofNat n).toNat = n
  rw [UInt8.toNat_ofNat']
  have h256 : (2 : Nat) ^ 8 = 256 := by decide
  rw [h256]
  exact Nat.mod_eq_of_lt h

theorem readUlebAux_uleb (n : Nat) : ∀ acc shift rest,
    readUlebAux acc shift (ulebEnc n ++ rest) = some (acc + n * 2 ^ shift, rest) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc shift rest
    rw [ulebEnc.eq_1]
    by_cases hlt : n < 128
    · have hn : n.toUInt8.toNat = n := toUInt8_toNat_of_lt (by omega)
      simp only [hlt, ↓reduceIte, List.cons_append, List.nil_append]
      simp only [readUlebAux, hn, hlt, ↓reduceIte]
    · have hn128 : n % 128 < 128 := Nat.mod_lt _ (by decide)
      have hb : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 :=
        toUInt8_toNat_of_lt (by omega)
      have hsub : n % 128 + 128 - 128 = n % 128 := by omega
      have hpow : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
        rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 by decide, Nat.mul_comm]
      have hstep : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      simp only [hlt, ↓reduceIte, List.cons_append]
      simp only [readUlebAux, hb, hsub]
      have hnot : ¬ (n % 128 + 128) < 128 := by omega
      simp only [hnot, ↓reduceIte]
      rw [ih (n / 128) hstep]
      rw [hpow]
      have hdiv : n = 128 * (n / 128) + n % 128 := (Nat.div_add_mod n 128).symm
      have hcomm : 128 * (n / 128) * 2 ^ shift = n / 128 * (128 * 2 ^ shift) := by
        rw [Nat.mul_comm 128 (n / 128), Nat.mul_assoc]
      have hnr : (128 * (n / 128) + n % 128) * 2 ^ shift
          = n / 128 * (128 * 2 ^ shift) + (n % 128) * 2 ^ shift := by
        rw [Nat.add_mul, hcomm]
      have hsum : n / 128 * (128 * 2 ^ shift) + (n % 128) * 2 ^ shift
          = n * 2 ^ shift := by
        rw [← hnr]
        exact congrArg (fun x => x * 2 ^ shift) hdiv.symm
      have hnat : acc + (n % 128) * 2 ^ shift + n / 128 * (128 * 2 ^ shift)
          = acc + n * 2 ^ shift := by
        have h1 : acc + (n % 128) * 2 ^ shift + n / 128 * (128 * 2 ^ shift)
            = acc + (n / 128 * (128 * 2 ^ shift) + (n % 128) * 2 ^ shift) := by omega
        rw [h1, hsum]
      rw [hnat]

/-! ## Fixed-width little-endian integers -/

def leBytes : Nat → Nat → List UInt8
  | _, 0 => []
  | n, k + 1 => (n % 256).toUInt8 :: leBytes (n / 256) k

def readLeAux : Nat → Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | acc, _, 0, rest => some (acc, rest)
  | _, _, _ + 1, [] => none
  | acc, shift, k + 1, b :: rest =>
      readLeAux (acc + b.toNat * 2 ^ shift) (shift + 8) k rest

theorem readLeAux_leBytes (n : Nat) : ∀ k acc shift rest,
    readLeAux acc shift k (leBytes n k ++ rest)
      = some (acc + (n % 256 ^ k) * 2 ^ shift, rest) := by
  intro k
  induction k generalizing n with
  | zero =>
    intro acc shift rest
    simp [leBytes, readLeAux, Nat.mod_one]
  | succ k ih =>
    intro acc shift rest
    have hb : (n % 256).toUInt8.toNat = n % 256 := toUInt8_toNat_of_lt (Nat.mod_lt _ (by decide))
    simp only [leBytes, List.cons_append]
    simp only [readLeAux, hb]
    rw [ih (n / 256) (acc + (n % 256) * 2 ^ shift) (shift + 8) rest]
    have hpow256 : (256 : Nat) ^ (k + 1) = 256 * 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (shift + 8) = 256 * 2 ^ shift := by
      rw [Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_comm]
    have hmod : n % (256 * 256 ^ k) = n % 256 + 256 * (n / 256 % 256 ^ k) :=
      Nat.mod_mul
    have hcomm : 256 * (n / 256 % 256 ^ k) * 2 ^ shift
        = n / 256 % 256 ^ k * (256 * 2 ^ shift) := by
      rw [Nat.mul_comm 256, Nat.mul_assoc]
    have hnr : (n % 256 + 256 * (n / 256 % 256 ^ k)) * 2 ^ shift
        = n / 256 % 256 ^ k * (256 * 2 ^ shift) + (n % 256) * 2 ^ shift := by
      rw [Nat.add_mul, hcomm, Nat.add_comm]
    have hsum : n / 256 % 256 ^ k * (256 * 2 ^ shift) + (n % 256) * 2 ^ shift
        = n % 256 ^ (k + 1) * 2 ^ shift := by
      rw [← hnr, ← hmod, ← hpow256]
    have hnat : acc + (n % 256) * 2 ^ shift + n / 256 % 256 ^ k * (256 * 2 ^ shift)
        = acc + n % 256 ^ (k + 1) * 2 ^ shift := by
      have h1 : acc + (n % 256) * 2 ^ shift + n / 256 % 256 ^ k * (256 * 2 ^ shift)
          = acc + (n / 256 % 256 ^ k * (256 * 2 ^ shift) + (n % 256) * 2 ^ shift) := by
        rw [Nat.add_assoc, Nat.add_comm ((n % 256) * 2 ^ shift)]
      rw [h1, hsum]
    rw [hpow2, hnat]

/-! ## The encodable instruction subset -/

/-- Instructions of `Spec.Ins` that the codec below handles: every instruction in the
`Spec.MoveEmit` body subset, i.e. the zero-operand arithmetic/comparison/reference
opcodes, the ULEB-indexed local/field/branch opcodes, the fixed-width `ldU64`/`ldU128`
immediates and the inlined `ldConst128` constant. -/
def isEncodable : Ins → Bool
  | .pop | .ret | .add | .sub | .mul | .div | .lt | .le | .gt | .ge | .eq | .not
  | .ldTrue | .ldFalse | .readRef | .writeRef | .freezeRef | .castU64 | .castU128 => true
  | .ldU64 _ | .ldU128 _ | .ldConst128 _ => true
  | .copyLoc _ | .moveLoc _ | .stLoc _ | .immBorrowLoc _ | .mutBorrowLoc _ => true
  | .immBorrowField _ | .mutBorrowField _ => true
  | .brTrue _ | .brFalse _ | .branch _ | .abort _ => true
  | _ => false

abbrev Encodable (i : Ins) : Prop := isEncodable i = true

abbrev EncodableBody (prog : List Ins) : Prop := ∀ i ∈ prog, Encodable i

/-! ## Opcode-level encoder -/

def encodeIns : Ins → List UInt8
  | .pop => [0x01]
  | .ret => [0x02]
  | .brTrue t => 0x03 :: ulebEnc t
  | .brFalse t => 0x04 :: ulebEnc t
  | .branch t => 0x05 :: ulebEnc t
  | .ldU64 v => 0x06 :: leBytes v.toNat 8
  | .ldConst128 v => 0x07 :: 0x00 :: leBytes v.val 16
  | .ldTrue => [0x08]
  | .ldFalse => [0x09]
  | .copyLoc i => 0x0A :: ulebEnc i
  | .moveLoc i => 0x0B :: ulebEnc i
  | .stLoc i => 0x0C :: ulebEnc i
  | .mutBorrowLoc i => 0x0D :: ulebEnc i
  | .immBorrowLoc i => 0x0E :: ulebEnc i
  | .mutBorrowField k => 0x0F :: ulebEnc k
  | .immBorrowField k => 0x10 :: ulebEnc k
  | .readRef => [0x14]
  | .writeRef => [0x15]
  | .add => [0x16]
  | .sub => [0x17]
  | .mul => [0x18]
  | .div => [0x1A]
  | .not => [0x20]
  | .eq => [0x21]
  | .lt => [0x23]
  | .gt => [0x24]
  | .le => [0x25]
  | .ge => [0x26]
  | .freezeRef => [0x2E]
  | .ldU128 v => 0x32 :: leBytes v.val 16
  | .castU64 => [0x34]
  | .castU128 => [0x35]
  | .abort c => 0x06 :: (leBytes c.toNat 8 ++ [0x27])
  | _ => []

/-! ## Opcode-level decoder -/

/-- Decoded instructions are followed by a byte list which does not start with `0x27` (`Abort`) when the
instruction is `ldU64`, because the v7 `LdU64 code; Abort` pair is collapsed back to `abort code`. -/
def NotAbortHead (bs : List UInt8) : Prop := bs.head? ≠ some 0x27

def decodeIns : List UInt8 → Option (Ins × List UInt8)
  | [] => none
  | 0x01 :: rest => some (.pop, rest)
  | 0x02 :: rest => some (.ret, rest)
  | 0x03 :: rest =>
      match readUlebAux 0 0 rest with
      | some (t, r) => some (.brTrue t, r)
      | none => none
  | 0x04 :: rest =>
      match readUlebAux 0 0 rest with
      | some (t, r) => some (.brFalse t, r)
      | none => none
  | 0x05 :: rest =>
      match readUlebAux 0 0 rest with
      | some (t, r) => some (.branch t, r)
      | none => none
  | 0x06 :: rest =>
      match readLeAux 0 0 8 rest with
      | some (n, r) =>
        match r with
        | b :: r' =>
          if b == 0x27 then some (.abort (UInt64.ofNat n), r')
          else some (.ldU64 (UInt64.ofNat n), b :: r')
        | [] => some (.ldU64 (UInt64.ofNat n), [])
      | none => none
  | 0x07 :: rest =>
      match readUlebAux 0 0 rest with
      | some (idx, r) =>
        if idx == 0 then
          match readLeAux 0 0 16 r with
          | some (n, r') => some (.ldConst128 (U128.ofNat n), r')
          | none => none
        else none
      | none => none
  | 0x08 :: rest => some (.ldTrue, rest)
  | 0x09 :: rest => some (.ldFalse, rest)
  | 0x0A :: rest =>
      match readUlebAux 0 0 rest with
      | some (i, r) => some (.copyLoc i, r)
      | none => none
  | 0x0B :: rest =>
      match readUlebAux 0 0 rest with
      | some (i, r) => some (.moveLoc i, r)
      | none => none
  | 0x0C :: rest =>
      match readUlebAux 0 0 rest with
      | some (i, r) => some (.stLoc i, r)
      | none => none
  | 0x0D :: rest =>
      match readUlebAux 0 0 rest with
      | some (i, r) => some (.mutBorrowLoc i, r)
      | none => none
  | 0x0E :: rest =>
      match readUlebAux 0 0 rest with
      | some (i, r) => some (.immBorrowLoc i, r)
      | none => none
  | 0x0F :: rest =>
      match readUlebAux 0 0 rest with
      | some (k, r) => some (.mutBorrowField k, r)
      | none => none
  | 0x10 :: rest =>
      match readUlebAux 0 0 rest with
      | some (k, r) => some (.immBorrowField k, r)
      | none => none
  | 0x14 :: rest => some (.readRef, rest)
  | 0x15 :: rest => some (.writeRef, rest)
  | 0x16 :: rest => some (.add, rest)
  | 0x17 :: rest => some (.sub, rest)
  | 0x18 :: rest => some (.mul, rest)
  | 0x1A :: rest => some (.div, rest)
  | 0x20 :: rest => some (.not, rest)
  | 0x21 :: rest => some (.eq, rest)
  | 0x23 :: rest => some (.lt, rest)
  | 0x24 :: rest => some (.gt, rest)
  | 0x25 :: rest => some (.le, rest)
  | 0x26 :: rest => some (.ge, rest)
  | 0x2E :: rest => some (.freezeRef, rest)
  | 0x32 :: rest =>
      match readLeAux 0 0 16 rest with
      | some (n, r) => some (.ldU128 (U128.ofNat n), r)
      | none => none
  | 0x34 :: rest => some (.castU64, rest)
  | 0x35 :: rest => some (.castU128, rest)
  | _ => none

/-! ## Round-trip at the instruction level -/

theorem ulebEnc_zero : ulebEnc 0 = [0] := by
  rw [ulebEnc.eq_1]
  simp

@[simp] theorem readUlebAux_zero (n : Nat) (rest : List UInt8) :
    readUlebAux 0 0 (ulebEnc n ++ rest) = some (n, rest) := by
  simpa using readUlebAux_uleb n 0 0 rest

@[simp] theorem readUlebAux_zero_byte (rest : List UInt8) :
    readUlebAux 0 0 ((0 : UInt8) :: rest) = some (0, rest) := by
  have h := readUlebAux_zero 0 rest
  simpa [ulebEnc_zero] using h

theorem pow256_8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
theorem pow256_16 : (256 : Nat) ^ 16 = 2 ^ 128 := by decide

@[simp] theorem readLeAux_8 (v : UInt64) (rest : List UInt8) :
    readLeAux 0 0 8 (leBytes v.toNat 8 ++ rest) = some (v.toNat, rest) := by
  have h := readLeAux_leBytes v.toNat 8 0 0 rest
  have hlt : v.toNat < 256 ^ 8 := by
    rw [pow256_8]; exact v.toNat_lt
  simpa [Nat.mod_eq_of_lt hlt] using h

@[simp] theorem readLeAux_16 (v : U128) (rest : List UInt8) :
    readLeAux 0 0 16 (leBytes v.val 16 ++ rest) = some (v.val, rest) := by
  have h := readLeAux_leBytes v.val 16 0 0 rest
  have hlt : v.val < 256 ^ 16 := by
    calc v.val < 2 ^ 128 := v.isLt
      _ = 256 ^ 16 := pow256_16.symm
  simpa [Nat.mod_eq_of_lt hlt] using h

@[simp] theorem u128_ofNat_val (v : U128) : U128.ofNat v.val = v := by
  apply Fin.ext
  simp [U128.ofNat_val, Nat.mod_eq_of_lt v.isLt]

@[simp] theorem beq_self_u8 (b : UInt8) : (b == b) = true := by
  cases b; simp

@[simp] theorem beq_zero_nat : ((0 : Nat) == 0) = true := by decide

theorem decodeIns_append_encode (i : Ins) (h : Encodable i) (tail : List UInt8)
    (htail : NotAbortHead tail) :
    decodeIns (encodeIns i ++ tail) = some (i, tail) := by
  cases i with
  | ldU64 v =>
    rw [show encodeIns (.ldU64 v) = 0x06 :: leBytes v.toNat 8 from rfl, List.cons_append]
    cases tail with
    | nil => simp only [decodeIns, readLeAux_8, UInt64.ofNat_toNat]
    | cons b bs =>
      have hb : b ≠ 0x27 := by intro hEq; apply htail; simp [hEq]
      have hbeq : (b == 0x27) = false := by cases b; simp_all
      simp only [decodeIns, readLeAux_8, UInt64.ofNat_toNat, hbeq, Bool.false_eq_true, ↓reduceIte]
  | ldConst128 v =>
    rw [show encodeIns (.ldConst128 v) = 0x07 :: 0x00 :: leBytes v.val 16 from rfl]
    simp only [List.cons_append, decodeIns, readUlebAux_zero_byte, readLeAux_16, u128_ofNat_val,
      beq_zero_nat, ↓reduceIte]
  | ldU128 v =>
    rw [show encodeIns (.ldU128 v) = 0x32 :: leBytes v.val 16 from rfl, List.cons_append]
    simp only [decodeIns, readLeAux_16, u128_ofNat_val]
  | abort c =>
    rw [show encodeIns (.abort c) = 0x06 :: (leBytes c.toNat 8 ++ [0x27]) from rfl, List.cons_append]
    simp only [decodeIns, List.append_assoc, List.singleton_append, readLeAux_8,
      UInt64.ofNat_toNat, beq_self_u8, ↓reduceIte]
  | brTrue a =>
    rw [show encodeIns (.brTrue a) = 0x03 :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | brFalse a =>
    rw [show encodeIns (.brFalse a) = 0x04 :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | branch a =>
    rw [show encodeIns (.branch a) = 0x05 :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | copyLoc a =>
    rw [show encodeIns (.copyLoc a) = 0x0A :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | moveLoc a =>
    rw [show encodeIns (.moveLoc a) = 0x0B :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | stLoc a =>
    rw [show encodeIns (.stLoc a) = 0x0C :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | mutBorrowLoc a =>
    rw [show encodeIns (.mutBorrowLoc a) = 0x0D :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | immBorrowLoc a =>
    rw [show encodeIns (.immBorrowLoc a) = 0x0E :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | mutBorrowField a =>
    rw [show encodeIns (.mutBorrowField a) = 0x0F :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | immBorrowField a =>
    rw [show encodeIns (.immBorrowField a) = 0x10 :: ulebEnc a from rfl, List.cons_append]
    simp only [decodeIns, readUlebAux_zero]
  | pop => rfl
  | ret => rfl
  | ldTrue => rfl
  | ldFalse => rfl
  | readRef => rfl
  | writeRef => rfl
  | add => rfl
  | sub => rfl
  | mul => rfl
  | div => rfl
  | not => rfl
  | eq => rfl
  | lt => rfl
  | gt => rfl
  | le => rfl
  | ge => rfl
  | freezeRef => rfl
  | castU64 => rfl
  | castU128 => rfl
  | _ =>
    simp only [Encodable, isEncodable] at h
    exact Bool.noConfusion h

/-! ## Body-level codec -/

def encodeBody : List Ins → List UInt8
  | [] => []
  | i :: rest => encodeIns i ++ encodeBody rest

def decodeBodyAux : Nat → List UInt8 → Option (List Ins)
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, bs =>
      match decodeIns bs with
      | none => if bs.isEmpty then some [] else none
      | some (i, rest) =>
        match decodeBodyAux n rest with
        | none => none
        | some is => some (i :: is)

/-- Decode a whole instruction body (fuel = byte length). -/
def decodeBody (bs : List UInt8) : Option (List Ins) :=
  decodeBodyAux bs.length bs

theorem decodeIns_encodeIns (i : Ins) (h : Encodable i) :
    decodeIns (encodeIns i) = some (i, []) := by
  have hh : NotAbortHead ([] : List UInt8) := by simp [NotAbortHead]
  simpa using decodeIns_append_encode i h [] hh

theorem encodeIns_cons_ne_abort (i : Ins) (h : Encodable i) :
    ∃ b bs, encodeIns i = b :: bs ∧ b ≠ 0x27 := by
  cases i with
  | ldU64 v => exact ⟨0x06, leBytes v.toNat 8, rfl, by decide⟩
  | ldConst128 v => exact ⟨0x07, 0x00 :: leBytes v.val 16, rfl, by decide⟩
  | ldU128 v => exact ⟨0x32, leBytes v.val 16, rfl, by decide⟩
  | abort c => exact ⟨0x06, leBytes c.toNat 8 ++ [0x27], rfl, by decide⟩
  | brTrue a => exact ⟨0x03, ulebEnc a, rfl, by decide⟩
  | brFalse a => exact ⟨0x04, ulebEnc a, rfl, by decide⟩
  | branch a => exact ⟨0x05, ulebEnc a, rfl, by decide⟩
  | copyLoc a => exact ⟨0x0A, ulebEnc a, rfl, by decide⟩
  | moveLoc a => exact ⟨0x0B, ulebEnc a, rfl, by decide⟩
  | stLoc a => exact ⟨0x0C, ulebEnc a, rfl, by decide⟩
  | mutBorrowLoc a => exact ⟨0x0D, ulebEnc a, rfl, by decide⟩
  | immBorrowLoc a => exact ⟨0x0E, ulebEnc a, rfl, by decide⟩
  | mutBorrowField a => exact ⟨0x0F, ulebEnc a, rfl, by decide⟩
  | immBorrowField a => exact ⟨0x10, ulebEnc a, rfl, by decide⟩
  | pop => exact ⟨0x01, [], rfl, by decide⟩
  | ret => exact ⟨0x02, [], rfl, by decide⟩
  | ldTrue => exact ⟨0x08, [], rfl, by decide⟩
  | ldFalse => exact ⟨0x09, [], rfl, by decide⟩
  | readRef => exact ⟨0x14, [], rfl, by decide⟩
  | writeRef => exact ⟨0x15, [], rfl, by decide⟩
  | add => exact ⟨0x16, [], rfl, by decide⟩
  | sub => exact ⟨0x17, [], rfl, by decide⟩
  | mul => exact ⟨0x18, [], rfl, by decide⟩
  | div => exact ⟨0x1A, [], rfl, by decide⟩
  | not => exact ⟨0x20, [], rfl, by decide⟩
  | eq => exact ⟨0x21, [], rfl, by decide⟩
  | lt => exact ⟨0x23, [], rfl, by decide⟩
  | gt => exact ⟨0x24, [], rfl, by decide⟩
  | le => exact ⟨0x25, [], rfl, by decide⟩
  | ge => exact ⟨0x26, [], rfl, by decide⟩
  | freezeRef => exact ⟨0x2E, [], rfl, by decide⟩
  | castU64 => exact ⟨0x34, [], rfl, by decide⟩
  | castU128 => exact ⟨0x35, [], rfl, by decide⟩
  | _ =>
    simp only [Encodable, isEncodable] at h
    exact Bool.noConfusion h

theorem encodeIns_notAbortHead (i : Ins) (h : Encodable i) :
    NotAbortHead (encodeIns i) := by
  obtain ⟨b, bs, hb, hne⟩ := encodeIns_cons_ne_abort i h
  show (encodeIns i).head? ≠ some 0x27
  rw [hb]
  simp only [List.head?_cons]
  intro hc
  exact hne (Option.some.inj hc)

theorem encodeBody_notAbortHead (prog : List Ins) (h : EncodableBody prog) :
    NotAbortHead (encodeBody prog) := by
  cases prog with
  | nil => simp [NotAbortHead, encodeBody]
  | cons i rest =>
    have hi : Encodable i := h i (by simp)
    obtain ⟨b, bs, hb, hne⟩ := encodeIns_cons_ne_abort i hi
    show (encodeBody (i :: rest)).head? ≠ some 0x27
    rw [show encodeBody (i :: rest) = encodeIns i ++ encodeBody rest from rfl, hb]
    simp only [List.cons_append, List.head?_cons]
    intro hc
    exact hne (Option.some.inj hc)

theorem decodeBodyAux_encodeBody (prog : List Ins) :
    EncodableBody prog → ∀ (n : Nat) (bs : List UInt8), encodeBody prog = bs → bs.length ≤ n →
      decodeBodyAux n bs = some prog := by
  induction prog with
  | nil =>
    intro h n bs hbs hn
    subst hbs
    cases n with
    | zero => rfl
    | succ n =>
      change decodeBodyAux (n + 1) [] = some []
      simp [decodeBodyAux, decodeIns]
  | cons i rest ih =>
    intro h n bs hbs hn
    have hi : Encodable i := h i (by simp)
    have hrest : EncodableBody rest := fun j hj => h j (by simp [hj])
    have hpos : 1 ≤ (encodeIns i).length := by
      obtain ⟨b, bs', hb, _⟩ := encodeIns_cons_ne_abort i hi
      rw [hb]
      simp
    have hlen : (encodeBody (i :: rest)).length
        = (encodeIns i).length + (encodeBody rest).length := by
      simp [encodeBody, List.length_append]
    subst hbs
    cases n with
    | zero => omega
    | succ n =>
      have hrestlen : (encodeBody rest).length ≤ n := by omega
      rw [show encodeBody (i :: rest) = encodeIns i ++ encodeBody rest from rfl]
      simp only [decodeBodyAux]
      rw [decodeIns_append_encode i hi (encodeBody rest) (encodeBody_notAbortHead rest hrest)]
      simp only
      rw [ih hrest n (encodeBody rest) rfl hrestlen]

theorem decodeBody_encodeBody (prog : List Ins) (h : EncodableBody prog) :
    decodeBody (encodeBody prog) = some prog :=
  decodeBodyAux_encodeBody prog h (encodeBody prog).length (encodeBody prog) rfl (Nat.le_refl _)
/-! ## The `Spec.Compiler` arithmetic fragment -/

/-- Shapes of instructions produced by `Spec.Compiler.compile`: `ldU64`, `add`, `sub`, `mul`. -/
def ArithBody (prog : List Ins) : Prop :=
  ∀ i ∈ prog, i = .add ∨ i = .sub ∨ i = .mul ∨ ∃ n, i = .ldU64 n

theorem arithBody_append {p q : List Ins} (hp : ArithBody p) (hq : ArithBody q) :
    ArithBody (p ++ q) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem arithBody_encodable {prog : List Ins} (h : ArithBody prog) : EncodableBody prog := by
  intro i hi
  rcases h i hi with rfl | rfl | rfl | ⟨n, rfl⟩ <;> first | rfl | decide

/-- Every body in the compiler's arithmetic fragment is decodable after encoding. -/
theorem arithBody_roundtrip (prog : List Ins) (h : ArithBody prog) :
    decodeBody (encodeBody prog) = some prog :=
  decodeBody_encodeBody prog (arithBody_encodable h)

/-- A local mirror of `Spec.Compiler.Expr` (not imported: `Spec/Compiler.lean` is edited by other work, and
the codec is independent of it). -/
inductive ArithExpr where
  | const (n : UInt64)
  | add (a b : ArithExpr)
  | sub (a b : ArithExpr)
  | mul (a b : ArithExpr)
  deriving Repr, DecidableEq, Inhabited

/-- The same postfix compilation as `Spec.Compiler.compile`. -/
def ArithExpr.compile : ArithExpr → List Ins
  | .const n => [.ldU64 n]
  | .add a b => compile a ++ compile b ++ [.add]
  | .sub a b => compile a ++ compile b ++ [.sub]
  | .mul a b => compile a ++ compile b ++ [.mul]

theorem compileArith_arithBody (e : ArithExpr) : ArithBody e.compile := by
  induction e with
  | const n =>
    intro i hi
    simp only [ArithExpr.compile, List.mem_singleton] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
  | add a b iha ihb =>
    intro i hi
    simp only [ArithExpr.compile, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · exact iha i hi
    · exact ihb i hi
    · subst hi; exact Or.inl rfl
  | sub a b iha ihb =>
    intro i hi
    simp only [ArithExpr.compile, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · exact iha i hi
    · exact ihb i hi
    · subst hi; exact Or.inr (Or.inl rfl)
  | mul a b iha ihb =>
    intro i hi
    simp only [ArithExpr.compile, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · exact iha i hi
    · exact ihb i hi
    · subst hi; exact Or.inr (Or.inr (Or.inl rfl))

theorem compileArith_encodable (e : ArithExpr) : EncodableBody e.compile :=
  arithBody_encodable (compileArith_arithBody e)

theorem compileArith_roundtrip (e : ArithExpr) :
    decodeBody (encodeBody e.compile) = some e.compile :=
  decodeBody_encodeBody e.compile (compileArith_encodable e)

/-! ## Concrete checks -/

/-- A concrete body covering every codec form: local/field ULEB indices, references, `ldU64`,
`ldU128`, inlined `ldConst128`, arithmetic/comparison booleans, branches, casts, `abort`. -/
def exampleBody : List Ins :=
  [.copyLoc 0, .immBorrowField 1, .readRef, .ldU64 7, .add, .ldU128 (U128.ofNat 3),
   .ldConst128 (U128.ofNat 4), .lt, .not, .eq, .ldTrue, .ldFalse, .pop, .brFalse 9,
   .branch 2, .stLoc 2, .div, .freezeRef, .castU64, .castU128, .writeRef, .abort 5, .ret]

example : EncodableBody exampleBody := by decide

example : decodeBody (encodeBody exampleBody) = some exampleBody :=
  decodeBody_encodeBody exampleBody (by decide)

example : encodeBody [.ldU64 1, .add, .ret] = [0x06, 1, 0, 0, 0, 0, 0, 0, 0, 0x16, 0x02] := by decide

#eval (decodeBody (encodeBody exampleBody) == some exampleBody)
#eval (encodeBody [.ldU64 1, .abort 1, .ret]).length

end MoveCodec
end Spec
