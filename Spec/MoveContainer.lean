import Spec.MoveEmit
import Spec.MoveCodec

/-!
# Verified Sui Move v7 `.mv` container codec

This file models the container layer around the bytecode body handled by `Spec.MoveCodec`:
the `.mv` magic/version prefix, the section directory (table headers with byte offsets and byte
sizes), and the canonical tables emitted by `Spec.MoveEmit.emitModule`:

* module handles, datatype handles, function handles;
* signatures (parameter, return, local);
* identifiers and the 32-byte address identifier;
* optionally the constant pool;
* struct definitions, function definitions (code unit), and field handles.

`MiniModule` is a semantic model of the minimal Sui Move v7 module produced by `Spec.MoveEmit`:
one public function, one `State` struct of `u64` fields, an optional u128 constant pool, and the
body opcodes in the emitter's subset. `serializeContainer` mirrors the real serializer
(`Move.Format.serialize` at `VERSION_7`, publishable flavor) byte for byte for this shape, and
`deserializeContainer` parses that layout back into a `MiniModule`. The main result is the general
roundtrip

  `deserializeContainer_serializeContainer (m : MiniModule) : deserializeContainer (serializeContainer m) = some m`.

The concrete checks at the bottom compare `serializeContainer` against `Spec.emitBytes` for
`addProgram`, `subProgram`, `guardProgram`, `notionalProgram`, `fundingDeltaProgram`, and a module
exercising constants, `ldU64`, `ldU128` and `abort`; they also decode the real emitted bytes with
`Spec.decodeBytes` / `Spec.moveEmitResolveProgram` and check the body roundtrip.

## Supported subset and boundary versus `Move.Format`

The model deliberately covers the canonical emitted module only: version 7, publishable flavor,
self module handle index 0, one module/datatype/function handle, three signatures, 3+`fieldCount`
identifiers with the `State`/`f0..` naming convention, one zero address, optional u128 constants,
one struct definition of `u64` fields, one public non-entry function with no jump tables, and
field handles `(0, i)`. Empty optional constant table is omitted exactly as the real serializer
does; the field-handle section is always present (the emitter always emits at least one field).
Fields outside that shape (metadata, friends, instantiations, enums/variants, type parameters,
multiple modules/functions/structs, non-u64 fields, jump tables, other opcodes) are not modeled.
The verified roundtrip is over all `MiniModule` values of this model; it does not enforce Move's
numeric table bounds (indices/lengths ≤ 65535, locals ≤ 255, etc.), which the emitter already
respects. Offset validation in the directory is not checked by the decoder (sizes are used to
split sections; offsets are parsed and discarded), so the decoder accepts the real layout produced
by the serializer but is more permissive about redundant offsets.

Trust boundary: the link to the real emitter is executable (byte equality against
`Spec.emitBytes` and decoding through `Spec.decodeBytes`), not a theorem about
`Move.Format.serialize`/`deserialize` internals. No `sorry`, `native_decide`, or new axioms are
used; `#print axioms deserializeContainer_serializeContainer` reports only `[propext, Quot.sound]`
(no `Classical.choice` is needed).
-/

namespace Spec
namespace MoveContainer

open Spec.MoveCodec (ulebEnc readUlebAux)
open Move.Format

/-! ## Fixed-size byte blocks -/

/-- A list of exactly `n` bytes (used for fixed-width immediates and 32-byte addresses). -/
structure ByteBlock (n : Nat) where
  data : List UInt8
  size_eq : data.length = n
  deriving Repr

instance {n : Nat} : BEq (ByteBlock n) where
  beq a b := a.data == b.data

theorem ByteBlock.ext {n : Nat} {a b : ByteBlock n} (h : a.data = b.data) : a = b := by
  cases a
  cases b
  simp_all

@[simp] theorem ByteBlock.data_length {n : Nat} (b : ByteBlock n) : b.data.length = n :=
  b.size_eq

/-! ## Semantic model of the emitted minimal module -/

/-- The bytecode instruction subset emitted by `Spec.MoveEmit`. `ldU64`/`ldU128` carry their
little-endian immediates; `ldConst` is a ULEB index into `MiniModule.constants`; branch operands
are byte offsets, and local/field operands are ULEB indices. -/
inductive MiniInstr where
  | pop | ret | ldTrue | ldFalse | readRef | writeRef | add | sub | mul | div
  | not | eq | lt | gt | le | ge | abort | freezeRef | castU64 | castU128
  | brTrue (t : Nat)
  | brFalse (t : Nat)
  | branch (t : Nat)
  | ldU64 (v : ByteBlock 8)
  | ldU128 (v : ByteBlock 16)
  | ldConst (idx : Nat)
  | copyLoc (i : Nat)
  | moveLoc (i : Nat)
  | stLoc (i : Nat)
  | mutBorrowLoc (i : Nat)
  | immBorrowLoc (i : Nat)
  | mutBorrowField (i : Nat)
  | immBorrowField (i : Nat)
  deriving BEq, Repr

/-- A minimal emitted Sui Move v7 module: module/function names, the number of `u64` fields in
`State`, the parameter shape, locals count, body code, u128 constant-pool payloads and the address
identifier. The remaining handle/signature/struct tables are canonical functions of these fields
(see `modulePayloads`). -/
structure MiniModule where
  modName : List UInt8
  fnName : List UInt8
  fieldCount : Nat
  paramStateRef : Bool
  localTypes : Nat
  codeLocals : Nat
  code : List MiniInstr
  constants : List (List UInt8)
  address : ByteBlock 32
  deriving BEq, Repr

/-! ## Low-level byte parsers -/

/-- Read exactly `n` raw bytes from the front of a byte list, returning them and the remainder. -/
def parseBytesN (n : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ bs.length then
    some (bs.take n, bs.drop n)
  else none

theorem parseBytesN_append {n : Nat} {xs rest : List UInt8} (h : xs.length = n) :
    parseBytesN n (xs ++ rest) = some (xs, rest) := by
  have hle : n ≤ (xs ++ rest).length := by
    rw [List.length_append, ← h]
    exact Nat.le_add_right _ _
  have htake : (xs ++ rest).take n = xs := by simp [h]
  have hdrop : (xs ++ rest).drop n = rest := by simp [h]
  unfold parseBytesN
  rw [ite_eq_left hle]
  simp [htake, hdrop]

/-- Read a `ByteBlock n`. -/
def readByteBlock (n : Nat) (bs : List UInt8) : Option (ByteBlock n × List UInt8) :=
  if h : n ≤ bs.length then
    some (⟨bs.take n, by
      rw [List.length_take]
      exact Nat.min_eq_left h⟩, bs.drop n)
  else none

theorem readByteBlock_append {n : Nat} (b : ByteBlock n) (rest : List UInt8) :
    readByteBlock n (b.data ++ rest) = some (b, rest) := by
  have hle : n ≤ (b.data ++ rest).length := by
    have hlen : b.data.length = n := b.size_eq
    rw [List.length_append]
    omega
  have htake : (b.data ++ rest).take n = b.data := by simp [b.size_eq]
  have hdrop : (b.data ++ rest).drop n = rest := by simp [b.size_eq]
  unfold readByteBlock
  rw [dite_eq_left hle]
  exact congrArg some (Prod.ext (ByteBlock.ext htake) hdrop)

/-- A parser of bytes: consumes a prefix and returns a value plus the unconsumed suffix. -/
abbrev ByteParser (α : Type) := List UInt8 -> Option (α × List UInt8)

/-- Apply `p` a fixed number of times, returning the collected values. -/
def parseN {α : Type} (p : ByteParser α) : Nat → ByteParser (List α)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
      match p bs with
      | none => none
      | some (a, r) =>
          match parseN p n r with
          | none => none
          | some (as, r') => some (a :: as, r')

theorem parseN_encode {α : Type} (p : ByteParser α) (enc : α → List UInt8)
    (hp : ∀ a tail, p (enc a ++ tail) = some (a, tail)) :
    ∀ (xs : List α) (tail : List UInt8),
      parseN p xs.length (xs.flatMap enc ++ tail) = some (xs, tail) := by
  intro xs
  induction xs with
  | nil => intro tail; simp [parseN]
  | cons a rest ih =>
      intro tail
      rw [List.length_cons, List.flatMap_cons, List.append_assoc]
      change (match p (enc a ++ (rest.flatMap enc ++ tail)) with
        | none => none
        | some (a', r) =>
            match parseN p rest.length r with
            | none => none
            | some (as, r') => some (a' :: as, r')) = some (a :: rest, tail)
      rw [hp a (rest.flatMap enc ++ tail)]
      simp only
      rw [ih tail]

/-- Exact parser: apply `p` and require that no bytes remain. -/
def parseExact {α : Type} (p : ByteParser α) (bs : List UInt8) : Option α :=
  match p bs with
  | some (a, []) => some a
  | _ => none

/-! ## Instruction encoder/decoder -/

def encodeInstr : MiniInstr → List UInt8
  | .pop => [0x01]
  | .ret => [0x02]
  | .brTrue t => 0x03 :: ulebEnc t
  | .brFalse t => 0x04 :: ulebEnc t
  | .branch t => 0x05 :: ulebEnc t
  | .ldU64 v => 0x06 :: v.data
  | .ldConst idx => 0x07 :: ulebEnc idx
  | .ldTrue => [0x08]
  | .ldFalse => [0x09]
  | .copyLoc i => 0x0A :: ulebEnc i
  | .moveLoc i => 0x0B :: ulebEnc i
  | .stLoc i => 0x0C :: ulebEnc i
  | .mutBorrowLoc i => 0x0D :: ulebEnc i
  | .immBorrowLoc i => 0x0E :: ulebEnc i
  | .mutBorrowField i => 0x0F :: ulebEnc i
  | .immBorrowField i => 0x10 :: ulebEnc i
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
  | .abort => [0x27]
  | .freezeRef => [0x2E]
  | .ldU128 v => 0x32 :: v.data
  | .castU64 => [0x34]
  | .castU128 => [0x35]

def decodeInstr : ByteParser MiniInstr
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
      match readByteBlock 8 rest with
      | some (v, r) => some (.ldU64 v, r)
      | none => none
  | 0x07 :: rest =>
      match readUlebAux 0 0 rest with
      | some (idx, r) => some (.ldConst idx, r)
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
      | some (i, r) => some (.mutBorrowField i, r)
      | none => none
  | 0x10 :: rest =>
      match readUlebAux 0 0 rest with
      | some (i, r) => some (.immBorrowField i, r)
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
  | 0x27 :: rest => some (.abort, rest)
  | 0x2E :: rest => some (.freezeRef, rest)
  | 0x32 :: rest =>
      match readByteBlock 16 rest with
      | some (v, r) => some (.ldU128 v, r)
      | none => none
  | 0x34 :: rest => some (.castU64, rest)
  | 0x35 :: rest => some (.castU128, rest)
  | _ => none

def encodeInstrs (xs : List MiniInstr) : List UInt8 :=
  xs.flatMap encodeInstr

theorem decodeInstr_append_encode (i : MiniInstr) (tail : List UInt8) :
    decodeInstr (encodeInstr i ++ tail) = some (i, tail) := by
  cases i <;> simp [encodeInstr, decodeInstr, MoveCodec.readUlebAux_zero, readByteBlock_append]

theorem parseNInstr_encode (xs : List MiniInstr) (tail : List UInt8) :
    parseN decodeInstr xs.length (encodeInstrs xs ++ tail) = some (xs, tail) :=
  parseN_encode decodeInstr encodeInstr decodeInstr_append_encode xs tail

/-! ## Table payload encoders -/

def encodeIdentifiers (ids : List (List UInt8)) : List UInt8 :=
  ids.flatMap (fun s => ulebEnc s.length ++ s)

def encodeConstant (data : List UInt8) : List UInt8 :=
  0x04 :: (ulebEnc data.length ++ data)

def encodeConstants (cs : List (List UInt8)) : List UInt8 :=
  cs.flatMap encodeConstant

def encodeFieldDefNames (names : List Nat) : List UInt8 :=
  names.flatMap (fun k => ulebEnc k ++ [0x03])

def encodeFieldHandlePairs (ps : List (Nat × Nat)) : List UInt8 :=
  ps.flatMap (fun (o, f) => ulebEnc o ++ ulebEnc f)

def structFieldNames (n : Nat) : List Nat :=
  (List.range n).map (fun i => 3 + i)

def moduleIdentifiers (m : MiniModule) : List (List UInt8) :=
  [m.modName, m.fnName, "State".toUTF8.toList] ++
    ((List.range m.fieldCount).map (fun i => ("f" ++ toString i).toUTF8.toList))

def payloadModuleHandles : List UInt8 := [0x00, 0x00]

def payloadDatatypeHandles : List UInt8 := [0x00, 0x02, 0x07, 0x00]

def payloadFunctionHandles : List UInt8 := [0x00, 0x01, 0x00, 0x01, 0x00]

def payloadSignatures (m : MiniModule) : List UInt8 :=
  let param : List UInt8 :=
    if m.paramStateRef then
      ulebEnc 2 ++ [0x07, 0x08, 0x00] ++ [0x03]
    else
      ulebEnc 2 ++ [0x03, 0x03]
  param ++ [0x00] ++ ulebEnc m.localTypes ++
    (List.replicate m.localTypes [0x03]).flatten

def payloadIdentifiers (m : MiniModule) : List UInt8 :=
  encodeIdentifiers (moduleIdentifiers m)

def payloadAddress (m : MiniModule) : List UInt8 :=
  m.address.data

def payloadConstantPool (m : MiniModule) : List UInt8 :=
  encodeConstants m.constants

def payloadStructDefsCore (cnt : Nat) : List UInt8 :=
  [0x00, 0x02] ++ ulebEnc cnt ++ encodeFieldDefNames (structFieldNames cnt)

def payloadStructDefs (m : MiniModule) : List UInt8 :=
  payloadStructDefsCore m.fieldCount

def payloadFunctionDefsCore (locals : Nat) (code : List MiniInstr) : List UInt8 :=
  [0x00, 0x01, 0x00, 0x00] ++ ulebEnc locals ++ ulebEnc code.length ++
    encodeInstrs code ++ [0x00]

def payloadFunctionDefs (m : MiniModule) : List UInt8 :=
  payloadFunctionDefsCore m.codeLocals m.code

def payloadFieldHandles (m : MiniModule) : List UInt8 :=
  encodeFieldHandlePairs ((List.range m.fieldCount).map (fun i => (0, i)))

/-- Non-empty sections in the exact order written by `Move.Format.serialize` (serializer table
order): module handles, datatype handles, function handles, signatures, identifiers, address
identifiers, optional constant pool, struct definitions, function definitions, field handles. -/
def modulePayloads (m : MiniModule) : List (Nat × List UInt8) :=
  [(0x01, payloadModuleHandles),
   (0x02, payloadDatatypeHandles),
   (0x03, payloadFunctionHandles),
   (0x05, payloadSignatures m),
   (0x07, payloadIdentifiers m),
   (0x08, payloadAddress m)] ++
  (match m.constants with
   | [] => []
   | _ :: _ => [(0x06, payloadConstantPool m)]) ++
  [(0x0A, payloadStructDefs m),
   (0x0C, payloadFunctionDefs m),
   (0x0D, payloadFieldHandles m)]

/-! ## Container serializer -/

def encodeSectionEntry (kind offset size : Nat) : List UInt8 :=
  kind.toUInt8 :: (ulebEnc offset ++ ulebEnc size)

def encodeHeaderEntriesAux (off : Nat) : List (Nat × List UInt8) → List UInt8
  | [] => []
  | (k, p) :: rest =>
      encodeSectionEntry k off p.length ++ encodeHeaderEntriesAux (off + p.length) rest

def magicBytes : List UInt8 := [0xA1, 0x1C, 0xEB, 0x0B]

/-- Sui v7 encoded version `(SUI_FLAVOR <<< 24) ||| 7` in little-endian. -/
def versionBytes : List UInt8 := [0x07, 0x00, 0x00, 0x05]

/-- Serialize a `MiniModule` to the real Sui Move v7 `.mv` container layout. -/
def serializeContainer (m : MiniModule) : List UInt8 :=
  let payloads := modulePayloads m
  magicBytes ++ versionBytes ++ ulebEnc payloads.length ++
    encodeHeaderEntriesAux 0 payloads ++ payloads.flatMap (fun e => e.2) ++ [0x00]

/-! ## Table payload decoders -/

def parseIdentifier : ByteParser (List UInt8)
  | bs =>
      match readUlebAux 0 0 bs with
      | some (len, r) =>
          match parseBytesN len r with
          | some (name, r') => some (name, r')
          | none => none
      | none => none

def parseConstant : ByteParser (List UInt8)
  | 0x04 :: rest =>
      match readUlebAux 0 0 rest with
      | some (len, r) =>
          match parseBytesN len r with
          | some (data, r') => some (data, r')
          | none => none
      | none => none
  | _ => none

def parseFieldDef : ByteParser Unit
  | bs =>
      match readUlebAux 0 0 bs with
      | some (_, r) =>
          match r with
          | 0x03 :: r' => some ((), r')
          | _ => none
      | none => none

def parseFieldHandle : ByteParser (Nat × Nat)
  | bs =>
      match readUlebAux 0 0 bs with
      | some (owner, r1) =>
          match readUlebAux 0 0 r1 with
          | some (field, r2) => some ((owner, field), r2)
          | none => none
      | none => none

/-- Parse the identifier table for exactly `n` records. -/
def parseIdentifiersN (n : Nat) (bs : List UInt8) :
    Option (List (List UInt8) × List UInt8) :=
  parseN parseIdentifier n bs

def takeU64Tokens : Nat → List UInt8 → Option (List UInt8)
  | 0, rest => some rest
  | n + 1, 0x03 :: rest => takeU64Tokens n rest
  | _, _ => none

/-- Parse a canonical signatures payload: two-token parameter signature, empty return signature,
and `localTypes` copies of the u64 token. -/
def parseAfterParam (b : Bool) : ByteParser (Bool × Nat)
  | 0x00 :: rest =>
      match readUlebAux 0 0 rest with
      | some (n, r1) =>
          match takeU64Tokens n r1 with
          | some r2 => some ((b, n), r2)
          | none => none
      | none => none
  | _ => none

def parseSignaturesBody : ByteParser (Bool × Nat)
  | 0x02 :: 0x07 :: 0x08 :: 0x00 :: 0x03 :: rest => parseAfterParam true rest
  | 0x02 :: 0x03 :: 0x03 :: rest => parseAfterParam false rest
  | _ => none

def parseStructDefsBody : ByteParser Nat
  | 0x00 :: 0x02 :: rest =>
      match readUlebAux 0 0 rest with
      | some (cnt, r1) =>
          match parseN parseFieldDef cnt r1 with
          | some (_, r2) => some (cnt, r2)
          | none => none
      | none => none
  | _ => none

def parseFunctionDefsBody : ByteParser (Nat × List MiniInstr)
  | 0x00 :: 0x01 :: 0x00 :: 0x00 :: rest =>
      match readUlebAux 0 0 rest with
      | some (locals, r1) =>
          match readUlebAux 0 0 r1 with
          | some (cnt, r2) =>
              match parseN decodeInstr cnt r2 with
              | some (instrs, r3) =>
                  match r3 with
                  | 0x00 :: r4 => some ((locals, instrs), r4)
                  | _ => none
              | none => none
          | none => none
      | none => none
  | _ => none

/-- Parse a constant-pool payload of unknown record count. -/
def parseConstantsAux : Nat → ByteParser (List (List UInt8))
  | 0, bs => if bs.isEmpty then some ([], bs) else none
  | _ + 1, [] => some ([], [])
  | n + 1, bs =>
      match parseConstant bs with
      | none => none
      | some (c, r) =>
          match parseConstantsAux n r with
          | none => none
          | some (cs, r') => some (c :: cs, r')

def decodeConstantsPayload (bs : List UInt8) : Option (List (List UInt8)) :=
  match parseConstantsAux bs.length bs with
  | some (cs, []) => some cs
  | _ => none

/-- Decode the signatures payload to `(paramStateRef, localTypes)`. -/
def decodeSignaturesPayload (bs : List UInt8) : Option (Bool × Nat) :=
  parseExact parseSignaturesBody bs

/-- Decode identifiers payload for `count` records to `(modName, fnName)`. -/
def decodeIdentifiersPayload (count : Nat) (bs : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  match parseIdentifiersN count bs with
  | some (ids, []) =>
      match ids with
      | a :: b :: _ => some (a, b)
      | _ => none
  | _ => none

/-- Decode the 32-byte address payload. -/
def decodeAddressPayload (bs : List UInt8) : Option (ByteBlock 32) :=
  if h : bs.length = 32 then some ⟨bs, h⟩ else none

/-- Decode struct definitions payload to `fieldCount`. -/
def decodeStructDefsPayload (bs : List UInt8) : Option Nat :=
  parseExact parseStructDefsBody bs

/-- Decode function definitions payload to `(codeLocals, code, fieldHandles remainder empty)`. -/
def decodeFunctionDefsPayload (bs : List UInt8) : Option (Nat × List MiniInstr) :=
  parseExact parseFunctionDefsBody bs

/-- Decode field handles payload for exactly `count` entries. -/
def decodeFieldHandlesPayload (count : Nat) (bs : List UInt8) : Option Unit :=
  match parseN parseFieldHandle count bs with
  | some (_, []) => some ()
  | _ => none

def decodeModuleHandlesPayload : List UInt8 → Option Unit
  | [0x00, 0x00] => some ()
  | _ => none

def decodeDatatypeHandlesPayload : List UInt8 → Option Unit
  | [0x00, 0x02, 0x07, 0x00] => some ()
  | _ => none

def decodeFunctionHandlesPayload : List UInt8 → Option Unit
  | [0x00, 0x01, 0x00, 0x01, 0x00] => some ()
  | _ => none

@[simp] theorem ulebEnc_two : ulebEnc 2 = [0x02] := by
  rw [ulebEnc.eq_1]
  simp

theorem parseIdentifier_append_encode (s : List UInt8) (tail : List UInt8) :
    parseIdentifier ((ulebEnc s.length ++ s) ++ tail) = some (s, tail) := by
  simp [parseIdentifier, MoveCodec.readUlebAux_zero, parseBytesN_append]

theorem parseConstant_append_encode (data : List UInt8) (tail : List UInt8) :
    parseConstant (0x04 :: ((ulebEnc data.length ++ data) ++ tail)) = some (data, tail) := by
  simp [parseConstant, MoveCodec.readUlebAux_zero, parseBytesN_append]

theorem parseFieldDef_append_encode (k : Nat) (tail : List UInt8) :
    parseFieldDef (ulebEnc k ++ (0x03 :: tail)) = some ((), tail) := by
  simp [parseFieldDef, MoveCodec.readUlebAux_zero]

theorem parseFieldHandle_append_encode (o f : Nat) (tail : List UInt8) :
    parseFieldHandle ((ulebEnc o ++ ulebEnc f) ++ tail) = some ((o, f), tail) := by
  simp [parseFieldHandle, MoveCodec.readUlebAux_zero]

theorem takeU64Tokens_replicate (n : Nat) (tail : List UInt8) :
    takeU64Tokens n (List.replicate n (0x03 : UInt8) ++ tail) = some tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append]
      simp [takeU64Tokens, ih]

theorem parseAfterParam_append_encode (b : Bool) (n : Nat) (tail : List UInt8) :
    parseAfterParam b (0x00 :: (ulebEnc n ++
      (List.replicate n (0x03 : UInt8) ++ tail))) = some ((b, n), tail) := by
  simp [parseAfterParam, MoveCodec.readUlebAux_zero, takeU64Tokens_replicate]

theorem parseSignaturesBody_append_encode (b : Bool) (n : Nat) (tail : List UInt8) :
    parseSignaturesBody
      ((if b then
          ulebEnc 2 ++ [0x07, 0x08, 0x00] ++ [0x03]
        else
          ulebEnc 2 ++ [0x03, 0x03]) ++
        [0x00] ++ ulebEnc n ++
        (List.replicate n ([0x03] : List UInt8)).flatten ++ tail) = some ((b, n), tail) := by
  cases b <;> simp [parseSignaturesBody, parseAfterParam_append_encode, ulebEnc_two,
    List.append_assoc]

/-! ## Container deserializer -/

structure SectionEntry where
  kind : Nat
  size : Nat
  deriving BEq, Repr

def parseSectionEntry : ByteParser SectionEntry
  | k :: rest =>
      match readUlebAux 0 0 rest with
      | some (_, r1) =>
          match readUlebAux 0 0 r1 with
          | some (sz, r2) => some (⟨k.toNat, sz⟩, r2)
          | none => none
      | none => none
  | [] => none

def parseTableEntries (n : Nat) (bs : List UInt8) :
    Option (List SectionEntry × List UInt8) :=
  parseN parseSectionEntry n bs

def splitSections : List Nat → ByteParser (List (List UInt8))
  | [], bs => some ([], bs)
  | n :: ns, bs =>
      match parseBytesN n bs with
      | none => none
      | some (sec, r) =>
          match splitSections ns r with
          | none => none
          | some (secs, r') => some (sec :: secs, r')

def parseSelfIdx : List UInt8 → Option Unit
  | [0x00] => some ()
  | _ => none

theorem parseSelfIdx_zero : parseSelfIdx [0x00] = some () := rfl

theorem parseNFieldDefs_encode (names : List Nat) (tail : List UInt8) :
    parseN parseFieldDef names.length (encodeFieldDefNames names ++ tail)
      = some (names.map (fun _ => ()), tail) := by
  induction names with
  | nil => simp [encodeFieldDefNames, parseN]
  | cons k ks ih =>
      have hdef : encodeFieldDefNames (k :: ks)
          = ulebEnc k ++ (0x03 :: encodeFieldDefNames ks) := by
        simp [encodeFieldDefNames, List.flatMap_cons, List.append_assoc]
      rw [List.length_cons, hdef]
      rw [List.append_assoc, List.cons_append]
      simp only [parseN]
      rw [parseFieldDef_append_encode k (encodeFieldDefNames ks ++ tail)]
      simp only
      rw [ih]
      rfl

theorem parseNFieldDefs_encode_len (names : List Nat) (n : Nat)
    (hn : names.length = n) (tail : List UInt8) :
    parseN parseFieldDef n (encodeFieldDefNames names ++ tail)
      = some (names.map (fun _ => ()), tail) := by
  rw [← hn]
  exact parseNFieldDefs_encode names tail

theorem parseNFieldHandles_encode (ps : List (Nat × Nat)) (tail : List UInt8) :
    parseN parseFieldHandle ps.length (encodeFieldHandlePairs ps ++ tail)
      = some (ps, tail) := by
  have hp : ∀ (a : Nat × Nat) (tail : List UInt8),
      parseFieldHandle ((ulebEnc a.1 ++ ulebEnc a.2) ++ tail) = some (a, tail) := by
    intro a tail
    cases a with
    | mk o f => exact parseFieldHandle_append_encode o f tail
  unfold encodeFieldHandlePairs
  exact parseN_encode parseFieldHandle (fun p => ulebEnc p.1 ++ ulebEnc p.2) hp ps tail

theorem parseNFieldHandles_encode_len (ps : List (Nat × Nat)) (n : Nat)
    (hn : ps.length = n) (tail : List UInt8) :
    parseN parseFieldHandle n (encodeFieldHandlePairs ps ++ tail) = some (ps, tail) := by
  rw [← hn]
  exact parseNFieldHandles_encode ps tail

theorem parseIdentifiersN_encode (ids : List (List UInt8)) (tail : List UInt8) :
    parseIdentifiersN ids.length (encodeIdentifiers ids ++ tail) = some (ids, tail) := by
  unfold parseIdentifiersN encodeIdentifiers
  exact parseN_encode parseIdentifier (fun s => ulebEnc s.length ++ s)
    parseIdentifier_append_encode ids tail

theorem length_moduleIdentifiers (m : MiniModule) :
    (moduleIdentifiers m).length = m.fieldCount + 3 := by
  unfold moduleIdentifiers
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range]
  omega

theorem parseStructDefsBody_append_encode (cnt : Nat) (tail : List UInt8) :
    parseStructDefsBody
      (payloadStructDefsCore cnt ++ tail) = some (cnt, tail) := by
  unfold payloadStructDefsCore parseStructDefsBody
  have hlen : (structFieldNames cnt).length = cnt := by simp [structFieldNames]
  simp only [List.cons_append, List.nil_append, List.append_assoc, MoveCodec.readUlebAux_zero]
  rw [parseNFieldDefs_encode_len (structFieldNames cnt) cnt hlen]

theorem parseFunctionDefsBody_append_encode (locals : Nat) (code : List MiniInstr)
    (tail : List UInt8) :
    parseFunctionDefsBody
      (payloadFunctionDefsCore locals code ++ tail) = some ((locals, code), tail) := by
  unfold payloadFunctionDefsCore parseFunctionDefsBody
  simp [List.cons_append, MoveCodec.readUlebAux_zero, parseNInstr_encode]

theorem parseSignaturesPayload_append (m : MiniModule) (tail : List UInt8) :
    parseSignaturesBody (payloadSignatures m ++ tail) =
      some ((m.paramStateRef, m.localTypes), tail) := by
  unfold payloadSignatures
  exact parseSignaturesBody_append_encode m.paramStateRef m.localTypes tail

theorem parseConstantsAux_succ_cons (m : Nat) (b : UInt8) (rest : List UInt8) :
    parseConstantsAux (m + 1) (b :: rest) =
      (match parseConstant (b :: rest) with
       | none => none
       | some (c, r) =>
           match parseConstantsAux m r with
           | none => none
           | some (cs, r') => some (c :: cs, r')) := by
  rfl

theorem parseConstantsAux_encode (cs : List (List UInt8)) :
    ∀ n, (encodeConstants cs).length ≤ n →
      parseConstantsAux n (encodeConstants cs) = some (cs, []) := by
  induction cs with
  | nil =>
      intro n _
      cases n <;> rfl
  | cons c cs ih =>
      intro n hlen
      cases n with
      | zero =>
          have hpos : 0 < (encodeConstants (c :: cs)).length := by
            simp [encodeConstants, List.flatMap_cons, encodeConstant]
          omega
      | succ m =>
          have hbound : (encodeConstants cs).length ≤ m := by
            have hsplit : (encodeConstants (c :: cs)).length
                = (encodeConstant c).length + (encodeConstants cs).length := by
              simp [encodeConstants, List.flatMap_cons, List.length_append]
            have hpos : 1 ≤ (encodeConstant c).length := by simp [encodeConstant]
            omega
          have hcons : encodeConstants (c :: cs)
              = 0x04 :: ((ulebEnc c.length ++ c) ++ encodeConstants cs) := by
            simp [encodeConstants, List.flatMap_cons, encodeConstant, List.cons_append]
          rw [hcons]
          rw [parseConstantsAux_succ_cons m 0x04 ((ulebEnc c.length ++ c) ++ encodeConstants cs)]
          rw [parseConstant_append_encode c (encodeConstants cs)]
          simp [ih m hbound]

theorem decodeConstantsPayload_encode (cs : List (List UInt8)) :
    decodeConstantsPayload (encodeConstants cs) = some cs := by
  unfold decodeConstantsPayload
  rw [parseConstantsAux_encode cs (encodeConstants cs).length (Nat.le_refl _)]

theorem decodeSignaturesPayload_payload (m : MiniModule) :
    decodeSignaturesPayload (payloadSignatures m) = some (m.paramStateRef, m.localTypes) := by
  have h := parseSignaturesPayload_append m []
  simp only [List.append_nil] at h
  unfold decodeSignaturesPayload parseExact
  rw [h]

theorem decodeIdentifiersPayload_payload (m : MiniModule) :
    decodeIdentifiersPayload (m.fieldCount + 3) (payloadIdentifiers m)
      = some (m.modName, m.fnName) := by
  have hp : parseIdentifiersN (m.fieldCount + 3) (encodeIdentifiers (moduleIdentifiers m))
      = some (moduleIdentifiers m, []) := by
    have h := parseIdentifiersN_encode (moduleIdentifiers m) []
    simp only [List.append_nil] at h
    rw [← length_moduleIdentifiers m]
    exact h
  unfold decodeIdentifiersPayload payloadIdentifiers
  rw [hp]
  simp [moduleIdentifiers]

theorem decodeAddressPayload_payload (b : ByteBlock 32) :
    decodeAddressPayload b.data = some b := by
  unfold decodeAddressPayload
  simp [b.size_eq]

theorem decodeStructDefsPayload_payload (m : MiniModule) :
    decodeStructDefsPayload (payloadStructDefs m) = some m.fieldCount := by
  have h := parseStructDefsBody_append_encode m.fieldCount []
  simp only [List.append_nil] at h
  unfold decodeStructDefsPayload parseExact payloadStructDefs
  rw [h]

theorem decodeFunctionDefsPayload_payload (m : MiniModule) :
    decodeFunctionDefsPayload (payloadFunctionDefs m) = some (m.codeLocals, m.code) := by
  have h := parseFunctionDefsBody_append_encode m.codeLocals m.code []
  simp only [List.append_nil] at h
  unfold decodeFunctionDefsPayload parseExact payloadFunctionDefs
  rw [h]

theorem decodeFieldHandlesPayload_payload (m : MiniModule) :
    decodeFieldHandlesPayload m.fieldCount (payloadFieldHandles m) = some () := by
  unfold decodeFieldHandlesPayload payloadFieldHandles
  have hlen' : ((List.range m.fieldCount).map (fun i => (0, i))).length = m.fieldCount := by
    simp
  have h := parseNFieldHandles_encode_len ((List.range m.fieldCount).map (fun i => (0, i)))
    m.fieldCount hlen' []
  simp only [List.append_nil] at h
  rw [h]

theorem decodeModuleHandlesPayload_ok : decodeModuleHandlesPayload payloadModuleHandles = some () := rfl
theorem decodeDatatypeHandlesPayload_ok :
    decodeDatatypeHandlesPayload payloadDatatypeHandles = some () := rfl
theorem decodeFunctionHandlesPayload_ok :
    decodeFunctionHandlesPayload payloadFunctionHandles = some () := rfl

/-- Decode the fixed nine-section module (empty constant pool). -/
def decodeNoConstants
    (pModule pDatatype pFunction pSignatures pIdentifiers pAddress
      pStructs pFunctions pFields : List UInt8) : Option MiniModule := do
  let _ ← decodeModuleHandlesPayload pModule
  let _ ← decodeDatatypeHandlesPayload pDatatype
  let _ ← decodeFunctionHandlesPayload pFunction
  let (paramStateRef, localTypes) ← decodeSignaturesPayload pSignatures
  let fieldCount ← decodeStructDefsPayload pStructs
  let (modName, fnName) ← decodeIdentifiersPayload (fieldCount + 3) pIdentifiers
  let address ← decodeAddressPayload pAddress
  let (codeLocals, code) ← decodeFunctionDefsPayload pFunctions
  let _ ← decodeFieldHandlesPayload fieldCount pFields
  pure ⟨modName, fnName, fieldCount, paramStateRef, localTypes, codeLocals, code, [], address⟩

/-- Decode the ten-section module (non-empty constant pool). -/
def decodeWithConstants
    (pModule pDatatype pFunction pSignatures pIdentifiers pAddress pConstants
      pStructs pFunctions pFields : List UInt8) : Option MiniModule := do
  let _ ← decodeModuleHandlesPayload pModule
  let _ ← decodeDatatypeHandlesPayload pDatatype
  let _ ← decodeFunctionHandlesPayload pFunction
  let (paramStateRef, localTypes) ← decodeSignaturesPayload pSignatures
  let fieldCount ← decodeStructDefsPayload pStructs
  let (modName, fnName) ← decodeIdentifiersPayload (fieldCount + 3) pIdentifiers
  let address ← decodeAddressPayload pAddress
  let constants ← decodeConstantsPayload pConstants
  let (codeLocals, code) ← decodeFunctionDefsPayload pFunctions
  let _ ← decodeFieldHandlesPayload fieldCount pFields
  pure ⟨modName, fnName, fieldCount, paramStateRef, localTypes, codeLocals, code, constants,
    address⟩

def decodeSectionList (entries : List SectionEntry) (payloads : List (List UInt8)) :
    Option MiniModule :=
  match entries, payloads with
  | [⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩, ⟨5, _⟩, ⟨7, _⟩, ⟨8, _⟩, ⟨10, _⟩, ⟨12, _⟩, ⟨13, _⟩],
    [p1, p2, p3, p5, p7, p8, p10, p12, p13] =>
      decodeNoConstants p1 p2 p3 p5 p7 p8 p10 p12 p13
  | [⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩, ⟨5, _⟩, ⟨7, _⟩, ⟨8, _⟩, ⟨6, _⟩, ⟨10, _⟩, ⟨12, _⟩, ⟨13, _⟩],
    [p1, p2, p3, p5, p7, p8, p6, p10, p12, p13] =>
      decodeWithConstants p1 p2 p3 p5 p7 p8 p6 p10 p12 p13
  | _, _ => none

def parseContainerBody (bs : List UInt8) : Option MiniModule :=
  match readUlebAux 0 0 bs with
  | none => none
  | some (count, rest) =>
      match parseTableEntries count rest with
      | none => none
      | some (entries, r1) =>
          match splitSections (entries.map (fun e => e.size)) r1 with
          | none => none
          | some (payloads, r2) =>
              match parseSelfIdx r2 with
              | none => none
              | some () => decodeSectionList entries payloads

def deserializeContainer (bs : List UInt8) : Option MiniModule :=
  match bs with
  | 0xA1 :: 0x1C :: 0xEB :: 0x0B :: 0x07 :: 0x00 :: 0x00 :: 0x05 :: rest =>
      parseContainerBody rest
  | _ => none

/-! ## Proofs of the container roundtrip -/

theorem parseSectionEntry_append_encode (kind off size : Nat) (hk : kind < 256)
    (tail : List UInt8) :
    parseSectionEntry (encodeSectionEntry kind off size ++ tail) =
      some (⟨kind, size⟩, tail) := by
  have hk' : kind.toUInt8.toNat = kind := MoveCodec.toUInt8_toNat_of_lt hk
  have h1 : readUlebAux 0 0 (ulebEnc off ++ (ulebEnc size ++ tail))
      = some (off, ulebEnc size ++ tail) := by rw [MoveCodec.readUlebAux_zero]
  have h2 : readUlebAux 0 0 (ulebEnc size ++ tail) = some (size, tail) := by
    rw [MoveCodec.readUlebAux_zero]
  simp only [encodeSectionEntry, parseSectionEntry, List.cons_append, List.append_assoc,
    h1, h2, hk']

def entriesOfPayloads (payloads : List (Nat × List UInt8)) : List SectionEntry :=
  payloads.map (fun e => ⟨e.1, e.2.length⟩)

theorem parseTableEntries_encodeHeader : ∀ (payloads : List (Nat × List UInt8)) (off : Nat)
    (tail : List UInt8), (∀ e ∈ payloads, e.1 < 256) →
    parseN parseSectionEntry payloads.length (encodeHeaderEntriesAux off payloads ++ tail)
      = some (entriesOfPayloads payloads, tail) := by
  intro payloads
  induction payloads with
  | nil =>
      intro off tail _
      simp [encodeHeaderEntriesAux, parseN, entriesOfPayloads]
  | cons e rest ih =>
      intro off tail hk
      rcases e with ⟨k, p⟩
      have hk0 : k < 256 := hk (k, p) (by simp)
      have hrest : ∀ e' ∈ rest, e'.1 < 256 := by
        intro e' he'
        exact hk e' (by simp [he'])
      simp only [encodeHeaderEntriesAux, List.length_cons, parseN, entriesOfPayloads,
        List.map_cons]
      rw [List.append_assoc]
      rw [parseSectionEntry_append_encode k off p.length hk0
        (encodeHeaderEntriesAux (off + p.length) rest ++ tail)]
      simp only
      rw [ih (off + p.length) tail hrest]
      rfl

theorem modulePayloads_all_kinds (m : MiniModule) :
    (modulePayloads m).all (fun e => decide (e.1 < 256)) = true := by
  cases hc : m.constants <;> rw [modulePayloads, hc] <;> rfl

theorem modulePayloads_kinds_lt (m : MiniModule) :
    ∀ e ∈ modulePayloads m, e.1 < 256 := by
  intro e he
  exact of_decide_eq_true ((List.all_eq_true.mp (modulePayloads_all_kinds m)) e he)

theorem splitSections_encodePayloads : ∀ (payloads : List (Nat × List UInt8))
    (tail : List UInt8),
    splitSections (payloads.map (fun e => e.2.length))
      (payloads.flatMap (fun e => e.2) ++ tail)
      = some (payloads.map (fun e => e.2), tail) := by
  intro payloads
  induction payloads with
  | nil =>
      intro tail
      simp [splitSections]
  | cons e rest ih =>
      rcases e with ⟨k, p⟩
      intro tail
      simp only [List.map_cons, List.flatMap_cons]
      rw [List.append_assoc]
      unfold splitSections
      rw [parseBytesN_append (n := p.length) (xs := p) rfl]
      simp only
      rw [ih tail]

theorem decodeNoConstants_payloads (m : MiniModule) (hc : m.constants = []) :
    decodeNoConstants payloadModuleHandles payloadDatatypeHandles payloadFunctionHandles
      (payloadSignatures m) (payloadIdentifiers m) (payloadAddress m)
      (payloadStructDefs m) (payloadFunctionDefs m) (payloadFieldHandles m) = some m := by
  unfold decodeNoConstants
  simp [decodeModuleHandlesPayload_ok, decodeDatatypeHandlesPayload_ok,
    decodeFunctionHandlesPayload_ok, decodeSignaturesPayload_payload,
    decodeStructDefsPayload_payload, decodeIdentifiersPayload_payload,
    payloadAddress, decodeAddressPayload_payload, decodeFunctionDefsPayload_payload,
    decodeFieldHandlesPayload_payload]
  rw [← hc]

theorem decodeWithConstants_payloads (m : MiniModule) :
    decodeWithConstants payloadModuleHandles payloadDatatypeHandles payloadFunctionHandles
      (payloadSignatures m) (payloadIdentifiers m) (payloadAddress m)
      (payloadConstantPool m) (payloadStructDefs m) (payloadFunctionDefs m)
      (payloadFieldHandles m) = some m := by
  unfold decodeWithConstants
  simp [decodeModuleHandlesPayload_ok, decodeDatatypeHandlesPayload_ok,
    decodeFunctionHandlesPayload_ok, decodeSignaturesPayload_payload,
    decodeStructDefsPayload_payload, decodeIdentifiersPayload_payload,
    payloadAddress, decodeAddressPayload_payload, decodeFunctionDefsPayload_payload,
    decodeFieldHandlesPayload_payload, payloadConstantPool, decodeConstantsPayload_encode]

theorem decodeSectionList_payloads (m : MiniModule) :
    decodeSectionList (entriesOfPayloads (modulePayloads m))
      ((modulePayloads m).map (fun e => e.2)) = some m := by
  cases hc : m.constants with
  | nil =>
      have hnc := decodeNoConstants_payloads m hc
      have hp : modulePayloads m =
          [(1, payloadModuleHandles), (2, payloadDatatypeHandles),
           (3, payloadFunctionHandles), (5, payloadSignatures m),
           (7, payloadIdentifiers m), (8, payloadAddress m),
           (10, payloadStructDefs m), (12, payloadFunctionDefs m),
           (13, payloadFieldHandles m)] := by
        simp [modulePayloads, hc]
      rw [hp]
      simp only [entriesOfPayloads, List.map_cons, List.map_nil]
      unfold decodeSectionList
      exact hnc
  | cons c cs =>
      have hwc := decodeWithConstants_payloads m
      have hp : modulePayloads m =
          [(1, payloadModuleHandles), (2, payloadDatatypeHandles),
           (3, payloadFunctionHandles), (5, payloadSignatures m),
           (7, payloadIdentifiers m), (8, payloadAddress m),
           (6, payloadConstantPool m), (10, payloadStructDefs m),
           (12, payloadFunctionDefs m), (13, payloadFieldHandles m)] := by
        simp [modulePayloads, hc]
      rw [hp]
      simp only [entriesOfPayloads, List.map_cons, List.map_nil]
      unfold decodeSectionList
      exact hwc

theorem parseContainerBody_serialized (m : MiniModule) :
    parseContainerBody
      (ulebEnc (modulePayloads m).length ++
        (encodeHeaderEntriesAux 0 (modulePayloads m) ++
          ((modulePayloads m).flatMap (fun e => e.2) ++ [0x00]))) = some m := by
  unfold parseContainerBody
  rw [MoveCodec.readUlebAux_zero]
  simp only
  unfold parseTableEntries
  rw [parseTableEntries_encodeHeader (modulePayloads m) 0
    ((modulePayloads m).flatMap (fun e => e.2) ++ [0x00]) (modulePayloads_kinds_lt m)]
  simp only
  have hsizes : (entriesOfPayloads (modulePayloads m)).map (fun e => e.size)
      = (modulePayloads m).map (fun e => e.2.length) := by
    simp [entriesOfPayloads]
  rw [hsizes]
  rw [splitSections_encodePayloads (modulePayloads m) [0x00]]
  simp only
  rw [parseSelfIdx_zero]
  simp only
  exact decodeSectionList_payloads m

theorem deserializeContainer_serializeContainer (m : MiniModule) :
    deserializeContainer (serializeContainer m) = some m := by
  unfold deserializeContainer serializeContainer
  simp only [magicBytes, versionBytes, List.cons_append, List.nil_append]
  simpa only [List.append_assoc] using parseContainerBody_serialized m

/-! ## Concrete compatibility checks against `Spec.MoveEmit` -/

theorem leBytes_length (n k : Nat) : (MoveCodec.leBytes n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [MoveCodec.leBytes, ih]

def zeroAddress32 : ByteBlock 32 :=
  ⟨List.replicate 32 0, by simp⟩

def block8OfNat (n : Nat) : ByteBlock 8 :=
  ⟨MoveCodec.leBytes n 8, leBytes_length n 8⟩

def blockOfList? (n : Nat) (bs : List UInt8) : Option (ByteBlock n) :=
  if h : bs.length = n then some ⟨bs, h⟩ else none

/-- Extract the `MiniModule` semantic view of a `Move.Format.CompiledModule` produced by
`Spec.MoveEmit.emitModule` (canonical single-function/single-struct shape). -/
def miniInstrOfBytecode? (cm : CompiledModule) (b : Bytecode) : Option MiniInstr :=
  if b.op == Opcode.pop then some .pop
  else if b.op == Opcode.ret then some .ret
  else if b.op == Opcode.brTrue then some (.brTrue b.idx)
  else if b.op == Opcode.brFalse then some (.brFalse b.idx)
  else if b.op == Opcode.branch then some (.branch b.idx)
  else if b.op == Opcode.ldU64 then some (.ldU64 (block8OfNat b.imm.toNat))
  else if b.op == Opcode.ldConst then some (.ldConst b.idx)
  else if b.op == Opcode.ldTrue then some .ldTrue
  else if b.op == Opcode.ldFalse then some .ldFalse
  else if b.op == Opcode.copyLoc then some (.copyLoc b.idx)
  else if b.op == Opcode.moveLoc then some (.moveLoc b.idx)
  else if b.op == Opcode.stLoc then some (.stLoc b.idx)
  else if b.op == Opcode.mutBorrowLoc then some (.mutBorrowLoc b.idx)
  else if b.op == Opcode.immBorrowLoc then some (.immBorrowLoc b.idx)
  else if b.op == Opcode.mutBorrowField then some (.mutBorrowField b.idx)
  else if b.op == Opcode.immBorrowField then some (.immBorrowField b.idx)
  else if b.op == Opcode.readRef then some .readRef
  else if b.op == Opcode.writeRef then some .writeRef
  else if b.op == Opcode.add then some .add
  else if b.op == Opcode.sub then some .sub
  else if b.op == Opcode.mul then some .mul
  else if b.op == Opcode.div then some .div
  else if b.op == Opcode.not then some .not
  else if b.op == Opcode.eq then some .eq
  else if b.op == Opcode.lt then some .lt
  else if b.op == Opcode.gt then some .gt
  else if b.op == Opcode.le then some .le
  else if b.op == Opcode.ge then some .ge
  else if b.op == Opcode.abort then some .abort
  else if b.op == Opcode.freezeRef then some .freezeRef
  else if b.op == Opcode.castU64 then some .castU64
  else if b.op == Opcode.castU128 then some .castU128
  else if b.op == Opcode.ldU128 then do
    let w ← cm.wide[b.imm.toNat]?
    let blk ← blockOfList? 16 (w.toList.take 16)
    some (.ldU128 blk)
  else none

def paramStateRefOf (cm : CompiledModule) : Bool :=
  match cm.signatures.toList with
  | p :: _ =>
      match p.toList with
      | tok :: _ =>
          match tok.toList with
          | t :: _ => t.tag == TokenTag.mutableReference
          | [] => false
      | [] => false
  | [] => false

def localTypesOf (cm : CompiledModule) : Nat :=
  match cm.signatures.toList with
  | _ :: _ :: l :: _ => l.size
  | _ => 0

def miniOfCompiled? (cm : CompiledModule) : Option MiniModule := do
  let ids := cm.identifiers.toList
  let modName ← match ids with
    | a :: _ => some a.toList
    | [] => none
  let fnName ← match ids with
    | _ :: b :: _ => some b.toList
    | _ => none
  let sd ← cm.structDefs.toList.head?
  let fd ← cm.functionDefs.toList.head?
  let cu ← fd.code
  let addrArr ← cm.addressIdentifiers.toList.head?
  let address ← blockOfList? 32 addrArr.toList
  let code ← cu.code.toList.mapM (miniInstrOfBytecode? cm)
  pure
    { modName := modName
      fnName := fnName
      fieldCount := sd.fields.size
      paramStateRef := paramStateRefOf cm
      localTypes := localTypesOf cm
      codeLocals := cu.locals
      code := code
      constants := cm.constantPool.toList.map (fun c => c.data.toList)
      address := address }

/-- The `MiniModule` corresponding to `addProgram`'s emitted module. -/
def addMiniModule : MiniModule :=
  { modName := "emitted".toUTF8.toList
    fnName := "main".toUTF8.toList
    fieldCount := 1
    paramStateRef := true
    localTypes := 0
    codeLocals := 2
    code := [.copyLoc 0, .immBorrowField 0, .readRef, .moveLoc 1, .add,
      .moveLoc 0, .mutBorrowField 0, .writeRef, .ret]
    constants := []
    address := zeroAddress32 }

/-- A module exercising `ldU64`, the constant pool, `ldU128` and `abort`. -/
def constantsExample : List Ins :=
  [.ldU64 7, .ldConst128 (U128.ofNat 5), .ldU128 (U128.ofNat 9), .abort 3, .ret]

/-- Check one program: `emitBytes` equals `serializeContainer` of the extracted module, the emitted
bytes decode with both our container decoder and `Spec.decodeBytes`/`moveEmitResolveProgram`, and
the decoded `MiniModule` matches. Returns the emitted byte length. -/
def checkProgram (prog : List Ins) : Except String Nat := do
  let bytes ← emitBytes prog
  let cm ← emitModule prog
  let some mini := miniOfCompiled? cm
    | throw "miniOfCompiled? rejected the emitted module"
  let encoded := serializeContainer mini
  if bytes.toList != encoded then
    throw s!"container bytes differ: emitBytes {bytes.toList.length} vs serializeContainer {encoded.length}"
  let some decoded := deserializeContainer bytes.toList
    | throw "deserializeContainer rejected emitted bytes"
  if decoded != mini then throw "deserializeContainer decoded a different MiniModule"
  let some decodedEncoded := deserializeContainer encoded
    | throw "deserializeContainer rejected serializeContainer bytes"
  if decodedEncoded != mini then throw "container roundtrip mismatch on emitted module"
  let cm2 ← decodeBytes bytes
  let prog2 ← moveEmitResolveProgram cm2 "main"
  if prog2 != prog then throw s!"body mismatch: decoded {repr prog2} expected {repr prog}"
  pure bytes.toList.length

/-- Executable self-test over the emitter's programs plus the branch/local/abort and constant
examples. -/
def containerSelfTest : Except String (List (String × Nat)) := do
  let programs : List (String × List Ins) :=
    [("addProgram", addProgram), ("subProgram", subProgram),
     ("guardProgram", guardProgram), ("notionalProgram", notionalProgram),
     ("fundingDeltaProgram", fundingDeltaProgram),
     ("constantsExample", constantsExample)]
  let mut out : List (String × Nat) := []
  for (name, prog) in programs do
    let n ← checkProgram prog
    out := out ++ [(name, n)]
  pure out

#eval show IO Unit from do
  match containerSelfTest with
  | .ok results =>
      for (name, n) in results do
        IO.println s!"MoveContainer {name}: OK, {n} bytes, byte-equal to Move.Format.serialize; decoded body matches"
  | .error e => IO.println s!"MoveContainer self-test FAILED: {e}"

#print axioms deserializeContainer_serializeContainer

end MoveContainer
end Spec
