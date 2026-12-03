import Basalt.CodecWitnesses
import Basalt.CodecDecode
import Basalt.CodecWrites
import Basalt.Helpers

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt

/-- The little-endian word used by Rust `encode` is read back by `decode`.
Account selection is external. -/
private theorem word_readback (v : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes v) = v := by
  have bytes : (core.num.U64.to_le_bytes v).val.map U8.bv = v.bv.toLEBytes := by
    have le := core.num.U64.to_le_bytes.step_spec v
    simp only [lift, spec_ok] at le
    rw [le, List.map_map]
    simp
  have value := core.num.U64.from_le_bytes.step_spec (core.num.U64.to_le_bytes v)
  simp only [lift, spec_ok] at value
  have bits := congrArg BitVec.toNat value
  simp only [BitVec.toNat_cast] at bits
  rw [bytes, BitVec.fromLEBytes_toLEBytes (by decide : 64 % 8 = 0)] at bits
  exact UScalar.eq_imp _ _ bits

/-- Byte fields that Rust `decode` reads after `encode`. A base slice has no plan fields. -/
private structure WrittenFields (s out : List U8) (v : Vault) : Prop where
  length : out.length = s.length
  magic : out.take 8 = s.take 8
  domain : out.extract 8 40 = s.extract 8 40
  key : out.extract 40 72 = s.extract 40 72
  bump : out[80]? = s[80]?
  nonce : out.extract 72 80 = (core.num.U64.to_le_bytes v.nonce).val
  plan : v.extended = true → out.extract 81 113 = v.head.val ∧
    out.extract 113 121 = (core.num.U64.to_le_bytes v.expiry).val

/-- Rust `encode` supplies all bytes needed for a later `decode` on a matching allocation.
Magic validity is checked by the reader. -/
private theorem encoded_fields (s : Slice U8) (v : Vault)
    (size : s.length = if v.extended then 121 else 81) :
    ∃ out, encode s v = ok (true, out) ∧ WrittenFields s.val out.val v := by
  cases flag : v.extended with
  | false =>
    have len : s.val.length = 81 := by simpa [flag, Slice.length] using size
    obtain ⟨⟨b, out⟩, enc, rfl, bytes⟩ := returns_of_spec (encode_base_spec s v len flag)
    refine ⟨out, enc, ?_⟩
    rw [bytes]
    constructor <;> simp [flag, List.setSlice!, len, List.take_append, List.drop_append,
      List.take_take, List.drop_take, List.drop_drop,
      List.take_of_length_le]
  | true =>
    have len : s.val.length = 121 := by simpa [flag, Slice.length] using size
    obtain ⟨⟨b, out⟩, enc, rfl, bytes⟩ := returns_of_spec (encode_plan_spec s v len flag)
    refine ⟨out, enc, ?_⟩
    rw [bytes]
    constructor <;> simp [flag, List.setSlice!, len, List.take_append, List.drop_append,
      List.take_take, List.drop_take, List.drop_drop,
      List.take_of_length_le]

/-- Rust `decode` reconstructs a word from exactly the eight bytes emitted by `encode`.
The storage account is supplied by the caller. -/
private theorem decoded_word {b : Array U8 8#usize} {v : U64}
    (bytes : b.val = (core.num.U64.to_le_bytes v).val) : core.num.U64.from_le_bytes b = v := by
  rw [Std.Array.ext _ _ bytes, word_readback]

/-- Rust `decode` after `encode` preserves the old domain, key and bump, reads the new
nonce, and reads the plan when allocated. The caller supplies valid initial bytes and
matching storage. Base storage always reads back zero head and expiry. -/
theorem vault_roundtrip (s : Slice U8) (v : Vault) (before : Record)
    (readBefore : decode s = ok (some before))
    (size : s.length = if v.extended then 121 else 81) :
    ∃ bytes, encode s v = ok (true, bytes) ∧
      decode bytes = ok (some { before with
        nonce := v.nonce
        extended := v.extended
        head := if v.extended then v.head else Array.repeat 32#usize 0#u8
        expiry := if v.extended then v.expiry else 0#u64 }) := by
  obtain ⟨bytes, enc, fields⟩ := encoded_fields s v size
  have old := decode_spec s
  rw [readBefore] at old
  simp only [spec_ok] at old
  have lengthEq : bytes.length = s.length := fields.length
  obtain ⟨fresh, read⟩ := (decode_accepts_iff bytes).mpr
    ⟨lengthEq.symm ▸ old.1, fields.magic.trans old.2.1⟩
  have new := decode_spec bytes
  rw [read] at new
  simp only [spec_ok] at new
  obtain ⟨domain, key, ⟨b, hb, nonce⟩, bump, ext, plan⟩ := new.2.2
  obtain ⟨oldDomain, oldKey, _, oldBump, _, _⟩ := old.2.2
  have hd := Std.Array.ext _ _ (domain.trans (fields.domain.trans oldDomain.symm))
  have hk := Std.Array.ext _ _ (key.trans (fields.key.trans oldKey.symm))
  have hbump := Option.some.inj (bump.symm.trans (fields.bump.trans oldBump))
  have hn := nonce.trans (decoded_word (hb.trans fields.nonce))
  have he : fresh.extended = v.extended := by
    rw [ext, lengthEq, size]
    cases v.extended <;> decide
  have plans : fresh.head = (if v.extended then v.head else Array.repeat 32#usize 0#u8) ∧
      fresh.expiry = (if v.extended then v.expiry else 0#u64) := by
    cases flag : v.extended with
    | false =>
      simpa [lengthEq, size, flag] using plan
    | true =>
      simp only [lengthEq, size, flag, ite_true] at plan
      obtain ⟨head, word, hw, expiry⟩ := plan
      exact ⟨Std.Array.ext _ _ (head.trans (fields.plan flag).1),
        expiry.trans (decoded_word (hw.trans (fields.plan flag).2))⟩
  refine ⟨bytes, enc, ?_⟩
  rw [read]
  congr 2
  cases fresh
  simp only [Record.mk.injEq]
  exact ⟨hd, hk, hn, hbump, he, plans⟩

/-- Rust `encode`/`decode` read back all written fields on matching, valid storage
when a base vault carries its invariant. Lamports are held by the runtime. -/
theorem vault_roundtrip_written (s : Slice U8) (v : Vault) (before : Record)
    (readBefore : decode s = ok (some before))
    (size : s.length = if v.extended then 121 else 81)
    (base : v.extended = false → v.head = Array.repeat 32#usize 0#u8 ∧ v.expiry = 0#u64) :
    ∃ bytes, encode s v = ok (true, bytes) ∧
      decode bytes = ok (some { before with
        nonce := v.nonce
        extended := v.extended
        head := v.head
        expiry := v.expiry }) := by
  obtain ⟨bytes, enc, read⟩ := vault_roundtrip s v before readBefore size
  refine ⟨bytes, enc, ?_⟩
  cases h : v.extended
  · simpa [h, (base h).1, (base h).2] using read
  · simpa [h] using read

/-- A 121-byte record for Rust `encode` and `decode`, with distinct domain/key bytes
and a nonzero bump. Account address derivation is external. -/
private def roundtripBytes : Slice U8 := Slice.from
  (MAGIC.val ++ List.replicate 32 11#u8 ++ List.replicate 32 22#u8 ++
    List.replicate 8 0#u8 ++ [254#u8] ++ List.replicate 40 0#u8) (by scalar_tac)

/-- Rust `encode` and `decode` round-trip a multi-byte nonce, active head and expiry
while retaining distinct identity fields. Lamports are absent from this format. -/
theorem vault_roundtrip_witness :
    let v : Vault := ⟨0#u64, 258#u64, true, Array.repeat 32#usize 3#u8, 513#u64⟩
    ∃ before out, decode roundtripBytes = ok (some before) ∧
      before.domain.val = List.replicate 32 11#u8 ∧
      before.key.val = List.replicate 32 22#u8 ∧ before.bump = 254#u8 ∧
      encode roundtripBytes v = ok (true, out) ∧
      decode out = ok (some { before with
        nonce := v.nonce
        extended := true
        head := v.head
        expiry := v.expiry }) := by
  intro v
  have length : roundtripBytes.length = 121 := by simp [roundtripBytes, Slice.length]
  have magic : roundtripBytes.val.take 8 = MAGIC.val := by simp [roundtripBytes]
  obtain ⟨before, read⟩ := (decode_accepts_iff roundtripBytes).mpr ⟨Or.inr length, magic⟩
  have h := decode_spec roundtripBytes
  rw [read] at h
  simp only [spec_ok] at h
  obtain ⟨d, k, _, b, _, _⟩ := h.2.2
  obtain ⟨out, enc, dec⟩ := vault_roundtrip_written roundtripBytes v before read length
    (by intro impossible; contradiction)
  refine ⟨before, out, read, ?_, ?_, ?_, enc, dec⟩
  · simpa [roundtripBytes, List.drop_append, List.take_append] using d
  · simpa [roundtripBytes, List.drop_append, List.take_append] using k
  · simpa [roundtripBytes, List.getElem?_append] using b.symm

/-- A concrete Rust `decode` call rejects a full signature buffer before interpreting
any bytes as a vault. Ownership and buffer derivation are shell checks. -/
theorem signature_buffer_witness :
    decode (Slice.from (List.replicate 7856 0#u8) (by scalar_tac)) = ok none := by
  apply decode_signature_exclusion
  simp only [Slice.length, Slice.from_val, List.length_replicate]

end Basalt
