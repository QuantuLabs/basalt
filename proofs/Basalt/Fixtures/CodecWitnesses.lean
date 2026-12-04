/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.CodecRoundTrip

/-! # Vault codec admission examples

Exercises wrong magic, short allocations, noncanonical base state and valid base and extended
layouts with explicit byte slices. Includes written-field roundtrip and receipt-length exclusion
examples.
-/

open Aeneas Aeneas.Std Result WP basalt_core
namespace Basalt
/-- An 81-byte zero header is a concrete invalid-magic Rust `decode` input. -/
def badMagic : Slice U8 := Slice.from (List.replicate 81 0#u8) (by scalar_tac)
/-- Decoding rejects the correctly sized fixture record with invalid magic. -/
theorem bad_magic_witness : basalt_core.decode badMagic = ok none := by
  have bad : badMagic.val.take 8 ≠ basalt_core.MAGIC.val := by
    intro eq
    have first := congrArg List.head? eq
    norm_num [badMagic, basalt_core.MAGIC] at first
  obtain ⟨result, eq⟩ := decode_total badMagic
  cases result with
  | none => exact eq
  | some r =>
    have h := (decode_accepts_iff badMagic).mp ⟨r, eq⟩
    exact False.elim (bad h.2)
/-- Concrete noncanonical base state: plan fields are deliberately nonzero. -/
def noncanonicalBase : basalt_core.Vault :=
  { lamports := 0#u64, nonce := 7#u64, extended := false,
    head := Array.repeat 32#usize 1#u8, expiry := 9#u64 }
/-- Encoding the fixture's noncanonical base vault succeeds on its invalid-magic record. -/
theorem bad_magic_encode_witness :
    ∃ out, basalt_core.encode badMagic noncanonicalBase = ok (true, out) := by
  have h := encode_base_spec badMagic noncanonicalBase (by rfl) (by rfl)
  cases he : basalt_core.encode badMagic noncanonicalBase <;> simp_all
  exact ⟨_, Prod.ext h.1 rfl⟩
/-- Rust `decode` cannot return the nonzero plan fields supplied to a base encode. The fixture
covers the supplied bytes only. -/
theorem noncanonical_base_not_roundtrip (state : Slice U8) (r : basalt_core.Record)
    (size : state.length = 81) (accepted : basalt_core.decode state = ok (some r)) :
    r.expiry ≠ noncanonicalBase.expiry := by
  have h := decode_base_plan_zero state r size accepted
  simp [h.2.2, noncanonicalBase]
/-- A concrete valid base record for Rust `decode` acceptance. -/
def validBase : Slice U8 := Slice.from
  (basalt_core.MAGIC.val ++ List.replicate 73 0#u8) (by scalar_tac)
/-- The fixture's valid base record decodes successfully. -/
theorem valid_base_witness : ∃ r, basalt_core.decode validBase = ok (some r) := by
  apply (decode_accepts_iff validBase).mpr
  norm_num [validBase, Slice.length, basalt_core.MAGIC]
/-- Encoding the noncanonical base fixture into its invalid-magic record still leaves bytes that
decoding rejects. -/
theorem bad_magic_not_repaired (out : Slice U8)
    (encoded : basalt_core.encode badMagic noncanonicalBase = ok (true, out)) :
    basalt_core.decode out = ok none := by
  have magic := encode_base_magic badMagic out noncanonicalBase (by rfl) (by rfl) encoded
  obtain ⟨result, eq⟩ := decode_total out
  cases result with
  | none => exact eq
  | some r =>
    have h := (decode_accepts_iff out).mp ⟨r, eq⟩
    rw [magic] at h
    have first := congrArg List.head? h.2
    norm_num [badMagic, basalt_core.MAGIC] at first
/-- A concrete valid extended record for Rust `decode` acceptance. -/
def validPlan : Slice U8 := Slice.from
  (basalt_core.MAGIC.val ++ List.replicate 113 0#u8) (by scalar_tac)
/-- The fixture's valid extended record decodes successfully. -/
theorem valid_plan_witness : ∃ r, basalt_core.decode validPlan = ok (some r) := by
  apply (decode_accepts_iff validPlan).mpr
  norm_num [validPlan, Slice.length, basalt_core.MAGIC]
/-- Encoding and decoding the valid base fixture succeeds but reads zero head and expiry, with the
expiry differing from the noncanonical input vault's expiry. -/
theorem valid_noncanonical_base_witness : ∃ out r,
    basalt_core.encode validBase noncanonicalBase = ok (true, out) ∧
    basalt_core.decode out = ok (some r) ∧
    r.head = Array.repeat 32#usize 0#u8 ∧ r.expiry = 0#u64 ∧
    r.expiry ≠ noncanonicalBase.expiry := by
  have h := encode_base_spec validBase noncanonicalBase
    (by norm_num [validBase, Slice.length, basalt_core.MAGIC]) (by rfl)
  obtain ⟨result, eq⟩ := encode_total validBase noncanonicalBase
  rw [eq] at h
  simp only [WP.spec_ok] at h
  have length : result.2.length = 81 := by
    simp [Slice.length, h.2, validBase, basalt_core.MAGIC]
  have magic := encode_base_magic validBase result.2 noncanonicalBase
    (by norm_num [validBase, Slice.length, basalt_core.MAGIC]) (by rfl)
    (by rw [eq]; exact congrArg ok (Prod.ext h.1 rfl))
  obtain ⟨r, decoded⟩ := (decode_accepts_iff result.2).mpr
    ⟨Or.inl length, by rw [magic]; norm_num [validBase, basalt_core.MAGIC]⟩
  have zero := decode_base_plan_zero result.2 r length decoded
  exact ⟨result.2, r, by rw [eq]; exact congrArg ok (Prod.ext h.1 rfl),
    decoded, zero.2.1, zero.2.2, by simp [zero.2.2, noncanonicalBase]⟩
/-- A concrete short base slice is neither accepted nor partially written. -/
def shortBase : Slice U8 := Slice.from (List.replicate 80 0#u8) (by scalar_tac)
/-- Encoding the noncanonical base fixture into the undersized slice refuses and returns that slice
unchanged. -/
theorem short_base_encode_witness :
    basalt_core.encode shortBase noncanonicalBase = ok (false, shortBase) := by
  apply (encode_refused_iff shortBase noncanonicalBase).mpr
  norm_num [shortBase, noncanonicalBase, Slice.length]
/-- Decoding rejects the undersized base fixture slice. -/
theorem short_base_decode_witness : basalt_core.decode shortBase = ok none := by
  apply decode_wrong_length <;>
    norm_num [shortBase, Slice.len, Slice.length, basalt_core.VAULT_LEN,
      basalt_core.PLAN_VAULT_LEN, UScalar.eq_equiv]
/-- A 121-byte record for Rust `encode` and `decode`, with distinct domain/key bytes
and a nonzero bump. Account address derivation is external. -/
private def roundtripBytes : Slice U8 := Slice.from
  (MAGIC.val ++ List.replicate 32 11#u8 ++ List.replicate 32 22#u8 ++
    List.replicate 8 0#u8 ++ [254#u8] ++ List.replicate 40 0#u8) (by scalar_tac)

/-- The extended round-trip fixture writes nonce 258, a repeated-three head, and expiry 513 while
preserving its repeated-eleven domain, repeated-twenty-two key, and bump 254. -/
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

/-- Vault decoding rejects the fixture consisting of 93 zero bytes. -/
theorem receipt_length_witness :
    decode (Slice.from (List.replicate 93 0#u8) (by scalar_tac)) = ok none := by
  apply decode_receipt_exclusion
  simp only [Slice.length, Slice.from_val, List.length_replicate]

end Basalt
