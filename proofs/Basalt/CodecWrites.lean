/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Codec

/-! # Vault encoder writes

Specifies base and extended vault writes, identifies preserved identity and magic bytes, and
characterizes refused encodings and their unchanged data.
-/

open Aeneas Aeneas.Std Result
namespace Basalt
/-- Encoding a base vault into 81-byte storage succeeds and replaces only the eight nonce bytes
starting at offset 72 with little-endian bytes. -/
theorem encode_base_spec (state : Slice U8) (vault : basalt_core.Vault)
    (size : state.length = 81) (base : vault.extended = false) :
    basalt_core.encode state vault ⦃ r => r.1 = true ∧
      r.2.val = state.val.setSlice! 72 (core.num.U64.to_le_bytes vault.nonce).val ⦄ := by
  unfold basalt_core.encode
  simp only [base, basalt_core.PLAN_VAULT_LEN, basalt_core.VAULT_LEN]
  have len : Slice.len state = 81#usize := by
    simp_all [Slice.len, Slice.length, UScalar.eq_equiv]
  simp only [len]
  norm_num
  repeat' step
  simp_all [core.num.U64.to_le_bytes, Array.from_val, Array.to_slice]
/-- Encoding an extended vault into 121-byte storage succeeds and writes the little-endian nonce at
offset 72, head at 81, and little-endian expiry at 113. -/
theorem encode_plan_spec (state : Slice U8) (vault : basalt_core.Vault)
    (size : state.length = 121) (plan : vault.extended = true) :
    basalt_core.encode state vault ⦃ r => r.1 = true ∧
      r.2.val = ((state.val.setSlice! 72 (core.num.U64.to_le_bytes vault.nonce).val).setSlice! 81 vault.head.val).setSlice! 113
        (core.num.U64.to_le_bytes vault.expiry).val ⦄ := by
  unfold basalt_core.encode
  simp only [plan, basalt_core.PLAN_VAULT_LEN, basalt_core.VAULT_LEN]
  have len : Slice.len state = 121#usize := by
    simp_all [Slice.len, Slice.length, UScalar.eq_equiv]
  simp only [len]
  norm_num
  repeat' step
  simp_all [core.num.U64.to_le_bytes, Array.from_val, Array.to_slice]
/-- A refused encoding returns the input slice unchanged. -/
theorem encode_false_no_write (state out : Slice U8) (vault : basalt_core.Vault)
    (refused : basalt_core.encode state vault = ok (false, out)) : out = state := by
  by_cases plan : Slice.len state = basalt_core.PLAN_VAULT_LEN
  · by_cases ext : vault.extended = true
    · have h := encode_plan_spec state vault (by
        have hv := congrArg UScalar.val plan
        simpa [Slice.len, Slice.length, basalt_core.PLAN_VAULT_LEN] using hv) ext
      rw [refused] at h
      simp at h
    · have h := encode_mismatch state vault (by simp_all)
      simp_all
  · by_cases ext : vault.extended = false
    · by_cases base : Slice.len state = basalt_core.VAULT_LEN
      · have h := encode_base_spec state vault (by
          have hv := congrArg UScalar.val base
          simpa [Slice.len, Slice.length, basalt_core.VAULT_LEN] using hv) ext
        rw [refused] at h
        simp at h
      · simp_all [basalt_core.encode]
    · have h := encode_mismatch state vault (by simp_all)
      simp_all
/-- Successful base encoding into 81-byte storage preserves every byte before offset 72 and the bump
byte at offset 80. -/
theorem encode_base_identity (state out : Slice U8) (vault : basalt_core.Vault)
    (size : state.length = 81) (base : vault.extended = false)
    (encoded : basalt_core.encode state vault = ok (true, out))
    (index : Nat) (identity : index < 72 ∨ index = 80) :
    out.val[index]! = state.val[index]! := by
  have h := encode_base_spec state vault size base
  rw [encoded] at h
  simp only [WP.spec_ok] at h
  rw [h.2]
  apply List.getElem!_setSlice!_same
  have len := (core.num.U64.to_le_bytes vault.nonce).property
  simp_all [core.num.U64.to_le_bytes]
  omega
/-- Successful extended encoding into 121-byte storage preserves every byte before offset 72 and the
bump byte at offset 80. -/
theorem encode_plan_identity (state out : Slice U8) (vault : basalt_core.Vault)
    (size : state.length = 121) (plan : vault.extended = true)
    (encoded : basalt_core.encode state vault = ok (true, out))
    (index : Nat) (identity : index < 72 ∨ index = 80) :
    out.val[index]! = state.val[index]! := by
  have h := encode_plan_spec state vault size plan
  rw [encoded] at h
  simp only [WP.spec_ok] at h
  rw [h.2]
  rw [List.getElem!_setSlice!_prefix _ _ 113 index (by omega)]
  rw [List.getElem!_setSlice!_prefix _ _ 81 index (by omega)]
  apply List.getElem!_setSlice!_same
  simp [core.num.U64.to_le_bytes]
  omega
/-- Successful base encoding into 81-byte storage preserves the first eight bytes verbatim. -/
theorem encode_base_magic (state out : Slice U8) (vault : basalt_core.Vault)
    (size : state.length = 81) (base : vault.extended = false)
    (encoded : basalt_core.encode state vault = ok (true, out)) :
    out.val.take 8 = state.val.take 8 := by
  have h := encode_base_spec state vault size base
  rw [encoded] at h
  simp only [WP.spec_ok] at h
  rw [h.2]
  simp [List.setSlice!, List.take_append, List.take_take, size]
/-- Successful extended encoding into 121-byte storage preserves the first eight bytes verbatim. -/
theorem encode_plan_magic (state out : Slice U8) (vault : basalt_core.Vault)
    (size : state.length = 121) (plan : vault.extended = true)
    (encoded : basalt_core.encode state vault = ok (true, out)) :
    out.val.take 8 = state.val.take 8 := by
  have h := encode_plan_spec state vault size plan
  rw [encoded] at h
  simp only [WP.spec_ok] at h
  rw [h.2]
  simp [List.setSlice!, List.take_append, List.take_take, size]
/-- Encoding refuses with unchanged bytes exactly when storage length differs from 81 bytes for base
allocation or 121 bytes for extended allocation. -/
theorem encode_refused_iff (state : Slice U8) (vault : basalt_core.Vault) :
    basalt_core.encode state vault = ok (false, state) ↔
      state.length ≠ (if vault.extended then 121 else 81) := by
  cases ext : vault.extended
  · by_cases size : state.length = 81
    · have h := encode_base_spec state vault size ext
      constructor
      · intro refused
        rw [refused] at h
        simp at h
      · simp [size]
    · have base : Slice.len state ≠ basalt_core.VAULT_LEN := by
        simpa [Slice.len, Slice.length, basalt_core.VAULT_LEN, UScalar.eq_equiv] using size
      by_cases plan : Slice.len state = basalt_core.PLAN_VAULT_LEN <;>
        simp [basalt_core.encode, ext, size, base, plan]
  · by_cases size : state.length = 121
    · have h := encode_plan_spec state vault size ext
      constructor
      · intro refused
        rw [refused] at h
        simp at h
      · simp [size]
    · have plan : Slice.len state ≠ basalt_core.PLAN_VAULT_LEN := by
        simpa [Slice.len, Slice.length, basalt_core.PLAN_VAULT_LEN, UScalar.eq_equiv] using size
      simp [basalt_core.encode, ext, size, plan]
end Basalt
