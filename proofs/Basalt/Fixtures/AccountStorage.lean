/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellStorage

/-! # Vault growth and readback examples

Exhibits initialized and grown vault storage and an extended encode-decode round trip with nonce
258 and expiry 513 while enrollment identity bytes remain unchanged.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell

/-- Uses 32 repetitions of byte 11 as the storage fixture's enrollment domain. -/
def witnessDomain : Aeneas.Std.Array U8 32#usize := Array.repeat 32#usize 11#u8
/-- Uses 32 repetitions of byte 22 as the storage fixture's signing key. -/
def witnessKey : Aeneas.Std.Array U8 32#usize := Array.repeat 32#usize 22#u8

/-- Supplies an unextended enrollment record with nonce zero, bump 254 and no active plan for codec
readback. -/
def witnessRecord : Record :=
  { domain := witnessDomain, key := witnessKey, nonce := 0#u64, bump := 254#u8,
    extended := false, head := Array.repeat 32#usize 0#u8, expiry := 0#u64 }

/-- Supplies an extended vault with 1000 lamports, nonce 258, head byte 3 and expiry 513 for growth
and storage checks. -/
def witnessVault : Vault :=
  { lamports := 1000#u64, nonce := 258#u64, extended := true,
    head := Array.repeat 32#usize 3#u8, expiry := 513#u64 }

theorem initialized_witness :
    decode (initialData witnessDomain witnessKey 254#u8) = ok (some witnessRecord) :=
  initialized_decode witnessDomain witnessKey 254#u8

theorem grown_witness :
    decode (growData (initialData witnessDomain witnessKey 254#u8)) =
      ok (some { witnessRecord with
        extended := true
        head := Array.repeat 32#usize 0#u8
        expiry := 0#u64 }) :=
  grown_decode _ _ (initialData_length _ _ _) initialized_witness

/-- Growing and encoding the initialized fixture produces a 121-byte vault with nonce 258, a head of
repeated byte 3 and expiry 513 while preserving bytes below offset 72 and the bump at offset 80. -/
theorem store_witness :
    ∃ out,
      encode (storeInput (initialData witnessDomain witnessKey 254#u8) true witnessVault)
        witnessVault = ok (true, out) ∧
      decode out = ok (some { witnessRecord with
        nonce := 258#u64
        extended := true
        head := Array.repeat 32#usize 3#u8
        expiry := 513#u64 }) ∧
      out.length = 121 ∧
      (∀ i : Nat, i < 72 ∨ i = 80 →
        out.val[i]! = (initialData witnessDomain witnessKey 254#u8).val[i]!) := by
  have input : storeInput (initialData witnessDomain witnessKey 254#u8) true witnessVault =
      growData (initialData witnessDomain witnessKey 254#u8) := rfl
  have base : WalletBaseInvariant witnessVault := by
    intro h
    simp [witnessVault] at h
  obtain ⟨out, enc, _⟩ := vault_roundtrip_written _ witnessVault _ grown_witness
    (by simp [growData_length, initialData_length, witnessVault]) base
  have encoded : encode
      (storeInput (initialData witnessDomain witnessKey 254#u8) true witnessVault)
      witnessVault = ok (true, out) := by rw [input]; exact enc
  have result := store_readback _ out witnessRecord witnessVault true initialized_witness
    encoded base
  refine ⟨out, encoded, result.1, ?_, ?_⟩
  · simpa [witnessVault, initialData_length] using result.2
  · intro i hi
    exact store_identity _ out witnessRecord witnessVault true initialized_witness encoded i hi

end Basalt.Shell
