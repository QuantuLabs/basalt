/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellStorage

/-! # Account-model examples

Concrete model fixtures and boundary witnesses, separate from general correspondence results.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def witnessDomain : Aeneas.Std.Array U8 32#usize := Array.repeat 32#usize 11#u8
def witnessKey : Aeneas.Std.Array U8 32#usize := Array.repeat 32#usize 22#u8

def witnessRecord : Record :=
  { domain := witnessDomain, key := witnessKey, nonce := 0#u64, bump := 254#u8,
    extended := false, head := Array.repeat 32#usize 0#u8, expiry := 0#u64 }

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
