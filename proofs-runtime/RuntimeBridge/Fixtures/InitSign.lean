/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.InitSystem
import RuntimeBridge.InitCpi

/-! # Concrete initialization signer preparation

The Allocate(81) request of `program/src/lib.rs::initialize` (8c5ef62) uses the caller
serialization pointers and vault seed group.
Its fixture-only hash returns the vault key and its curve predicate is false. These mocks
exercise signer preparation; they do not represent deployed SHA-256 or curve primitives.
-/

open Aeneas.Std Solanalib.Runtime
namespace Basalt.RuntimeBridge.InitSignFixture
open InitSystem InitSystem.Fixtures

/-- The caller requests a writable vault without granting it outer signer privilege. -/
def caller : Frame := ⟨3, [⟨1, false, true⟩, ⟨2, false, false⟩], []⟩

/-- The native-call fixture extended with executable System and caller program accounts. -/
def input : TxState := {fixtureEntry with
  keys := fixtureEntry.keys ++ [fixtureKey 3]
  accts := [{Account.missing with lamports := 100},
    {Account.missing with lamports := 1},
    {Account.missing with executable := true, owner := Ids.nativeLoader},
    {Account.missing with executable := true, owner := Ids.bpfLoaderUpgradeable}]
  stack := [caller] }

/-- The copied ABI-v1 invocation context uses the actual serialized caller layout. -/
def context : InvCtx :=
  ⟨.v1, .L, caller, layout .v1 mainnet input caller, 32768, mainnet.release⟩

/-- The vault's first full serialized record starts after the account count. -/
def vaultSlot : SerAcct := ⟨0, ⟨1, false, true⟩, .acct ⟨1, false, true⟩, 8, 0⟩

/-- The slot used for pointer translation is the actual first serialized vault record. -/
theorem serialized_slot : context.layout.head? = some vaultSlot := rfl

/-- The account-info pointers are all obtained from the runtime serialization function. -/
def vaultInfo : CpiAccountInfo :=
  let (ka, oa, la, da) := serAddrs context vaultSlot
  ⟨fixtureKey 2, ka, oa, la, da, 0, true, 1, Ids.systemProgram, []⟩

/-- The exact domain and key seed bytes passed by the source, with canonical bump 255. -/
def signerGroup : List Bytes :=
  InitCpi.vaultSeeds (address (fixtureKey 4)) (address (fixtureKey 5)) 255#u8

/-- The concrete Allocate request has one writable signer meta and translated pointers. -/
def request : CpiReq :=
  ⟨InitCpi.vaultInstruction (fixtureKey 2) (u32le 8 ++ u64le 81),
    [vaultInfo], true, [signerGroup]⟩

/-- The explicit fixture mocks return the vault key and accept its off-curve derivation. -/
def mockPrims (P : Prims) : Prims := {P with
  sha256 := fun _ => (fixtureKey 2).bytes
  sha256_length := fun _ => (fixtureKey 2).length_eq
  onCurve := fun _ => false }

private theorem prefix_length : (strBytes "quantu-keep-v1").length = 14 := by
  have size : "quantu-keep-v1".toByteArray.size = 14 := rfl
  simp [strBytes, ByteArray.toList, ByteArray.toList.loop, size]

/-- The fixture address search succeeds at the canonical first candidate, bump 255. -/
theorem canonical_bump (P : Prims) :
    findProgramAddress (mockPrims P)
      (seeds (address (fixtureKey 4)) (address (fixtureKey 5))) (fixtureKey 3) =
        some (fixtureKey 2, 255) := by
  unfold findProgramAddress findProgramAddressBytes
  rw [findProgramAddressBytes.go]
  simp [createProgramAddressBytes, mockPrims, seeds, prefix_length, MAX_SEEDS,
    MAX_SEED_LEN, Pubkey.length_eq, Pubkey.ofBytes_bytes]

/-- The prepared native instruction contains exactly the writable signer vault account. -/
def prepared : CpiPrep :=
  ⟨⟨2, [⟨1, true, true⟩], u32le 8 ++ u64le 81⟩,
    [⟨1, vaultInfo, 0, vaultSlot, true, true, true⟩]⟩

/-- Actual CPI preparation grants the derived signer using native serialization pointers. -/
theorem allocate_prepared (P : Prims) :
    cpiPrepare mainnet (mockPrims P) context input request = .ok prepared := by
  simp [cpiPrepare, request, pdaSigners, pdaSignersCrypto, mapE, signerGroup,
    InitCpi.vaultSeeds, createProgramAddressBytes, mockPrims, seeds, prefix_length,
    MAX_SIGNERS, MAX_SEEDS, MAX_SEED_LEN, Pubkey.length_eq, Pubkey.ofBytes_bytes]
  rfl

/-- The identical request without its signer seed group fails privilege preparation. -/
theorem missing_seed_refused (P : Prims) :
    cpiPrepare mainnet (mockPrims P) context input {request with signers := []} =
      .error .PrivilegeEscalation := by
  rfl

/-- The successful signer privilege is derived rather than supplied by the outer frame. -/
theorem outer_vault_unsigned : caller.signerTx 1 = false ∧
    prepared.callee.accounts = [⟨1, true, true⟩] ∧
    (input.acct 2).executable = true ∧ (input.acct 3).executable = true := by
  decide

end Basalt.RuntimeBridge.InitSignFixture
