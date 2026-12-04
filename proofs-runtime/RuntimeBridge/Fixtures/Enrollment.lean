/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentBuffer
import RuntimeBridge.Fixtures.InitSign

/-! # Allocation and the next invocation's caller view

The signed vault fixture starts with a real zero-length serialized record. The native
allocation, caller refresh and following copy-in use the original slot throughout.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.InitSignFixture
open Basalt.RuntimeBridge.InitSystem.Fixtures

namespace Basalt.RuntimeBridge.EnrollmentFixture

/-- The caller starts with its actual ABI-v1 serialization. -/
def start : InvState := ⟨input, serialize .v1 mainnet input caller, 0, []⟩

/-- Allocate changes the single vault record and the transaction's resize counter. -/
def grown : TxState := {input.setAcct 1 {input.acct 1 with data := List.replicate 81 0} with
  resizeDelta := 81}

/-- Both native requests refer to the same original slot. Only the SDK's live length varies. -/
def translated (len : Nat) : Translated :=
  ⟨1, {vaultInfo with dataLen := len}, 0, vaultSlot, true, true, true⟩

/-- The caller receives the 81 zero bytes and length word at the zero-length entry position. -/
def resumed : InvState :=
  {start with ts := grown, buf := refreshed start.buf vaultSlot.offset 0 (grown.acct 1)}

/-- The originally empty slot decodes the vault account at offset eight. -/
private theorem original_fields : Fields start.buf vaultSlot.offset (input.acct 1) := by
  exact serialized_fields mainnet input caller 0 ⟨1, false, true⟩ (by decide) rfl

/-- The original empty vault reservation holds the allocation without moving the next record. -/
private theorem room : vaultSlot.offset + 88 + (grown.acct 1).data.length ≤ start.buf.length := by
  change 8 + 88 + 81 ≤ (serializeBody .v1 mainnet input caller).length
  have recs := PaymentBuffer.records_two mainnet input caller ⟨1, false, true⟩ ⟨2, false, false⟩
    rfl (by decide)
  simp only [serializeBody, recs, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_nil, slotRecord, length_recordV1, u64le, length_leBytes,
    MAX_PERMITTED_DATA_INCREASE]
  omega

/-- Actual native allocation and actual copy-back return the new SDK length at info index zero. -/
theorem allocate_copyback :
    sysAllocate ⟨input, prepared.callee, mainnet.release⟩ input 0 (fixtureKey 2, none) 81 =
        .ok grown ∧
      updateCaller mainnet context {start with ts := grown} [translated 0] =
        .ok (resumed, [(0, 81)]) ∧
      (cpiAnswer resumed request [(0, 81)] [translated 0]).out = [u64le 81] := by
  exact ⟨rfl, rfl, rfl⟩

/-- After Allocate the same originally empty record exposes the exact grown account. -/
theorem allocated_fields : Fields resumed.buf vaultSlot.offset (grown.acct 1) := by
  exact (refreshed_fields start.buf vaultSlot.offset 0 (grown.acct 1)
    original_fields.length room).1

/-- The next copy-in consumes the refreshed 81 bytes and preserves the System-owned vault. -/
theorem assign_copyin : updateCallee mainnet context resumed [translated 81] = .ok resumed := by
  have view := allocated_fields.caller (c := context) (x := translated 81) (st := resumed)
    rfl rfl rfl (by decide)
  change callerView context resumed (translated 81) =
    ((grown.acct 1).lamports, (grown.acct 1).owner, (grown.acct 1).data.length,
      (grown.acct 1).data) at view
  unfold updateCallee
  simp only [updateCalleeOne, view]
  rfl

/-- Reusing the entry length zero at the next copy-in is refused on the allocated foreign data. -/
theorem stale_length_refused :
    updateCallee mainnet context resumed [translated 0] = .error .ExternalAccountDataModified := by
  have lam : (grown.acct 1).lamports < 256^8 := by decide
  have view : callerView context resumed (translated 0) =
      ((grown.acct 1).lamports, (grown.acct 1).owner, 0, []) := by
    change (leNat (slice resumed.buf (vaultSlot.offset + 72) 8),
      Pubkey.ofBytes (slice resumed.buf (vaultSlot.offset + 40) 32), 0,
      slice resumed.buf (vaultSlot.offset + 88) 0) = _
    rw [allocated_fields.lamports, allocated_fields.owner, Pubkey.ofBytes_bytes,
      show leNat (u64le (grown.acct 1).lamports) = _ from leNat_leBytes_of_lt lam]
    rfl
  unfold updateCallee
  simp only [updateCalleeOne, view]
  rfl

end Basalt.RuntimeBridge.EnrollmentFixture
