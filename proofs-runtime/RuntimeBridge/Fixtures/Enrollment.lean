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


/-- Assign installs the caller's program key without changing the allocated data. -/
def assigned : TxState := grown.setAcct 1 {grown.acct 1 with owner := fixtureKey 3}

/-- Assignment refreshes the same slot again, now keeping its 81-byte length. -/
def returned : InvState :=
  {resumed with ts := assigned, buf := refreshed resumed.buf vaultSlot.offset 81 (assigned.acct 1)}

/-- The real System assignment and its writable copy-back install the owner in the caller. -/
theorem assign_copyback :
    sysAssign ⟨grown, prepared.callee, mainnet.release⟩ grown 0 (fixtureKey 2, none)
        (fixtureKey 3) = .ok assigned ∧
      updateCaller mainnet context {resumed with ts := assigned} [translated 81] =
        .ok (returned, [(0, 81)]) := by
  have copy (buf : Bytes) :
      updateCaller mainnet context ⟨assigned, buf, 0, []⟩ [translated 81] =
        .ok (⟨assigned, refreshed buf vaultSlot.offset 81 (assigned.acct 1), 0, []⟩,
          [(0, 81)]) := by rfl
  exact ⟨rfl, copy resumed.buf⟩

/-- The first refresh occupies only the original vault fields and its 81-byte allocation. -/
private theorem first_change :
    Overwrite start.buf resumed.buf (vaultSlot.offset + 40) (48 + 81) :=
  (refreshed_fields start.buf vaultSlot.offset 0 (grown.acct 1) original_fields.length room).2

/-- The original allocation still fits after the first refresh. -/
private theorem resumed_room : vaultSlot.offset + 88 + 81 ≤ resumed.buf.length := by
  rw [first_change.length]; exact room

/-- The second refresh establishes all current fields at the same original offset. -/
private theorem second_change :
    Fields returned.buf vaultSlot.offset (assigned.acct 1) ∧
      Overwrite resumed.buf returned.buf (vaultSlot.offset + 40) (48 + 81) :=
  refreshed_fields resumed.buf vaultSlot.offset 81 (assigned.acct 1)
    allocated_fields.length resumed_room

/-- Both rounds of synchronization have the same buffer size as the original serialization. -/
private theorem returned_room : vaultSlot.offset + 88 + 81 ≤ returned.buf.length := by
  rw [second_change.2.length]; exact resumed_room

/-- The assigned account is visible at the original vault slot with its new owner and 81 zeros. -/
theorem assigned_fields : Fields returned.buf vaultSlot.offset (assigned.acct 1) :=
  second_change.1

/-- In-bounds consecutive copied-memory stores have a successful execution. -/
theorem chunks_exist (c : InvCtx) (cfg : c.cfg = .L) (st : InvState) (o : Nat)
    (xs : List Bytes) (fits : o + xs.flatten.length ≤ st.buf.length) :
    ∃ out, PaymentBuffer.stores c st (chunks o xs) = .ok out := by
  induction xs generalizing st o with
  | nil => exact ⟨st, rfl⟩
  | cons bs rest ih =>
    simp only [List.flatten_cons, List.length_append] at fits
    have head : o + bs.length ≤ st.buf.length := by omega
    let mid : InvState := {st with buf := writeAt st.buf o bs}
    have step : storeRegion c st (MM_INPUT_START + o) bs = .ok mid := by
      by_cases empty : bs = []
      · subst bs
        simp [storeRegion, mid, writeAt]
      · have positive := List.length_pos_iff.mpr empty
        simp [storeRegion, Nat.ne_of_gt positive, inRegion, head, storeAt, cfg, mid]
    have room' : o + bs.length + rest.flatten.length ≤ mid.buf.length := by
      change _ ≤ (writeAt st.buf o bs).length
      rw [length_writeAt head]; omega
    obtain ⟨last, tail⟩ := ih mid (o + bs.length) room'
    exact ⟨last, by simpa only [chunks, PaymentBuffer.stores, foldE, step] using tail⟩

/-- The actual copied stores and the extracted five slice primitives yield the same vault bytes. -/
theorem five_writes (domain key : Shell.Addr) (bump : U8) (source : Slice U8)
    (width : source.length = 81) :
    ∃ last data, EntryLedger.initialWrite source domain key bump = .ok data ∧
      PaymentBuffer.stores context returned
        (chunks (vaultSlot.offset + 88) (enrollment domain key bump)) = .ok last ∧
      Fields last.buf vaultSlot.offset {assigned.acct 1 with data := Slh.bytes data.val} ∧
      last.ts = assigned := by
  have size : (enrollment domain key bump).flatten.length = 81 := by
    simp [enrollment, Slh.bytes, pubkey]
  obtain ⟨last, ok⟩ := chunks_exist context rfl returned (vaultSlot.offset + 88)
    (enrollment domain key bump) (size ▸ returned_room)
  obtain ⟨image, _, table⟩ := enrollment_stores domain key bump rfl assigned_fields
    (by decide) returned_room ok
  exact ⟨last, _, EntryLedger.initial_write_result _ _ _ _ width, ok, image, table⟩


/-- The second serialized record holds the read-only System program. -/
private def systemSlot : SerAcct := PaymentBuffer.recordAt mainnet input caller 1 ⟨2, false, false⟩

/-- The original System record is beyond the growing vault reservation. -/
private theorem system_gap : vaultSlot.offset + 88 + 81 ≤ systemSlot.offset + 40 := by
  have recs := PaymentBuffer.records_two mainnet input caller ⟨1, false, true⟩
    ⟨2, false, false⟩ rfl (by decide)
  change 8 + 88 + 81 ≤ recordOffset .v1 mainnet input caller 1 + 40
  simp only [recordOffset, prefixLen, recs, List.take_succ_cons, List.take_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotRecord, length_recordV1]
  decide

/-- Neither copy-back overwrites the fields read from the separate System program record. -/
private theorem system_fields : Fields returned.buf systemSlot.offset (input.acct 2) := by
  have orig : Fields start.buf systemSlot.offset (input.acct 2) :=
    serialized_fields mainnet input caller 1 ⟨2, false, false⟩ (by decide) rfl
  have gap := system_gap
  exact (orig.disjoint first_change (Or.inr (by omega))).disjoint
    second_change.2 (Or.inr (by omega))

/-- The five actual stores are read back on the full two-record fixture, followed by a real
outer pop. The enrolled account has all 81 extracted bytes and the System account is preserved. -/
theorem enrollment_return :
    let domain := address (fixtureKey 4)
    let key := address (fixtureKey 5)
    let bs := Slh.bytes (Shell.initialData domain key 255#u8).val
    ∃ last body final,
      PaymentBuffer.stores context returned
        (chunks (vaultSlot.offset + 88) (enrollment domain key 255#u8)) = .ok last ∧
      readBack .v1 .L caller.programIdx last.buf last.ts context.layout mainnet.release =
        .ok body ∧ pop body = .ok final ∧
      final.acct 1 = {assigned.acct 1 with data := bs} ∧ final.acct 2 = input.acct 2 := by
  let domain := address (fixtureKey 4)
  let key := address (fixtureKey 5)
  let data := Slh.bytes (Shell.initialData domain key 255#u8).val
  let enrolled := {assigned.acct 1 with data}
  let body := assigned.setAcct 1 enrolled
  let final := {body with stack := [], topIndex := 1}
  have width : data.length = 81 := by
    simpa [data, Slh.bytes, Slice.length] using Shell.initialData_length domain key 255#u8
  have size : (enrollment domain key 255#u8).flatten.length = 81 := by
    simp [enrollment, Slh.bytes, pubkey]
  obtain ⟨last, ok⟩ := chunks_exist context rfl returned (vaultSlot.offset + 88)
    (enrollment domain key 255#u8) (size ▸ returned_room)
  obtain ⟨vf, change, table⟩ := enrollment_stores domain key 255#u8 rfl assigned_fields
    (by decide) returned_room ok
  have sf := system_fields.disjoint change (Or.inr system_gap)
  have vv := vf.loader (s := vaultSlot) (by decide) (show data.length < 256^8 by omega)
  have sv := sf.loader (s := systemSlot) (by decide) (by decide)
  have layout : context.layout = [vaultSlot, systemSlot] :=
    PaymentBuffer.layout_two mainnet input caller ⟨1, false, true⟩ ⟨2, false, false⟩
      rfl (by decide)
  let sc : SetterCtx := ⟨fixtureKey 3, 1, true, mainnet.release⟩
  have put : setDataFromSlice assigned sc data = .ok body := by
    unfold setDataFromSlice
    rw [width]
    rfl
  have install : readBackAcct .v1 .L assigned sc ⟨1, data.length, data, fixtureKey 3⟩ 0 =
      .ok body := by
    rw [width]
    change (match setDataFromSlice assigned sc data with
      | .error e => Except.error e
      | .ok t => ownerStep t sc (fixtureKey 3)) = Except.ok body
    rw [put]; rfl
  have vaultRead : readBackAcct .v1 .L assigned
      (setterCtxOf assigned caller.programIdx ⟨1, false, true⟩ mainnet.release)
      (bufVals .v1 last.buf vaultSlot) vaultSlot.entryLen = .ok body := by
    rw [vv]; exact install
  have systemRead : readBackAcct .v1 .L body
      (setterCtxOf body caller.programIdx ⟨2, false, false⟩ mainnet.release)
      (bufVals .v1 last.buf systemSlot) systemSlot.entryLen = .ok body := by
    rw [sv]; rfl
  refine ⟨last, body, final, ok, ?_, rfl, rfl, rfl⟩
  change last.ts = assigned at table
  rw [table, layout]
  simp only [readBack, show vaultSlot.slot = .acct ⟨1, false, true⟩ from rfl,
    show systemSlot.slot = .acct ⟨2, false, false⟩ from rfl, vaultRead, systemRead]

end Basalt.RuntimeBridge.EnrollmentFixture
