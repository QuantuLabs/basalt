/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentCalls
import RuntimeBridge.Payments

/-! # Enrollment layout, guard and loader read-back

The three distinct input records fix the payer and vault offsets for the whole invocation.
Byte writes to the vault borrow marker preserve every field consumed by the loader.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentCalls

namespace Basalt.RuntimeBridge.EnrollmentReadBack

/-- The SDK may update the single borrow marker at the beginning of the vault record. -/
def Guards (v : SerAcct) (ops : List (Nat × Bytes)) : Prop :=
  ∀ op ∈ ops, op.1 = v.offset ∧ op.2.length ≤ 1

/-- Borrow-marker stores preserve all slices outside their one-byte footprint. -/
private theorem guard_writes {c : InvCtx} {st out : InvState} {ops : List (Nat × Bytes)}
    {v : SerAcct} (cfg : c.cfg = .L) (guards : Guards v ops)
    (ok : PaymentBuffer.stores c st ops = .ok out) :
    Overwrite st.buf out.buf v.offset 1 := by
  refine ⟨PaymentBuffer.stores_length cfg ok, ?_⟩
  intro o n sep
  apply PaymentBuffer.stores_slice cfg ok
  intro op mem
  obtain ⟨eq, bound⟩ := guards op mem
  rcases sep with left | right <;> omega

/-- The actual ABI-v1 serialization reserves the entry data and 10 KiB ahead of later records. -/
theorem serialized_room (prof : Profile) (ts : TxState) (f : Frame) (j : Nat)
    (ia : InstrAcct) (hj : j < (records .v1 prof ts f).length)
    (rec : (records .v1 prof ts f)[j] = slotRecord .v1 prof ts (.acct ia)) :
    recordOffset .v1 prof ts f j + 88 + (ts.acct ia.txIdx).data.length +
      MAX_PERMITTED_DATA_INCREASE ≤ (serialize .v1 prof ts f).length := by
  have room := prefixLen_le_length hj
  rw [rec] at room
  simp only [slotRecord, length_recordV1] at room
  have body : recordOffset .v1 prof ts f j + 88 + (ts.acct ia.txIdx).data.length +
      MAX_PERMITTED_DATA_INCREASE ≤ (serializeBody .v1 prof ts f).length := by
    simp only [recordOffset, serializeBody, List.length_append, u64le, length_leBytes]
    omega
  simp only [serialize]
  split
  · simp only [List.length_append]; omega
  · exact body

/-- The loader itself supplies both original record images and the room for an 81-byte vault
under its zero-length entry layout. -/
theorem entry_images (W : World) (ts : TxState) (f : Frame) (p v sys : InstrAcct)
    (refs : f.accounts = [p, v, sys]) (fresh : (f.accounts.map InstrAcct.txIdx).Nodup)
    (ip : p.txIdx < ts.accts.length) (iv : v.txIdx < ts.accts.length)
    (kp : ¬ IsIxSysvar ts.keys p.txIdx) (kv : ¬ IsIxSysvar ts.keys v.txIdx)
    (system : ts.key sys.txIdx = Ids.systemProgram) (empty : (ts.acct v.txIdx).data.length = 0)
    (wp : (ts.acct p.txIdx).data.length < 256^8)
    (bp : (ts.acct p.txIdx).lamports < 256^8) (bv : (ts.acct v.txIdx).lamports < 256^8) :
    let entry := invStateOf W .v1 ts f
    let ps := PaymentBuffer.recordAt W.prof ts f 0 p
    let vs := PaymentBuffer.recordAt W.prof ts f 1 v
    LayoutBounds entry ps vs sys.txIdx ∧
      AtCall entry ps vs sys.txIdx entry (ts.acct p.txIdx) (ts.acct v.txIdx) := by
  have recs := PaymentBuffer.records_three W.prof ts f p v sys refs fresh
  have h0 : 0 < (records .v1 W.prof ts f).length := by simp [records_length, refs]
  have h1 : 1 < (records .v1 W.prof ts f).length := by simp [records_length, refs]
  have rec0 : (records .v1 W.prof ts f)[0] = slotRecord .v1 W.prof ts (.acct p) := by
    simp only [recs, List.getElem_cons_zero]
  have rec1 : (records .v1 W.prof ts f)[1] = slotRecord .v1 W.prof ts (.acct v) := by
    simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero]
  have pair : p.txIdx ≠ v.txIdx ∧ p.txIdx ≠ sys.txIdx ∧ v.txIdx ≠ sys.txIdx := by
    simpa [refs, and_assoc] using fresh
  have gap : recordOffset .v1 W.prof ts f 0 + 88 + (ts.acct p.txIdx).data.length ≤
      recordOffset .v1 W.prof ts f 1 := by
    simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil, List.sum_nil,
      List.take_succ_cons, List.map_cons, List.sum_cons, slotRecord, length_recordV1]
    omega
  have available := serialized_room W.prof ts f 1 v h1 rec1
  have reserve : 81 ≤ MAX_PERMITTED_DATA_INCREASE := by decide
  have ordinary : ¬ IsIxSysvar ts.keys sys.txIdx := by
    intro eq
    obtain ⟨inRange, sysvar, _⟩ := List.idxOf?_eq_some_iff.mp eq
    have different : Ids.systemProgram ≠ Ids.sysvarInstructions := by decide
    apply different
    rw [← system]
    simpa [TxState.key, List.getD_eq_getElem?_getD, inRange] using sysvar
  refine ⟨⟨ip, iv, pair.1, Ne.symm pair.2.1, Ne.symm pair.2.2, ordinary, kp, kv,
    system, wp, gap, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    serialized_fields W.prof ts f 0 p h0 rec0, serialized_fields W.prof ts f 1 v h1 rec1,
    rfl, ?_, bp, bv, rfl, ?_⟩⟩
  · change recordOffset .v1 W.prof ts f 1 + 88 + 81 ≤ (serialize .v1 W.prof ts f).length
    omega
  · omega
  · intro o n h; rfl

/-- Successful loader read-back installs the values of a selected valid full record.
Completeness of the byte slice is needed only for that selected record. -/
theorem selected_record {pid : Nat} {buf : Bytes} {release : Release} {lay : List SerAcct}
    {ts out : TxState} {s : SerAcct} {a : InstrAcct} (distinct : NonDupDistinct lay)
    (valid : a.txIdx < ts.accts.length) (member : s ∈ lay) (role : s.slot = .acct a)
    (whole : (bufVals .v1 buf s).data.length = (bufVals .v1 buf s).postLen)
    (read : readBack .v1 .L pid buf ts lay release = .ok out) :
    out.acct a.txIdx = applied (ts.acct a.txIdx) (bufVals .v1 buf s) := by
  induction lay generalizing ts with
  | nil => cases member
  | cons h t ih =>
    cases head : h.slot with
    | dup k =>
      simp only [readBack, head] at read
      rcases List.mem_cons.mp member with rfl | tail
      · rw [head] at role; contradiction
      · exact ih distinct.2 valid tail read
    | acct first =>
      simp only [readBack, head] at read
      split at read
      · contradiction
      · rename_i mid firstRead
        have change := Changes.of_readBackAcct firstRead
        have apart := distinct.1 first head
        rcases List.mem_cons.mp member with rfl | tail
        · rw [head] at role
          cases role
          have rest := (Changes.of_readBack read).other a.txIdx (by
            rintro ⟨z, hz, b, slot, eq, _⟩
            exact apart z hz b slot eq)
          exact rest.trans (readback_account valid whole firstRead).1
        · have kept := change.other a.txIdx (fun hit => apart s tail a role hit.1)
          simpa only [kept] using ih distinct.2 (change.length.symm ▸ valid) tail read

/-- The final guard, five stores and release determine both records observed on loader return. -/
theorem final_records {c : InvCtx} {entry st last : InvState} {p v : SerAcct} {sys : Nat}
    {a b : Account} (domain key : Shell.Addr) (bump : U8) (cfg : c.cfg = .L)
    (bounds : LayoutBounds entry p v sys) (images : AtCall entry p v sys st a b)
    (size : b.data.length = 81) {pre post : List (Nat × Bytes)}
    (acquire : Guards v pre) (release : Guards v post)
    (writes : PaymentBuffer.stores c st
      (pre ++ (chunks (v.offset + 88) (enrollment domain key bump) ++ post)) = .ok last) :
    let data := Slh.bytes (Shell.initialData domain key bump).val
    Fields last.buf p.offset a ∧ Fields last.buf v.offset {b with data} ∧ last.ts = st.ts ∧
      (∀ o n, v.offset + 88 + 81 ≤ o → slice last.buf o n = slice st.buf o n) := by
  obtain ⟨leased, preOk, tail⟩ := stores_append writes
  obtain ⟨stored, put, postOk⟩ := stores_append tail
  have h0 := guard_writes cfg acquire preOk
  have h1 := guard_writes cfg release postOk
  have sep : p.offset + 88 + a.data.length ≤ v.offset := images.payerLen ▸ bounds.separate
  have vp := images.vaultFields.disjoint h0 (Or.inr (by omega))
  have pp := images.payerFields.disjoint h0 (Or.inl sep)
  have room : v.offset + 88 + 81 ≤ leased.buf.length := by
    rw [h0.length, images.size]; exact bounds.room
  obtain ⟨full, footprint, _⟩ := enrollment_stores domain key bump cfg vp size room put
  refine ⟨(pp.disjoint footprint (Or.inl (by omega))).disjoint h1 (Or.inl sep),
    full.disjoint h1 (Or.inr (by omega)), payment_stores_state cfg writes, ?_⟩
  intro o n afterVault
  rw [h1.outside o n (Or.inr (by omega)), footprint.outside o n (Or.inr (by omega)),
    h0.outside o n (Or.inr (by omega))]

end Basalt.RuntimeBridge.EnrollmentReadBack
