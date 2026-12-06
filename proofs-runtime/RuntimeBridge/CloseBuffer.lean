/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Solanalib.Runtime.ReadBack
import Solanalib.Runtime.Memory

/-! # Receipt close buffer writes

Specifies the three ordered ABI-v1 close writes, including the receipt's closed header and
signed resize counter. Proves buffer layout, backing-data and preserved-slice properties
independently of transaction admission.
-/

namespace Basalt.RuntimeBridge
open Solanalib.Runtime

/-- The two ordered instruction accounts of close, with arbitrary program and data. -/
def closeFrame (programIdx : Nat) (data : Bytes) (s r : InstrAcct) : Frame :=
  ⟨programIdx, [s, r], data⟩

/-- The sponsor's nonduplicate serialized position. -/
def sponsorSlot (p : Profile) (ts : TxState) (f : Frame) (s : InstrAcct) : SerAcct :=
  ⟨0, s, .acct s, recordOffset .v1 p ts f 0, (ts.acct s.txIdx).data.length⟩

/-- The receipt's nonduplicate serialized position. -/
def receiptSlot (p : Profile) (ts : TxState) (f : Frame) (r : InstrAcct) : SerAcct :=
  ⟨1, r, .acct r, recordOffset .v1 p ts f 1, (ts.acct r.txIdx).data.length⟩

/-- The SDK shrink counter wraps the original target length to its native 32-bit word. -/
def closeResizeCounter (ts : TxState) (f : Frame) : Nat :=
  2^32 - ((ts.acct ((f.accounts[1]?.map InstrAcct.txIdx).getD 0)).data.length % 2^32)

/-- The source-ordered balance, resize-counter and zero-header writes. -/
def closeBuffer (p : Profile) (ts : TxState) (f : Frame) (credited : Nat) : Bytes :=
  let b := serialize .v1 p ts f
  let so := recordOffset .v1 p ts f 0
  let ro := recordOffset .v1 p ts f 1
  writeAt (writeAt (writeAt b (so + 72) (u64le credited)) (ro + 4)
    (u32le (closeResizeCounter ts f))) (ro + 40) (List.replicate 48 0)

/-- Distinct transaction indices occupy the two full ABI-v1 records. -/
theorem close_layout (p : Profile) (ts : TxState) (f : Frame) (s r : InstrAcct)
    (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx) :
    layout .v1 p ts f = [sponsorSlot p ts f s, receiptSlot p ts f r] := by
  have hs : slotOf f 0 s = .acct s := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha]
  have hr : slotOf f 1 r = .acct r := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, hd]
  simp [layout, ha, sponsorSlot, receiptSlot, hs, hr]

private theorem close_records (p : Profile) (ts : TxState) (f : Frame) (s r : InstrAcct)
    (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx) :
    records .v1 p ts f =
      [recordV1 s.signer s.writable (ts.key s.txIdx) (ts.acct s.txIdx)
        (rentEpochField p (ts.acct s.txIdx)),
       recordV1 r.signer r.writable (ts.key r.txIdx) (ts.acct r.txIdx)
        (rentEpochField p (ts.acct r.txIdx))] := by
  simp [records, slots, slotOf, Frame.firstIdx, List.findIdx?_cons, ha, hd, slotRecord]

/-- The ordered sponsor record starts immediately after the account count. -/
theorem sponsor_offset (p : Profile) (ts : TxState) (f : Frame) :
    recordOffset .v1 p ts f 0 = 8 := by
  simp [recordOffset, prefixLen]

/-- The receipt follows the complete sponsor record, including reserved backing. -/
theorem receipt_offset (p : Profile) (ts : TxState) (f : Frame) (s r : InstrAcct)
    (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx) :
    recordOffset .v1 p ts f 1 =
      8 + (96 + (ts.acct s.txIdx).data.length + MAX_PERMITTED_DATA_INCREASE +
        pad8 (ts.acct s.txIdx).data.length) := by
  simp [recordOffset, close_records p ts f s r ha hd, prefixLen, length_recordV1]

private theorem store_region_L {c : InvCtx} {st out : InvState} {o : Nat} {bs : Bytes}
    (hc : c.cfg = .L) (hn : bs.length ≠ 0)
    (h : storeRegion c st (MM_INPUT_START + o) bs = .ok out) :
    out = {st with buf := writeAt st.buf o bs} := by
  unfold storeRegion at h
  rw [ite_eq_right hn] at h
  split at h
  · contradiction
  · simp only [storeAt, hc, Nat.add_sub_cancel_left] at h
    exact (Except.ok.inj h).symm

/-- Restoring the original byte after an in-place replacement recovers the input bytes. -/
private theorem restore_marker {b : Bytes} {off : Nat} {free held : UInt8}
    (marker : slice b off 1 = [free]) : writeAt (writeAt b off [held]) off [free] = b := by
  induction b generalizing off with
  | nil => simp [slice] at marker
  | cons a rest ih =>
    cases off with
    | zero =>
      change [a] = [free] at marker
      cases marker
      rfl
    | succ i => exact congrArg (List.cons a) (ih (off := i) marker)

/-- A shared borrow exposes 254 while held and restores the entire input state on release. -/
theorem close_marker_pair {c : InvCtx} {st held released : InvState} {off : Nat}
    (copied : c.cfg = .L) (free : slice st.buf off 1 = [255])
    (acquire : storeRegion c st (MM_INPUT_START + off) [254] = .ok held)
    (release : storeRegion c held (MM_INPUT_START + off) [255] = .ok released) :
    slice held.buf off 1 = [254] ∧ released = st := by
  have room : off + 1 ≤ st.buf.length := by
    have h := congrArg List.length free
    simp only [slice, List.length_take, List.length_drop, List.length_cons, List.length_nil] at h
    omega
  have one := store_region_L copied (by decide) acquire
  have two := store_region_L copied (by decide) release
  subst held
  subst released
  exact ⟨slice_writeAt_self (src := [254]) room, by
    simp only [restore_marker (held := 254) free]⟩

/-- Successful memory-L stores have exactly the ordered close buffer effect. -/
theorem close_buffer_store_region (p : Profile) (ts : TxState) (f : Frame)
    (credited : Nat) (c : InvCtx) (st st1 st2 st3 : InvState)
    (hc : c.cfg = .L) (hb : st.buf = serialize .v1 p ts f)
    (h1 : storeRegion c st (MM_INPUT_START + recordOffset .v1 p ts f 0 + 72)
      (u64le credited) = .ok st1)
    (h2 : storeRegion c st1 (MM_INPUT_START + recordOffset .v1 p ts f 1 + 4)
      (u32le (closeResizeCounter ts f)) = .ok st2)
    (h3 : storeRegion c st2 (MM_INPUT_START + recordOffset .v1 p ts f 1 + 40)
      (List.replicate 48 0) = .ok st3) :
    st3 = { st with buf := closeBuffer p ts f credited } := by
  have e1 := store_region_L (bs := u64le credited) hc (by simp [u64le])
    (o := recordOffset .v1 p ts f 0 + 72) (by simpa only [Nat.add_assoc] using h1)
  have e2 := store_region_L (bs := u32le (closeResizeCounter ts f)) hc (by simp [u32le])
    (o := recordOffset .v1 p ts f 1 + 4) (by simpa only [Nat.add_assoc] using h2)
  have e3 := store_region_L (bs := List.replicate 48 0) hc (by simp)
    (o := recordOffset .v1 p ts f 1 + 40)
    (by simpa only [Nat.add_assoc] using h3)
  rw [e3, e2, e1]
  simp only [closeBuffer, hb]

private theorem slice_write_disjoint {b src : Bytes} {off o n : Nat}
    (hb : off + src.length ≤ b.length)
    (hd : o + n ≤ off ∨ off + src.length ≤ o) :
    slice (writeAt b off src) o n = slice b o n := by
  rcases hd with h | h
  · exact slice_writeAt_left hb h
  · exact slice_writeAt_right hb h

private theorem serialized_room (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx) :
    recordOffset .v1 p ts f 1 + 96 + (ts.acct r.txIdx).data.length ≤
      (serialize .v1 p ts f).length := by
  have recs := close_records p ts f s r ha hd
  have body : recordOffset .v1 p ts f 1 + 96 + (ts.acct r.txIdx).data.length ≤
      (serializeBody .v1 p ts f).length := by
    simp only [serializeBody, List.length_append, u64le, length_leBytes]
    rw [recs]
    simp only [List.flatten_cons, List.flatten_nil, List.length_append,
      List.length_nil, length_recordV1]
    rw [receipt_offset p ts f s r ha hd]
    omega
  simp only [serialize]
  split
  · simp only [List.length_append]; omega
  · exact body

/-- Slices disjoint from all three writes preserve the serialized entry bytes. -/
theorem close_buffer_slice_unchanged (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited o n : Nat)
    (hs : o + n ≤ recordOffset .v1 p ts f 0 + 72 ∨
      recordOffset .v1 p ts f 0 + 80 ≤ o)
    (hrd : o + n ≤ recordOffset .v1 p ts f 1 + 4 ∨
      recordOffset .v1 p ts f 1 + 8 ≤ o)
    (hrh : o + n ≤ recordOffset .v1 p ts f 1 + 40 ∨
      recordOffset .v1 p ts f 1 + 88 ≤ o) :
    slice (closeBuffer p ts f credited) o n = slice (serialize .v1 p ts f) o n := by
  have room := serialized_room p ts f s r ha hd
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  have h1 : recordOffset .v1 p ts f 0 + 72 + (u64le credited).length ≤
      (serialize .v1 p ts f).length := by simp only [u64le, length_leBytes]; omega
  have h2 : recordOffset .v1 p ts f 1 + 4 + (u32le (closeResizeCounter ts f)).length ≤
      (serialize .v1 p ts f).length := by simp only [u32le, length_leBytes]; omega
  have h3 : recordOffset .v1 p ts f 1 + 40 + (List.replicate 48 (0 : UInt8)).length ≤
      (serialize .v1 p ts f).length := by simp only [List.length_replicate]; omega
  unfold closeBuffer
  have len1 := length_writeAt h1
  have len2 := length_writeAt (bs := writeAt (serialize .v1 p ts f)
    (recordOffset .v1 p ts f 0 + 72) (u64le credited))
    (off := recordOffset .v1 p ts f 1 + 4) (src := u32le (closeResizeCounter ts f))
    (by rw [len1]; exact h2)
  rw [slice_write_disjoint (by rw [len2, len1]; exact h3)
    (by simpa only [List.length_replicate] using hrh)]
  rw [slice_write_disjoint (by rw [len1]; exact h2)
    (by simpa only [u32le, length_leBytes] using hrd)]
  exact slice_write_disjoint h1 (by simpa only [u64le, length_leBytes] using hs)

/-- Close retains the receipt's full logical backing bytes at their entry position. -/
theorem close_buffer_receipt_backing (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited : Nat) :
    slice (closeBuffer p ts f credited) (recordOffset .v1 p ts f 1 + 88)
      (ts.acct r.txIdx).data.length = (ts.acct r.txIdx).data := by
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  rw [close_buffer_slice_unchanged p ts f s r ha hd credited _ _
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
  have recs := close_records p ts f s r ha hd
  rw [slice_serialize_record (j := 1) (by rw [recs]; simp)
    (by simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero,
      length_recordV1]; omega)]
  simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero]
  exact (recordV1_fields _ _ _ _ _).2.2.2.2.2

/-- The SDK header clear writes exactly 48 zero bytes, after the resize-counter store. -/
theorem close_buffer_zero_header (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited : Nat) :
    slice (closeBuffer p ts f credited) (recordOffset .v1 p ts f 1 + 40) 48 =
      List.replicate 48 0 := by
  have room := serialized_room p ts f s r ha hd
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  have h1 : recordOffset .v1 p ts f 0 + 72 + (u64le credited).length ≤
      (serialize .v1 p ts f).length := by simp only [u64le, length_leBytes]; omega
  have h2 : recordOffset .v1 p ts f 1 + 4 + (u32le (closeResizeCounter ts f)).length ≤
      (serialize .v1 p ts f).length := by simp only [u32le, length_leBytes]; omega
  unfold closeBuffer
  change slice (writeAt _ _ _) _ (List.replicate 48 (0 : UInt8)).length = _
  apply slice_writeAt_self
  rw [length_writeAt (by rw [length_writeAt h1]; exact h2), length_writeAt h1]
  simp only [List.length_replicate]
  omega

/-- Loader observations of the receipt after the actual close header writes. -/
theorem close_buffer_receipt_vals (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited : Nat) :
    bufVals .v1 (closeBuffer p ts f credited) (receiptSlot p ts f r) =
      ⟨0, 0, [], Ids.systemProgram⟩ := by
  have hh := close_buffer_zero_header p ts f s r ha hd credited
  have howner := congrArg (fun b => slice b 0 32) hh
  have hlam := congrArg (fun b => slice b 32 8) hh
  have hlen := congrArg (fun b => slice b 40 8) hh
  rw [slice_slice (by omega)] at howner hlam hlen
  simp only [Nat.add_zero] at howner
  have h32 : recordOffset .v1 p ts f 1 + 40 + 32 =
      recordOffset .v1 p ts f 1 + 72 := by omega
  have h40 : recordOffset .v1 p ts f 1 + 40 + 40 =
      recordOffset .v1 p ts f 1 + 80 := by omega
  rw [h32] at hlam
  rw [h40] at hlen
  simp only [bufVals, receiptSlot, Abi.lenOff, Abi.lamportsOff, Abi.dataOff,
    Abi.ownerOff, hlen, hlam, howner]
  rfl

private theorem sponsor_slice (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited k n : Nat)
    (hk : k + n ≤ 72 ∨ 80 ≤ k)
    (hb : k + n ≤ 96 + (ts.acct s.txIdx).data.length +
      MAX_PERMITTED_DATA_INCREASE + pad8 (ts.acct s.txIdx).data.length) :
    slice (closeBuffer p ts f credited) (recordOffset .v1 p ts f 0 + k) n =
      slice (recordV1 s.signer s.writable (ts.key s.txIdx) (ts.acct s.txIdx)
        (rentEpochField p (ts.acct s.txIdx))) k n := by
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  rw [close_buffer_slice_unchanged p ts f s r ha hd credited _ _
    (by rcases hk with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    (Or.inl (by omega)) (Or.inl (by omega))]
  have recs := close_records p ts f s r ha hd
  rw [slice_serialize_record (j := 0) (by rw [recs]; simp)
    (by simpa only [recs, List.getElem_cons_zero, length_recordV1] using hb)]
  simp only [recs, List.getElem_cons_zero]

/-- The sponsor receives the exact encoded refund; its other loader fields are retained. -/
theorem close_buffer_sponsor_vals (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited : Nat) (hc : credited < 256^8)
    (hl : (ts.acct s.txIdx).data.length < 256^8) :
    bufVals .v1 (closeBuffer p ts f credited) (sponsorSlot p ts f s) =
      ⟨credited, (ts.acct s.txIdx).data.length, (ts.acct s.txIdx).data,
        (ts.acct s.txIdx).owner⟩ := by
  have room := serialized_room p ts f s r ha hd
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  have h1 : recordOffset .v1 p ts f 0 + 72 + (u64le credited).length ≤
      (serialize .v1 p ts f).length := by simp only [u64le, length_leBytes]; omega
  have h2 : recordOffset .v1 p ts f 1 + 4 + (u32le (closeResizeCounter ts f)).length ≤
      (serialize .v1 p ts f).length := by simp only [u32le, length_leBytes]; omega
  have h3 : recordOffset .v1 p ts f 1 + 40 + (List.replicate 48 (0 : UInt8)).length ≤
      (serialize .v1 p ts f).length := by simp only [List.length_replicate]; omega
  have hlam : slice (closeBuffer p ts f credited)
      (recordOffset .v1 p ts f 0 + 72) 8 = u64le credited := by
    unfold closeBuffer
    rw [slice_writeAt_left
      (by rw [length_writeAt (by rw [length_writeAt h1]; exact h2), length_writeAt h1];
          exact h3) (by omega)]
    rw [slice_writeAt_left (by rw [length_writeAt h1]; exact h2) (by omega)]
    exact slice_writeAt_self h1
  have hlen := sponsor_slice p ts f s r ha hd credited 80 8 (Or.inr (by omega))
    (by omega)
  have hdata := sponsor_slice p ts f s r ha hd credited 88
    (ts.acct s.txIdx).data.length (Or.inr (by omega)) (by omega)
  have howner := sponsor_slice p ts f s r ha hd credited 40 32 (Or.inl (by omega))
    (by omega)
  rw [(recordV1_fields _ _ _ _ _).2.2.2.2.1] at hlen
  rw [(recordV1_fields _ _ _ _ _).2.2.2.2.2] at hdata
  rw [(recordV1_fields _ _ _ _ _).2.2.1] at howner
  simp only [bufVals, sponsorSlot, Abi.lenOff, Abi.lamportsOff, Abi.dataOff,
    Abi.ownerOff, hlen, hlam, u64le, leNat_leBytes_of_lt hc,
    leNat_leBytes_of_lt hl, hdata, howner, Pubkey.ofBytes_bytes]

/-- The loader initializes the signed per-record resize counter to zero. -/
theorem receipt_entry_padding (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx) :
    slice (serialize .v1 p ts f) (recordOffset .v1 p ts f 1 + 4) 4 = [0, 0, 0, 0] := by
  have recs := close_records p ts f s r ha hd
  rw [slice_serialize_record (j := 1) (by rw [recs]; simp)
    (by simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero,
      length_recordV1]; omega)]
  simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero]
  exact recordV1_padding _ _ _ _ _

/-- The stored signed resize counter encodes the original target length modulo 2^32. -/
theorem close_buffer_resize_counter (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited : Nat) :
    slice (closeBuffer p ts f credited) (recordOffset .v1 p ts f 1 + 4) 4 =
      u32le (2^32 - ((ts.acct r.txIdx).data.length % 2^32)) := by
  have room := serialized_room p ts f s r ha hd
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  have h1 : recordOffset .v1 p ts f 0 + 72 + (u64le credited).length ≤
      (serialize .v1 p ts f).length := by simp only [u64le, length_leBytes]; omega
  have h2 : recordOffset .v1 p ts f 1 + 4 + (u32le (closeResizeCounter ts f)).length ≤
      (serialize .v1 p ts f).length := by simp only [u32le, length_leBytes]; omega
  unfold closeBuffer
  rw [slice_writeAt_left
    (by rw [length_writeAt (by rw [length_writeAt h1]; exact h2), length_writeAt h1]
        simp only [List.length_replicate]; omega) (by omega)]
  rw [← show closeResizeCounter ts f =
    2^32 - ((ts.acct r.txIdx).data.length % 2^32) by simp [closeResizeCounter, ha]]
  exact slice_writeAt_self (by rw [length_writeAt h1]; exact h2)

/-- Every byte after the receipt header is retained, including realloc backing and rent. -/
theorem close_buffer_receipt_tail (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited n : Nat) :
    slice (closeBuffer p ts f credited) (recordOffset .v1 p ts f 1 + 88) n =
      slice (serialize .v1 p ts f) (recordOffset .v1 p ts f 1 + 88) n := by
  have so := sponsor_offset p ts f
  have ro := receipt_offset p ts f s r ha hd
  exact close_buffer_slice_unchanged p ts f s r ha hd credited _ _
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

/-- The two-record layout premises hold for distinct concrete account indices. -/
theorem Fixtures.close_layout_witness (p : Profile) (ts : TxState) :
    let s : InstrAcct := ⟨0, true, true⟩
    let r : InstrAcct := ⟨1, false, true⟩
    let f := closeFrame 2 [7] s r
    layout .v1 p ts f = [sponsorSlot p ts f s, receiptSlot p ts f r] := by
  exact close_layout p ts _ _ _ rfl (by decide)

/-- A nonzero refund cannot be observed as a zero sponsor balance. -/
theorem close_buffer_sponsor_nonzero (p : Profile) (ts : TxState) (f : Frame)
    (s r : InstrAcct) (ha : f.accounts = [s, r]) (hd : s.txIdx ≠ r.txIdx)
    (credited : Nat) (hc : credited < 256^8)
    (hl : (ts.acct s.txIdx).data.length < 256^8) (hn : credited ≠ 0) :
    (bufVals .v1 (closeBuffer p ts f credited) (sponsorSlot p ts f s)).lamports ≠ 0 := by
  rw [close_buffer_sponsor_vals p ts f s r ha hd credited hc hl]
  exact hn

end Basalt.RuntimeBridge
