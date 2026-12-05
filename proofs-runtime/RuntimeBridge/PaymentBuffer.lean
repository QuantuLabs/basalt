/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Solanalib.Runtime.ReadBack
import Solanalib.Runtime.Memory

/-! # Withdrawal and claim buffer writes

Specifies encoded vault bytes and ordered paired-balance stores at the ABI-v1 account-buffer
boundary. Proves changed and preserved records from disjoint layout conditions while runtime
authority and transaction admission remain separate.
-/

open Solanalib.Runtime
namespace Basalt.RuntimeBridge.PaymentBuffer

/-- Ordered program stores, with offsets relative to the serialized input region. -/
def stores (c : InvCtx) (st : InvState) (ops : List (Nat × Bytes)) :
    Except InstrError InvState :=
  foldE (fun state op => storeRegion c state (MM_INPUT_START + op.1) op.2) st ops

private theorem store_effect {c : InvCtx} {st out : InvState} {o : Nat} {bs : Bytes}
    (hc : c.cfg = .L)
    (h : storeRegion c st (MM_INPUT_START + o) bs = .ok out) :
    out.buf = writeAt st.buf o bs ∧ out.buf.length = st.buf.length ∧
      (bs = [] ∨ o + bs.length ≤ st.buf.length) := by
  unfold storeRegion at h
  split at h
  · rename_i hn
    have nil : bs = [] := List.eq_nil_of_length_eq_zero hn
    subst bs
    cases h
    simp [writeAt]
  · cases hr : inRegion st (MM_INPUT_START + o) bs.length with
    | false => simp only [hr, ↓reduceIte] at h; cases h
    | true =>
      have hb : o + bs.length ≤ st.buf.length := by
        simp only [inRegion, Nat.add_sub_cancel_left, decide_eq_true_eq] at hr
        exact hr.2
      simp only [hr, Bool.true_eq_false, ↓reduceIte, storeAt, hc,
        Nat.add_sub_cancel_left] at h
      cases h
      exact ⟨rfl, length_writeAt hb, Or.inr hb⟩

private theorem store_slice {c : InvCtx} {st out : InvState} {o k n : Nat} {bs : Bytes}
    (hc : c.cfg = .L)
    (h : storeRegion c st (MM_INPUT_START + o) bs = .ok out)
    (hd : k + n ≤ o ∨ o + bs.length ≤ k) :
    slice out.buf k n = slice st.buf k n := by
  obtain ⟨he, _, hb⟩ := store_effect hc h
  rw [he]
  rcases hb with nil | hb
  · subst bs
    simp [writeAt]
  · rcases hd with hd | hd
    · exact slice_writeAt_left hb hd
    · exact slice_writeAt_right hb hd

/-- Every successful copied-memory store sequence preserves buffer size. -/
theorem stores_length {c : InvCtx} {st out : InvState} {ops : List (Nat × Bytes)}
    (hc : c.cfg = .L) (h : stores c st ops = .ok out) :
    out.buf.length = st.buf.length := by
  induction ops generalizing st with
  | nil => cases h; rfl
  | cons op ops ih =>
    simp only [stores, foldE] at h
    split at h
    · cases h
    · rename_i mid first
      exact (ih h).trans (store_effect hc first).2.1

/-- Slices disjoint from the actual store sequence retain their entry bytes. -/
theorem stores_slice {c : InvCtx} {st out : InvState} {ops : List (Nat × Bytes)}
    (hc : c.cfg = .L) (h : stores c st ops = .ok out) (k n : Nat)
    (hd : ∀ op ∈ ops, k + n ≤ op.1 ∨ op.1 + op.2.length ≤ k) :
    slice out.buf k n = slice st.buf k n := by
  induction ops generalizing st with
  | nil => cases h; rfl
  | cons op ops ih =>
    simp only [stores, foldE] at h
    split at h
    · cases h
    · rename_i mid first
      exact (ih h (fun x hx => hd x (List.mem_cons_of_mem _ hx))).trans
        (store_slice hc first (hd op (List.mem_cons_self ..)))

/-- Initial field slices are derived from the serialized full record at its actual position. -/
theorem entry_slice (p : Profile) (ts : TxState) (f : Frame) (j : Nat) (ia : InstrAcct)
    (hj : j < (records .v1 p ts f).length)
    (record : (records .v1 p ts f)[j] = recordV1 ia.signer ia.writable
      (ts.key ia.txIdx) (ts.acct ia.txIdx) (rentEpochField p (ts.acct ia.txIdx)))
    (k n : Nat) (hb : k + n ≤ 88 + (ts.acct ia.txIdx).data.length) :
    slice (serialize .v1 p ts f) (recordOffset .v1 p ts f j + k) n =
      slice (recordV1 ia.signer ia.writable (ts.key ia.txIdx) (ts.acct ia.txIdx)
        (rentEpochField p (ts.acct ia.txIdx))) k n := by
  rw [slice_serialize_record hj (by rw [record, length_recordV1]; omega), record]

/-- The two payment balance stores expose exactly the encoded debit and credit. -/
theorem payment_balances {c : InvCtx} {encoded debited out : InvState}
    {vo ro debit credit : Nat} (hc : c.cfg = .L)
    (vd : storeRegion c encoded (MM_INPUT_START + (vo + 72)) (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (ro + 72)) (u64le credit) = .ok out)
    (separate : vo + 80 ≤ ro + 72) :
    slice out.buf (vo + 72) 8 = u64le debit ∧
      slice out.buf (ro + 72) 8 = u64le credit := by
  have v := store_effect hc vd
  have r := store_effect hc rc
  have vb : vo + 72 + (u64le debit).length ≤ encoded.buf.length := by
    rcases v.2.2 with nil | bound
    · have impossible := congrArg List.length nil
      simp [u64le] at impossible
    · exact bound
  have rb : ro + 72 + (u64le credit).length ≤ debited.buf.length := by
    rcases r.2.2 with nil | bound
    · have impossible := congrArg List.length nil
      simp [u64le] at impossible
    · exact bound
  refine ⟨?_, ?_⟩
  · rw [store_slice hc rc (Or.inl (by omega)), v.1]
    exact slice_writeAt_self vb
  · rw [r.1]
    exact slice_writeAt_self rb

/-- A store sequence whose byte footprints avoid a selected slice, including guard writes. -/
def Disjoint (ops : List (Nat × Bytes)) (k n : Nat) : Prop :=
  ∀ op ∈ ops, k + n ≤ op.1 ∨ op.1 + op.2.length ≤ k

private theorem disjoint_sub {ops : List (Nat × Bytes)} {k n a b : Nat}
    (h : Disjoint ops k n) (ha : k ≤ a) (hb : a + b ≤ k + n) : Disjoint ops a b := by
  intro op hop
  rcases h op hop with left | right
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- The nonduplicate serialized position observed by payment read-back. -/
def recordAt (p : Profile) (ts : TxState) (f : Frame) (j : Nat) (ia : InstrAcct) : SerAcct :=
  ⟨j, ia, .acct ia, recordOffset .v1 p ts f j, (ts.acct ia.txIdx).data.length⟩

private theorem entry_fields (p : Profile) (ts : TxState) (f : Frame) (j : Nat)
    (ia : InstrAcct) (hj : j < (records .v1 p ts f).length)
    (record : (records .v1 p ts f)[j] = recordV1 ia.signer ia.writable
      (ts.key ia.txIdx) (ts.acct ia.txIdx) (rentEpochField p (ts.acct ia.txIdx))) :
    let o := recordOffset .v1 p ts f j
    slice (serialize .v1 p ts f) (o + 40) 32 = (ts.acct ia.txIdx).owner.bytes ∧
    slice (serialize .v1 p ts f) (o + 72) 8 = u64le (ts.acct ia.txIdx).lamports ∧
    slice (serialize .v1 p ts f) (o + 80) 8 = u64le (ts.acct ia.txIdx).data.length ∧
    slice (serialize .v1 p ts f) (o + 88) (ts.acct ia.txIdx).data.length =
      (ts.acct ia.txIdx).data := by
  dsimp only
  rw [entry_slice p ts f j ia hj record 40 32 (by omega),
    entry_slice p ts f j ia hj record 72 8 (by omega),
    entry_slice p ts f j ia hj record 80 8 (by omega),
    entry_slice p ts f j ia hj record 88 (ts.acct ia.txIdx).data.length (by omega)]
  exact (recordV1_fields _ _ _ _ _).2.2

private theorem vals_of_fields (p : Profile) (ts : TxState) (f : Frame)
    (j : Nat) (ia : InstrAcct) (buf data : Bytes) (balance : Nat)
    (bl : balance < 256^8) (dl : (ts.acct ia.txIdx).data.length < 256^8)
    (owner : slice buf (recordOffset .v1 p ts f j + 40) 32 = (ts.acct ia.txIdx).owner.bytes)
    (lam : slice buf (recordOffset .v1 p ts f j + 72) 8 = u64le balance)
    (len : slice buf (recordOffset .v1 p ts f j + 80) 8 =
      u64le (ts.acct ia.txIdx).data.length)
    (bytes : slice buf (recordOffset .v1 p ts f j + 88) (ts.acct ia.txIdx).data.length =
      data) :
    bufVals .v1 buf (recordAt p ts f j ia) =
      ⟨balance, (ts.acct ia.txIdx).data.length, data, (ts.acct ia.txIdx).owner⟩ := by
  simp only [bufVals, recordAt, Abi.lenOff, Abi.lamportsOff, Abi.dataOff, Abi.ownerOff,
    len, lam, owner, u64le, leNat_leBytes_of_lt bl, leNat_leBytes_of_lt dl,
    bytes, Pubkey.ofBytes_bytes]

private theorem balances_slice {c : InvCtx} {encoded debited out : InvState}
    {vo ro debit credit k n : Nat} (hc : c.cfg = .L)
    (vd : storeRegion c encoded (MM_INPUT_START + (vo + 72)) (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (ro + 72)) (u64le credit) = .ok out)
    (v : k + n ≤ vo + 72 ∨ vo + 80 ≤ k)
    (r : k + n ≤ ro + 72 ∨ ro + 80 ≤ k) :
    slice out.buf k n = slice encoded.buf k n := by
  rw [store_slice hc rc (by simpa only [u64le, length_leBytes] using r),
    store_slice hc vd (by simpa only [u64le, length_leBytes] using v)]

/-- For an ABI v1 vault record in memory mode L, width-bounded ordered balance stores after encoding
and header-disjoint prefix writes yield the specified vault balance and data with its original owner
and length. -/
theorem vault_vals (p : Profile) (ts : TxState) (f : Frame) (j : Nat) (ia : InstrAcct)
    (hj : j < (records .v1 p ts f).length)
    (record : (records .v1 p ts f)[j] = recordV1 ia.signer ia.writable
      (ts.key ia.txIdx) (ts.acct ia.txIdx) (rentEpochField p (ts.acct ia.txIdx)))
    {c : InvCtx} {st encoded debited out : InvState} {ops : List (Nat × Bytes)}
    {ro debit credit : Nat} (data : Bytes)
    (hc : c.cfg = .L) (initial : st.buf = serialize .v1 p ts f)
    (run : stores c st ops = .ok encoded)
    (header : Disjoint ops (recordOffset .v1 p ts f j + 40) 48)
    (encode : slice encoded.buf (recordOffset .v1 p ts f j + 88)
      (ts.acct ia.txIdx).data.length = data)
    (vd : storeRegion c encoded (MM_INPUT_START + (recordOffset .v1 p ts f j + 72))
      (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (ro + 72)) (u64le credit) = .ok out)
    (order : recordOffset .v1 p ts f j + 88 + (ts.acct ia.txIdx).data.length ≤ ro)
    (bl : debit < 256^8) (dl : (ts.acct ia.txIdx).data.length < 256^8) :
    bufVals .v1 out.buf (recordAt p ts f j ia) =
      ⟨debit, (ts.acct ia.txIdx).data.length, data, (ts.acct ia.txIdx).owner⟩ := by
  have fields := entry_fields p ts f j ia hj record
  apply vals_of_fields p ts f j ia out.buf data debit bl dl
  · rw [balances_slice hc vd rc (Or.inl (by omega)) (Or.inl (by omega)),
      stores_slice hc run _ _ (disjoint_sub header (by omega) (by omega)), initial]
    exact fields.1
  · exact (payment_balances hc vd rc (by omega)).1
  · rw [balances_slice hc vd rc (Or.inr (by omega)) (Or.inl (by omega)),
      stores_slice hc run _ _ (disjoint_sub header (by omega) (by omega)), initial]
    exact fields.2.2.1
  · rw [balances_slice hc vd rc (Or.inr (by omega)) (Or.inl (by omega))]
    exact encode

/-- For an ABI v1 recipient record in memory mode L, width-bounded ordered balance stores after
prefix writes disjoint from its owner-through-data span yield the credited balance while preserving
owner, length, and data. -/
theorem recipient_vals (p : Profile) (ts : TxState) (f : Frame) (j : Nat) (ia : InstrAcct)
    (hj : j < (records .v1 p ts f).length)
    (record : (records .v1 p ts f)[j] = recordV1 ia.signer ia.writable
      (ts.key ia.txIdx) (ts.acct ia.txIdx) (rentEpochField p (ts.acct ia.txIdx)))
    {c : InvCtx} {st encoded debited out : InvState} {ops : List (Nat × Bytes)}
    {vo debit credit : Nat} (hc : c.cfg = .L)
    (initial : st.buf = serialize .v1 p ts f) (run : stores c st ops = .ok encoded)
    (footprint : Disjoint ops (recordOffset .v1 p ts f j + 40)
      (48 + (ts.acct ia.txIdx).data.length))
    (vd : storeRegion c encoded (MM_INPUT_START + (vo + 72)) (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (recordOffset .v1 p ts f j + 72))
      (u64le credit) = .ok out)
    (order : vo + 80 ≤ recordOffset .v1 p ts f j)
    (bl : credit < 256^8) (dl : (ts.acct ia.txIdx).data.length < 256^8) :
    bufVals .v1 out.buf (recordAt p ts f j ia) =
      ⟨credit, (ts.acct ia.txIdx).data.length, (ts.acct ia.txIdx).data,
        (ts.acct ia.txIdx).owner⟩ := by
  have fields := entry_fields p ts f j ia hj record
  apply vals_of_fields p ts f j ia out.buf (ts.acct ia.txIdx).data credit bl dl
  · rw [balances_slice hc vd rc (Or.inr (by omega)) (Or.inl (by omega)),
      stores_slice hc run _ _ (disjoint_sub footprint (by omega) (by omega)), initial]
    exact fields.1
  · exact (payment_balances hc vd rc (by omega)).2
  · rw [balances_slice hc vd rc (Or.inr (by omega)) (Or.inr (by omega)),
      stores_slice hc run _ _ (disjoint_sub footprint (by omega) (by omega)), initial]
    exact fields.2.2.1
  · rw [balances_slice hc vd rc (Or.inr (by omega)) (Or.inr (by omega)),
      stores_slice hc run _ _ (disjoint_sub footprint (by omega) (by omega)), initial]
    exact fields.2.2.2

/-- An optional later record retains every loader value; no final-account premise is used. -/
theorem unchanged_vals (p : Profile) (ts : TxState) (f : Frame) (j : Nat) (ia : InstrAcct)
    (hj : j < (records .v1 p ts f).length)
    (record : (records .v1 p ts f)[j] = recordV1 ia.signer ia.writable
      (ts.key ia.txIdx) (ts.acct ia.txIdx) (rentEpochField p (ts.acct ia.txIdx)))
    {c : InvCtx} {st encoded debited out : InvState} {ops : List (Nat × Bytes)}
    {vo ro debit credit : Nat} (hc : c.cfg = .L)
    (initial : st.buf = serialize .v1 p ts f) (run : stores c st ops = .ok encoded)
    (footprint : Disjoint ops (recordOffset .v1 p ts f j + 40)
      (48 + (ts.acct ia.txIdx).data.length))
    (vd : storeRegion c encoded (MM_INPUT_START + (vo + 72)) (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (ro + 72)) (u64le credit) = .ok out)
    (vorder : vo + 80 ≤ recordOffset .v1 p ts f j)
    (rorder : ro + 80 ≤ recordOffset .v1 p ts f j)
    (bl : (ts.acct ia.txIdx).lamports < 256^8)
    (dl : (ts.acct ia.txIdx).data.length < 256^8) :
    bufVals .v1 out.buf (recordAt p ts f j ia) =
      ⟨(ts.acct ia.txIdx).lamports, (ts.acct ia.txIdx).data.length,
        (ts.acct ia.txIdx).data, (ts.acct ia.txIdx).owner⟩ := by
  have fields := entry_fields p ts f j ia hj record
  apply vals_of_fields p ts f j ia out.buf (ts.acct ia.txIdx).data
    (ts.acct ia.txIdx).lamports bl dl
  all_goals
    rw [balances_slice hc vd rc (Or.inr (by omega)) (Or.inr (by omega)),
      stores_slice hc run _ _ (disjoint_sub footprint (by omega) (by omega)), initial]
  · exact fields.1
  · exact fields.2.1
  · exact fields.2.2.1
  · exact fields.2.2.2

/-- The actual two-account layout supplies both distinct nonduplicate payment slots. -/
theorem layout_two (p : Profile) (ts : TxState) (f : Frame) (v r : InstrAcct)
    (ha : f.accounts = [v, r]) (hd : v.txIdx ≠ r.txIdx) :
    layout .v1 p ts f = [recordAt p ts f 0 v, recordAt p ts f 1 r] := by
  have hv : slotOf f 0 v = .acct v := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha]
  have hr : slotOf f 1 r = .acct r := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, hd]
  simp [layout, ha, recordAt, hv, hr]

/-- The actual two-account records retain their full serialized account identity. -/
theorem records_two (p : Profile) (ts : TxState) (f : Frame) (v r : InstrAcct)
    (ha : f.accounts = [v, r]) (hd : v.txIdx ≠ r.txIdx) :
    records .v1 p ts f = [slotRecord .v1 p ts (.acct v), slotRecord .v1 p ts (.acct r)] := by
  simp [records, slots, slotOf, Frame.firstIdx, List.findIdx?_cons, ha, hd]

/-- The actual three-account layout includes the unchanged nonduplicate receipt slot. -/
theorem layout_three (p : Profile) (ts : TxState) (f : Frame) (v r t : InstrAcct)
    (ha : f.accounts = [v, r, t]) (hd : (f.accounts.map InstrAcct.txIdx).Nodup) :
    layout .v1 p ts f =
      [recordAt p ts f 0 v, recordAt p ts f 1 r, recordAt p ts f 2 t] := by
  have pair : v.txIdx ≠ r.txIdx ∧ v.txIdx ≠ t.txIdx ∧ r.txIdx ≠ t.txIdx := by
    simpa [ha, and_assoc] using hd
  have hv : slotOf f 0 v = .acct v := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha]
  have hr : slotOf f 1 r = .acct r := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, pair.1]
  have ht : slotOf f 2 t = .acct t := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, pair.2.1, pair.2.2]
  simp [layout, ha, recordAt, hv, hr, ht]

/-- The three-account records correspond to the same entry table as the actual layout. -/
theorem records_three (p : Profile) (ts : TxState) (f : Frame) (v r t : InstrAcct)
    (ha : f.accounts = [v, r, t]) (hd : (f.accounts.map InstrAcct.txIdx).Nodup) :
    records .v1 p ts f = [slotRecord .v1 p ts (.acct v), slotRecord .v1 p ts (.acct r),
      slotRecord .v1 p ts (.acct t)] := by
  have pair : v.txIdx ≠ r.txIdx ∧ v.txIdx ≠ t.txIdx ∧ r.txIdx ≠ t.txIdx := by
    simpa [ha, and_assoc] using hd
  simp [records, slots, slotOf, Frame.firstIdx, List.findIdx?_cons, ha,
    pair.1, pair.2.1, pair.2.2]

/-- Loader observations selected by the paid vault, paid recipient, or unchanged account. -/
def expected (ts : TxState) (v r : Nat) (debit credit : Nat) (bytes : Bytes)
    (i : Nat) : BufVals :=
  if i = v then ⟨debit, (ts.acct i).data.length, bytes, (ts.acct i).owner⟩
  else if i = r then
    ⟨credit, (ts.acct i).data.length, (ts.acct i).data, (ts.acct i).owner⟩
  else ⟨(ts.acct i).lamports, (ts.acct i).data.length, (ts.acct i).data, (ts.acct i).owner⟩

/-- For distinct ABI v1 payment accounts in memory mode L with u64-bounded balances and lengths,
encoding and ordered balance stores respecting the stated disjoint regions yield the expected vault
and recipient loader values and preserve the optional receipt's owner, balance, length, and data. -/
theorem payment_records (p : Profile) (ts : TxState) (f : Frame)
    (v r : InstrAcct) (receipt : Option InstrAcct) (bytes : Bytes)
    (ha : f.accounts = v :: r :: receipt.toList)
    (hd : (f.accounts.map InstrAcct.txIdx).Nodup)
    (width : ∀ ia ∈ f.accounts,
      (ts.acct ia.txIdx).lamports < 256^8 ∧ (ts.acct ia.txIdx).data.length < 256^8)
    {c : InvCtx} {st encoded debited out : InvState} {ops : List (Nat × Bytes)}
    {debit credit : Nat} (hc : c.cfg = .L)
    (initial : st.buf = serialize .v1 p ts f) (run : stores c st ops = .ok encoded)
    (header : Disjoint ops (recordOffset .v1 p ts f 0 + 40) 48)
    (recipientFootprint : Disjoint ops (recordOffset .v1 p ts f 1 + 40)
      (48 + (ts.acct r.txIdx).data.length))
    (receiptFootprint : ∀ t, receipt = some t →
      Disjoint ops (recordOffset .v1 p ts f 2 + 40)
        (48 + (ts.acct t.txIdx).data.length))
    (encode : slice encoded.buf (recordOffset .v1 p ts f 0 + 88)
      (ts.acct v.txIdx).data.length = bytes)
    (vd : storeRegion c encoded (MM_INPUT_START + (recordOffset .v1 p ts f 0 + 72))
      (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (recordOffset .v1 p ts f 1 + 72))
      (u64le credit) = .ok out)
    (debitWidth : debit < 256^8) (creditWidth : credit < 256^8) :
    (∀ slot ∈ layout .v1 p ts f, ∀ ia, slot.slot = .acct ia →
      bufVals .v1 out.buf slot = expected ts v.txIdx r.txIdx debit credit bytes ia.txIdx) ∧
    (∃ slot ∈ layout .v1 p ts f, slot.slot = .acct v) ∧
    (∃ slot ∈ layout .v1 p ts f, slot.slot = .acct r) := by
  have vw := width v (by rw [ha]; simp)
  have rwid := width r (by rw [ha]; simp)
  cases receipt with
  | none =>
    have accounts : f.accounts = [v, r] := ha
    have separate : v.txIdx ≠ r.txIdx := by simpa [accounts] using hd
    have recs := records_two p ts f v r accounts separate
    have h0 : 0 < (records .v1 p ts f).length := by simp [records_length, accounts]
    have h1 : 1 < (records .v1 p ts f).length := by simp [records_length, accounts]
    have rec0 : (records .v1 p ts f)[0] = recordV1 v.signer v.writable
        (ts.key v.txIdx) (ts.acct v.txIdx) (rentEpochField p (ts.acct v.txIdx)) := by
      simp only [recs, List.getElem_cons_zero, slotRecord]
    have rec1 : (records .v1 p ts f)[1] = recordV1 r.signer r.writable
        (ts.key r.txIdx) (ts.acct r.txIdx) (rentEpochField p (ts.acct r.txIdx)) := by
      simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero, slotRecord]
    have order : recordOffset .v1 p ts f 0 + 88 + (ts.acct v.txIdx).data.length ≤
        recordOffset .v1 p ts f 1 := by
      simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil,
        List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons,
        slotRecord, length_recordV1]
      omega
    have vv := vault_vals p ts f 0 v h0 rec0 bytes hc initial run header encode vd rc
      order debitWidth vw.2
    have rv := recipient_vals p ts f 1 r h1 rec1 hc initial run recipientFootprint vd rc
      (by omega) creditWidth rwid.2
    rw [layout_two p ts f v r accounts separate]
    refine ⟨?_, ⟨recordAt p ts f 0 v, by simp, rfl⟩,
      ⟨recordAt p ts f 1 r, by simp, rfl⟩⟩
    intro slot member ia position
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with left | right
    · subst slot
      have eq : v = ia := Slot.acct.inj position
      subst ia
      simpa [expected] using vv
    · subst slot
      have eq : r = ia := Slot.acct.inj position
      subst ia
      simpa [expected, Ne.symm separate] using rv
  | some t =>
    have accounts : f.accounts = [v, r, t] := ha
    have pair : v.txIdx ≠ r.txIdx ∧ v.txIdx ≠ t.txIdx ∧ r.txIdx ≠ t.txIdx := by
      simpa [accounts, and_assoc] using hd
    have tw := width t (by rw [accounts]; simp)
    have recs := records_three p ts f v r t accounts hd
    have h0 : 0 < (records .v1 p ts f).length := by simp [records_length, accounts]
    have h1 : 1 < (records .v1 p ts f).length := by simp [records_length, accounts]
    have h2 : 2 < (records .v1 p ts f).length := by simp [records_length, accounts]
    have rec0 : (records .v1 p ts f)[0] = recordV1 v.signer v.writable
        (ts.key v.txIdx) (ts.acct v.txIdx) (rentEpochField p (ts.acct v.txIdx)) := by
      simp only [recs, List.getElem_cons_zero, slotRecord]
    have rec1 : (records .v1 p ts f)[1] = recordV1 r.signer r.writable
        (ts.key r.txIdx) (ts.acct r.txIdx) (rentEpochField p (ts.acct r.txIdx)) := by
      simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero, slotRecord]
    have rec2 : (records .v1 p ts f)[2] = recordV1 t.signer t.writable
        (ts.key t.txIdx) (ts.acct t.txIdx) (rentEpochField p (ts.acct t.txIdx)) := by
      simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero, slotRecord]
    have order : recordOffset .v1 p ts f 0 + 88 + (ts.acct v.txIdx).data.length ≤
        recordOffset .v1 p ts f 1 := by
      simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil,
        List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons,
        slotRecord, length_recordV1]
      omega
    have later : recordOffset .v1 p ts f 1 + 80 ≤ recordOffset .v1 p ts f 2 := by
      simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil,
        List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons,
        slotRecord, length_recordV1]
      omega
    have vv := vault_vals p ts f 0 v h0 rec0 bytes hc initial run header encode vd rc
      order debitWidth vw.2
    have rv := recipient_vals p ts f 1 r h1 rec1 hc initial run recipientFootprint vd rc
      (by omega) creditWidth rwid.2
    have tv := unchanged_vals p ts f 2 t h2 rec2 hc initial run (receiptFootprint t rfl)
      vd rc (by omega) later tw.1 tw.2
    rw [layout_three p ts f v r t accounts hd]
    refine ⟨?_, ⟨recordAt p ts f 0 v, by simp, rfl⟩,
      ⟨recordAt p ts f 1 r, by simp, rfl⟩⟩
    intro slot member ia position
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with left | middle | right
    · subst slot
      have eq : v = ia := Slot.acct.inj position
      subst ia
      simpa [expected] using vv
    · subst slot
      have eq : r = ia := Slot.acct.inj position
      subst ia
      simpa [expected, Ne.symm pair.1] using rv
    · subst slot
      have eq : t = ia := Slot.acct.inj position
      subst ia
      simpa [expected, Ne.symm pair.2.1, Ne.symm pair.2.2] using tv

/-- Four distinct role accounts each occupy their full ABI-v1 record. -/
theorem layout_four (p : Profile) (ts : TxState) (f : Frame) (v r t u : InstrAcct)
    (ha : f.accounts = [v, r, t, u]) (hd : (f.accounts.map InstrAcct.txIdx).Nodup) :
    layout .v1 p ts f = [recordAt p ts f 0 v, recordAt p ts f 1 r,
      recordAt p ts f 2 t, recordAt p ts f 3 u] := by
  have pair : v.txIdx ≠ r.txIdx ∧ v.txIdx ≠ t.txIdx ∧ v.txIdx ≠ u.txIdx ∧ r.txIdx ≠ t.txIdx ∧ r.txIdx ≠ u.txIdx ∧ t.txIdx ≠ u.txIdx := by
    simpa [ha, and_assoc] using hd
  have vr := pair.1
  have vt := pair.2.1
  have vu := pair.2.2.1
  have rt := pair.2.2.2.1
  have ru := pair.2.2.2.2.1
  have tu := pair.2.2.2.2.2
  have hv : slotOf f 0 v = .acct v := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha]
  have hr : slotOf f 1 r = .acct r := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, vr]
  have ht : slotOf f 2 t = .acct t := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, vt, rt]
  have hu : slotOf f 3 u = .acct u := by
    simp [slotOf, Frame.firstIdx, List.findIdx?_cons, ha, vu, ru, tu]
  simp [layout, ha, recordAt, hv, hr, ht, hu]

/-- Four role records preserve each distinct serialized account identity. -/
theorem records_four (p : Profile) (ts : TxState) (f : Frame) (v r t u : InstrAcct)
    (ha : f.accounts = [v, r, t, u]) (hd : (f.accounts.map InstrAcct.txIdx).Nodup) :
    records .v1 p ts f = [slotRecord .v1 p ts (.acct v), slotRecord .v1 p ts (.acct r),
      slotRecord .v1 p ts (.acct t), slotRecord .v1 p ts (.acct u)] := by
  have pair : v.txIdx ≠ r.txIdx ∧ v.txIdx ≠ t.txIdx ∧ v.txIdx ≠ u.txIdx ∧ r.txIdx ≠ t.txIdx ∧ r.txIdx ≠ u.txIdx ∧ t.txIdx ≠ u.txIdx := by
    simpa [ha, and_assoc] using hd
  have vr := pair.1
  have vt := pair.2.1
  have vu := pair.2.2.1
  have rt := pair.2.2.2.1
  have ru := pair.2.2.2.2.1
  have tu := pair.2.2.2.2.2
  simp [records, slots, slotOf, Frame.firstIdx, List.findIdx?_cons, ha,
    vr, vt, vu, rt, ru, tu]

/-- For a vault, recipient and up to two peers with pairwise-distinct indices, the copied ABI-v1
layout, width bounds and ordered store conditions fix each slot’s owner, lamports, logical length
and data. Both paid slots exist and every peer retains those fields, including a writable sponsor.
-/
theorem payment_records_roles (p : Profile) (ts : TxState) (f : Frame)
    (v r : InstrAcct) (tail : List InstrAcct) (bytes : Bytes)
    (ha : f.accounts = v :: r :: tail)
    (small : tail.length ≤ 2)
    (hd : (f.accounts.map InstrAcct.txIdx).Nodup)
    (width : ∀ ia ∈ f.accounts,
      (ts.acct ia.txIdx).lamports < 256^8 ∧ (ts.acct ia.txIdx).data.length < 256^8)
    {c : InvCtx} {st encoded debited out : InvState} {ops : List (Nat × Bytes)}
    {debit credit : Nat} (hc : c.cfg = .L)
    (initial : st.buf = serialize .v1 p ts f) (run : stores c st ops = .ok encoded)
    (header : Disjoint ops (recordOffset .v1 p ts f 0 + 40) 48)
    (recipientFootprint : Disjoint ops (recordOffset .v1 p ts f 1 + 40)
      (48 + (ts.acct r.txIdx).data.length))
    (peerFootprint : ∀ j a, tail[j]? = some a →
      Disjoint ops (recordOffset .v1 p ts f (2+j) + 40)
        (48 + (ts.acct a.txIdx).data.length))
    (encode : slice encoded.buf (recordOffset .v1 p ts f 0 + 88)
      (ts.acct v.txIdx).data.length = bytes)
    (vd : storeRegion c encoded (MM_INPUT_START + (recordOffset .v1 p ts f 0 + 72))
      (u64le debit) = .ok debited)
    (rc : storeRegion c debited (MM_INPUT_START + (recordOffset .v1 p ts f 1 + 72))
      (u64le credit) = .ok out)
    (debitWidth : debit < 256^8) (creditWidth : credit < 256^8) :
    (∀ slot ∈ layout .v1 p ts f, ∀ ia, slot.slot = .acct ia →
      bufVals .v1 out.buf slot = expected ts v.txIdx r.txIdx debit credit bytes ia.txIdx) ∧
    (∃ slot ∈ layout .v1 p ts f, slot.slot = .acct v) ∧
    (∃ slot ∈ layout .v1 p ts f, slot.slot = .acct r) := by
  have vw := width v (by rw [ha]; simp)
  have rwid := width r (by rw [ha]; simp)
  cases tail with
  | nil =>
    exact payment_records p ts f v r none bytes ha hd width hc initial run header
      recipientFootprint (by intro t h; cases h) encode vd rc debitWidth creditWidth
  | cons t tail =>
    cases tail with
    | nil =>
      exact payment_records p ts f v r (some t) bytes ha hd width hc initial run header
        recipientFootprint (by intro a h; cases h; exact peerFootprint 0 t rfl)
        encode vd rc debitWidth creditWidth
    | cons u tail =>
      have nil : tail = [] := by
        have bound : tail.length = 0 := by simp only [List.length_cons] at small; omega
        exact List.eq_nil_of_length_eq_zero bound
      subst tail
      have accounts : f.accounts = [v, r, t, u] := ha
      have pair : v.txIdx ≠ r.txIdx ∧ v.txIdx ≠ t.txIdx ∧ v.txIdx ≠ u.txIdx ∧ r.txIdx ≠ t.txIdx ∧ r.txIdx ≠ u.txIdx ∧ t.txIdx ≠ u.txIdx := by
        simpa [accounts, and_assoc] using hd
      have vr := pair.1
      have vt := pair.2.1
      have vu := pair.2.2.1
      have rt := pair.2.2.2.1
      have ru := pair.2.2.2.2.1
      have tw := width t (by rw [accounts]; simp)
      have uw := width u (by rw [accounts]; simp)
      have recs := records_four p ts f v r t u accounts hd
      have h0 : 0 < (records .v1 p ts f).length := by simp [records_length, accounts]
      have h1 : 1 < (records .v1 p ts f).length := by simp [records_length, accounts]
      have h2 : 2 < (records .v1 p ts f).length := by simp [records_length, accounts]
      have h3 : 3 < (records .v1 p ts f).length := by simp [records_length, accounts]
      have rec0 : (records .v1 p ts f)[0] = recordV1 v.signer v.writable
          (ts.key v.txIdx) (ts.acct v.txIdx) (rentEpochField p (ts.acct v.txIdx)) := by
        simp only [recs, List.getElem_cons_zero, slotRecord]
      have rec1 : (records .v1 p ts f)[1] = recordV1 r.signer r.writable
          (ts.key r.txIdx) (ts.acct r.txIdx) (rentEpochField p (ts.acct r.txIdx)) := by
        simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero, slotRecord]
      have rec2 : (records .v1 p ts f)[2] = recordV1 t.signer t.writable
          (ts.key t.txIdx) (ts.acct t.txIdx) (rentEpochField p (ts.acct t.txIdx)) := by
        simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero, slotRecord]
      have rec3 : (records .v1 p ts f)[3] = recordV1 u.signer u.writable
          (ts.key u.txIdx) (ts.acct u.txIdx) (rentEpochField p (ts.acct u.txIdx)) := by
        simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero, slotRecord]
      have order : recordOffset .v1 p ts f 0 + 88 + (ts.acct v.txIdx).data.length ≤
          recordOffset .v1 p ts f 1 := by
        simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil,
          List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons,
          slotRecord, length_recordV1]
        omega
      have later : recordOffset .v1 p ts f 1 + 80 ≤ recordOffset .v1 p ts f 2 := by
        simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil,
          List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons,
          slotRecord, length_recordV1]
        omega
      have last : recordOffset .v1 p ts f 2 + 80 ≤ recordOffset .v1 p ts f 3 := by
        simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil,
          List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons,
          slotRecord, length_recordV1]
        omega
      have vv := vault_vals p ts f 0 v h0 rec0 bytes hc initial run header encode vd rc
        order debitWidth vw.2
      have rv := recipient_vals p ts f 1 r h1 rec1 hc initial run recipientFootprint vd rc
        (by omega) creditWidth rwid.2
      have tv := unchanged_vals p ts f 2 t h2 rec2 hc initial run (peerFootprint 0 t rfl)
        vd rc (by omega) later tw.1 tw.2
      have uv := unchanged_vals p ts f 3 u h3 rec3 hc initial run (peerFootprint 1 u rfl)
        vd rc (by omega) (by omega) uw.1 uw.2
      rw [layout_four p ts f v r t u accounts hd]
      refine ⟨?_, ⟨recordAt p ts f 0 v, by simp, rfl⟩,
        ⟨recordAt p ts f 1 r, by simp, rfl⟩⟩
      intro slot member ia position
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with left | middle | right | lastSlot
      · subst slot
        have eq : v = ia := Slot.acct.inj position
        subst ia
        simpa [expected] using vv
      · subst slot
        have eq : r = ia := Slot.acct.inj position
        subst ia
        simpa [expected, Ne.symm vr] using rv
      · subst slot
        have eq : t = ia := Slot.acct.inj position
        subst ia
        simpa [expected, Ne.symm vt, Ne.symm rt] using tv
      · subst slot
        have eq : u = ia := Slot.acct.inj position
        subst ia
        simpa [expected, Ne.symm vu, Ne.symm ru] using uv

end Basalt.RuntimeBridge.PaymentBuffer
