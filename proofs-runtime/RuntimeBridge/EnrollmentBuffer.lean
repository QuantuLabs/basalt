/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.PaymentTrace
import RuntimeBridge.InitCpi
import Basalt.EntryCorrespondence

/-! # Enrollment in the caller's copied account buffer

The serialized position stays fixed when System Allocate grows the vault. The CPI account-info
length and the loader length word refer to the current data within that original reservation.
The final five stores follow the initialization block in `program/src/entry.rs`.
-/

open Solanalib.Runtime Aeneas.Std

namespace Basalt.RuntimeBridge.EnrollmentBuffer

/-- The four ABI-v1 fields shared by the loader and the in-region CPI account view. -/
structure Fields (buf : Bytes) (o : Nat) (a : Account) : Prop where
  owner : slice buf (o + 40) 32 = a.owner.bytes
  lamports : slice buf (o + 72) 8 = u64le a.lamports
  length : slice buf (o + 80) 8 = u64le a.data.length
  data : slice buf (o + 88) a.data.length = a.data

/-- Serialization supplies the fields of each full record at its original offset. -/
theorem serialized_fields (p : Profile) (ts : TxState) (f : Frame) (j : Nat) (ia : InstrAcct)
    (hj : j < (records .v1 p ts f).length)
    (record : (records .v1 p ts f)[j] = slotRecord .v1 p ts (.acct ia)) :
    Fields (serialize .v1 p ts f) (recordOffset .v1 p ts f j) (ts.acct ia.txIdx) := by
  obtain ⟨_, _, owner, lam, len, data⟩ :=
    recordV1_fields ia.signer ia.writable (ts.key ia.txIdx) (ts.acct ia.txIdx)
      (rentEpochField p (ts.acct ia.txIdx))
  constructor
  all_goals rw [PaymentBuffer.entry_slice p ts f j ia hj record _ _ (by omega)]
  exacts [owner, lam, len, data]

/-- Loader decoding of a width-bounded record uses the current length at the original position. -/
theorem Fields.loader {b : Bytes} {s : SerAcct} {a : Account} (h : Fields b s.offset a)
    (lam : a.lamports < 256^8) (len : a.data.length < 256^8) :
    bufVals .v1 b s = ⟨a.lamports, a.data.length, a.data, a.owner⟩ := by
  simp only [bufVals, Abi.lenOff, Abi.lamportsOff, Abi.dataOff, Abi.ownerOff, h.length,
    h.lamports, h.owner, u64le, leNat_leBytes_of_lt lam, leNat_leBytes_of_lt len,
    h.data, Pubkey.ofBytes_bytes]

/-- In-region account infos read the same fields, with the live SDK length. -/
theorem Fields.caller {c : InvCtx} {st : InvState} {x : Translated} {a : Account}
    (h : Fields st.buf x.ser.offset a) (abi : c.abi = .v1) (region : x.inRegion = true)
    (len : x.info.dataLen = a.data.length) (lam : a.lamports < 256^8) :
    callerView c st x = (a.lamports, a.owner, a.data.length, a.data) := by
  simp only [callerView, region, ↓reduceIte, abi, InvCtx.dataStart, Abi.lamportsOff, Abi.ownerOff,
    Abi.dataOff, h.lamports, h.owner, u64le, leNat_leBytes_of_lt lam, Pubkey.ofBytes_bytes,
    len, h.data]

/-- The changed bytes lie in one bounded interval of the original buffer. -/
structure Overwrite (before after : Bytes) (start size : Nat) : Prop where
  length : after.length = before.length
  outside : ∀ k n, k + n ≤ start ∨ start + size ≤ k → slice after k n = slice before k n

/-- One write preserves the buffer length and every disjoint slice. -/
private theorem overwrite {buf bs : Bytes} {o : Nat} (fits : o + bs.length ≤ buf.length) :
    Overwrite buf (writeAt buf o bs) o bs.length := by
  refine ⟨length_writeAt fits, ?_⟩
  intro k n sep
  exact sep.elim (slice_writeAt_left fits) (slice_writeAt_right fits)

/-- A containing interval includes the footprint of both writes. -/
private theorem combine {a b d : Bytes} {o n p m k z : Nat}
    (x : Overwrite a b o n) (y : Overwrite b d p m)
    (x0 : k ≤ o) (x1 : o + n ≤ k + z) (y0 : k ≤ p) (y1 : p + m ≤ k + z) :
    Overwrite a d k z := by
  refine ⟨y.length.trans x.length, ?_⟩
  intro t l sep
  exact (y.outside t l (by rcases sep with h | h <;> omega)).trans
    (x.outside t l (by rcases sep with h | h <;> omega))

/-- The copied fields of a disjoint account retain all their bytes. -/
theorem Fields.disjoint {b d : Bytes} {p n o : Nat} {a : Account}
    (h : Fields b o a) (change : Overwrite b d p n)
    (apart : o + 88 + a.data.length ≤ p ∨ p + n ≤ o + 40) : Fields d o a := by
  constructor
  all_goals rw [change.outside _ _ (by rcases apart with h | h <;> omega)]
  exacts [h.owner, h.lamports, h.length, h.data]

/-- The successful grow-or-same-length branch of the runtime's in-region copy-back. -/
def refreshed (buf : Bytes) (o previous : Nat) (a : Account) : Bytes :=
  let balance := writeAt buf (o + 72) (u64le a.lamports)
  let owned := writeAt balance (o + 40) a.owner.bytes
  let sized := if previous = a.data.length then owned
    else writeAt owned (o + 80) (u64le a.data.length)
  writeAt sized (o + 88) a.data

/-- The actual copy-back returns the current length and overwrites at the original slot. -/
theorem caller_refresh {p : Profile} {c : InvCtx} {st out : InvState} {x : Translated} {n : Nat}
    (abi : c.abi = .v1) (copied : c.cfg = .L) (region : x.inRegion = true)
    (growth : x.info.dataLen ≤ (st.ts.acct x.t).data.length)
    (ok : updateCallerOne p c st x = .ok (out, n)) :
    n = (st.ts.acct x.t).data.length ∧ out = {st with
      buf := refreshed st.buf x.ser.offset x.info.dataLen (st.ts.acct x.t)} := by
  unfold updateCallerOne at ok
  dsimp only at ok
  split at ok
  · contradiction
  · simp only [region, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      copied, InvCtx.dataStart, abi, Abi.dataOff, Abi.lamportsOff, Abi.lenOff, Abi.ownerOff,
      Nat.not_lt.mpr growth, decide_false, Bool.false_and] at ok
    by_cases same : x.info.dataLen = (st.ts.acct x.t).data.length
    all_goals simp [same, refreshed] at ok ⊢
    all_goals obtain ⟨rfl, rfl⟩ := ok; exact ⟨rfl, rfl⟩

/-- Copy-back establishes all four live fields, leaving the rest of the caller buffer intact. -/
theorem refreshed_fields (b : Bytes) (o prev : Nat) (a : Account)
    (old : slice b (o + 80) 8 = u64le prev) (room : o + 88 + a.data.length ≤ b.length) :
    let d := refreshed b o prev a
    Fields d o a ∧ Overwrite b d (o + 40) (48 + a.data.length) := by
  let b1 := writeAt b (o + 72) (u64le a.lamports)
  let b2 := writeAt b1 (o + 40) a.owner.bytes
  let b3 := if prev = a.data.length then b2 else writeAt b2 (o + 80) (u64le a.data.length)
  have size (v : Nat) : (u64le v).length = 8 := length_leBytes ..
  have fit1 : o + 72 + (u64le a.lamports).length ≤ b.length := by rw [size]; omega
  have p1 : Overwrite b b1 (o + 72) 8 := size _ ▸ overwrite fit1
  have fit2 : o + 40 + a.owner.bytes.length ≤ b1.length := by
    rw [p1.length, a.owner.length_eq]; omega
  have p2 : Overwrite b1 b2 (o + 40) 32 := a.owner.length_eq ▸ overwrite fit2
  have fit3 : o + 80 + (u64le a.data.length).length ≤ b2.length := by
    rw [p2.length, p1.length, size]; omega
  have p3 : Overwrite b2 b3 (o + 80) 8 := by
    by_cases equal : prev = a.data.length
    · simpa only [b3, equal, ↓reduceIte] using
        (show Overwrite b2 b2 (o + 80) 8 from ⟨rfl, fun _ _ _ => rfl⟩)
    · simpa only [b3, equal, ↓reduceIte, ← size a.data.length] using overwrite fit3
  have word : slice b3 (o + 80) 8 = u64le a.data.length := by
    by_cases equal : prev = a.data.length
    · rw [show b3 = b2 from ite_eq_left equal, p2.outside _ _ (Or.inr (by omega)),
        p1.outside _ _ (Or.inr (by omega)), old, equal]
    · rw [show b3 = _ from ite_eq_right equal, ← size a.data.length]
      exact slice_writeAt_self fit3
  have fit4 : o + 88 + a.data.length ≤ b3.length := by
    rw [p3.length, p2.length, p1.length]; exact room
  have p4 := overwrite fit4
  change Fields (writeAt b3 (o + 88) a.data) o a ∧ _
  refine ⟨⟨?_, ?_, ?_, slice_writeAt_self fit4⟩, ?_⟩
  · rw [p4.outside _ _ (Or.inl (by omega)), p3.outside _ _ (Or.inl (by omega)),
      ← a.owner.length_eq]
    exact slice_writeAt_self fit2
  · rw [p4.outside _ _ (Or.inl (by omega)), p3.outside _ _ (Or.inl (by omega)),
      p2.outside _ _ (Or.inr (by omega)), ← size a.lamports]
    exact slice_writeAt_self fit1
  · exact (p4.outside _ _ (Or.inl (by omega))).trans word
  · have header : Overwrite b b2 (o + 40) 40 := combine p1 p2 (by omega) (by omega)
        (by omega) (by omega)
    have sized : Overwrite b b3 (o + 40) 48 := combine header p3 (by omega) (by omega)
        (by omega) (by omega)
    exact combine sized p4 (by omega) (by omega) (by omega) (by omega)


/-- Copying existing logical bytes can mark an owned account touched while retaining its table. -/
private theorem data_table {ts out : TxState} {sc : SetterCtx}
    (valid : sc.txIdx < ts.accts.length)
    (ok : dataStepL ts sc (ts.acct sc.txIdx).data (ts.acct sc.txIdx).data.length = .ok out) :
    out.accts = ts.accts := by
  cases test : canDataBeResized ts sc (ts.acct sc.txIdx).data.length with
  | error e =>
    simp only [dataStepL, test, ↓reduceIte, Except.ok.injEq] at ok
    subst out; rfl
  | ok u =>
    cases u
    simp only [dataStepL, test, setDataFromSlice, valid, ↓reduceIte, Except.ok.injEq] at ok
    subst out
    exact list_set_getD_self ts.accts sc.txIdx default

/-- Synchronized fields make a successful copy-in preserve the buffer, keys and account table. -/
theorem callee_fields {p : Profile} {c : InvCtx} {st out : InvState} {x : Translated}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (live : x.info.dataLen = (st.ts.acct x.t).data.length)
    (fields : Fields st.buf x.ser.offset (st.ts.acct x.t))
    (lam : (st.ts.acct x.t).lamports < 256^8) (valid : x.t < st.ts.accts.length)
    (ok : updateCalleeOne p c st x = .ok out) :
    out.buf = st.buf ∧ out.ts.accts = st.ts.accts ∧ out.ts.keys = st.ts.keys := by
  have keys := (Changes.of_updateCalleeOne ok).keys
  let sc : SetterCtx := ⟨st.ts.key c.frame.programIdx, x.t, x.callerWritable, p.release⟩
  have view := fields.caller abi region live lam
  unfold updateCalleeOne at ok
  rw [view] at ok
  simp only [lamportStep, cfg, ↓reduceIte] at ok
  cases step : dataStepL st.ts sc (st.ts.acct x.t).data (st.ts.acct x.t).data.length with
  | error e =>
    simp only [sc] at step
    rw [step] at ok
    contradiction
  | ok ts =>
    have same := data_table valid step
    have unchanged : (ts.acct x.t).owner = (st.ts.acct x.t).owner := by
      simp only [TxState.acct, same]
    simp only [sc] at step
    simp only [step, ownerStep, unchanged, ↓reduceIte, Except.ok.injEq] at ok
    subst out
    exact ⟨rfl, same, keys⟩

/-- Adjacent in-bounds writes replace the concatenation of their byte strings. -/
private theorem adjacent (buf xs ys : Bytes) (off : Nat) (room : off ≤ buf.length) :
    writeAt (writeAt buf off xs) (off + xs.length) ys = writeAt buf off (xs ++ ys) := by
  have front : (buf.take off ++ xs).length = off + xs.length := by
    simp [List.length_take, room]
  simp only [writeAt, List.take_left' front, List.length_append]
  rw [← List.drop_drop (i := ys.length) (j := off + xs.length), List.drop_left' front,
    List.drop_drop, List.append_assoc, Nat.add_assoc]
  simp only [List.append_assoc]

/-- Consecutive normalized VM stores for a sequence of source slices. -/
def chunks (start : Nat) : List Bytes → List (Nat × Bytes)
  | [] => []
  | bs :: rest => (start, bs) :: chunks (start + bs.length) rest

/-- In copied memory a successful consecutive sequence replaces exactly its concatenated bytes. -/
theorem stores_chunks {c : InvCtx} {st out : InvState} (cfg : c.cfg = .L)
    (off : Nat) (parts : List Bytes) (room : off + parts.flatten.length ≤ st.buf.length)
    (ok : PaymentBuffer.stores c st (chunks off parts) = .ok out) :
    out.buf = writeAt st.buf off parts.flatten := by
  induction parts generalizing st off with
  | nil => cases ok; simp [writeAt]
  | cons bs rest ih =>
    simp only [List.flatten_cons, List.length_append] at room
    have fits : off + bs.length ≤ st.buf.length := by omega
    simp only [PaymentBuffer.stores, chunks, foldE] at ok
    split at ok
    · contradiction
    · rename_i next step
      have buf : next.buf = writeAt st.buf off bs := by
        unfold storeRegion at step
        split at step
        · rename_i empty
          have nil := List.eq_nil_of_length_eq_zero empty
          subst bs
          cases step
          simp [writeAt]
        · split at step
          · contradiction
          · simp only [storeAt, cfg, Nat.add_sub_cancel_left, Except.ok.injEq] at step
            subst next
            rfl
      have hlen : next.buf.length = st.buf.length := by rw [buf]; exact length_writeAt fits
      rw [ih (off + bs.length) (by rw [hlen]; omega) ok, buf, List.flatten_cons]
      exact adjacent _ _ _ _ (by omega)

/-- The five fragments of the extracted initialization write, in source order. -/
def enrollment (domain key : Shell.Addr) (bump : U8) : List Bytes :=
  [Slh.bytes basalt_core.MAGIC.val, (pubkey domain).bytes, (pubkey key).bytes,
    List.replicate 8 0, [UInt8.ofBitVec bump.bv]]

/-- The five consecutive stores install all 81 extracted bytes and preserve all disjoint slices. -/
theorem enrollment_stores {c : InvCtx} {st out : InvState} {s : SerAcct} {a : Account}
    (domain key : Shell.Addr) (bump : U8) (cfg : c.cfg = .L)
    (before : Fields st.buf s.offset a) (size : a.data.length = 81)
    (room : s.offset + 88 + 81 ≤ st.buf.length)
    (ok : PaymentBuffer.stores c st (chunks (s.offset + 88) (enrollment domain key bump)) =
      .ok out) :
    let data := Slh.bytes (Shell.initialData domain key bump).val
    Fields out.buf s.offset {a with data} ∧ Overwrite st.buf out.buf (s.offset + 88) 81 ∧
      out.ts = st.ts := by
  let data := Slh.bytes (Shell.initialData domain key bump).val
  have bytes : (enrollment domain key bump).flatten = data := by
    simp [enrollment, data, Shell.initialData, pubkey, Slh.bytes, List.append_assoc]
  have len : data.length = 81 := by
    simpa [data, Slh.bytes, Slice.length] using Shell.initialData_length domain key bump
  have fits : s.offset + 88 + data.length ≤ st.buf.length := len ▸ room
  have effect := stores_chunks cfg _ _ (by rwa [bytes]) ok
  rw [bytes] at effect
  have changed : Overwrite st.buf out.buf (s.offset + 88) 81 := by
    rw [effect, ← len]; exact overwrite fits
  refine ⟨⟨?_, ?_, ?_, ?_⟩, changed, payment_stores_state cfg ok⟩
  · exact (changed.outside _ _ (Or.inl (by omega))).trans before.owner
  · exact (changed.outside _ _ (Or.inl (by omega))).trans before.lamports
  · exact (changed.outside _ _ (Or.inl (by omega))).trans
      (before.length.trans (congrArg u64le (size.trans len.symm)))
  · change slice out.buf (s.offset + 88) data.length = data
    rw [effect]; exact slice_writeAt_self fits


/-- Metadata of a writable CPI account-info translated to its caller's original ABI-v1 slot.
The SDK provides the length it reads from the current caller buffer. -/
structure Info (buf : Bytes) (s : SerAcct) (x : Translated) : Prop where
  index : x.t = s.ia.txIdx
  slot : x.ser = s
  region : x.inRegion = true
  writable : x.calleeWritable = true
  live : x.info.dataLen = leNat (slice buf (s.offset + 80) 8)

/-- An info reads the new length word on each call even when the entry length was zero. -/
theorem Info.live_length {b : Bytes} {s : SerAcct} {x : Translated} {a : Account}
    (info : Info b s x) (h : Fields b s.offset a) (width : a.data.length < 256^8) :
    x.info.dataLen = a.data.length := by
  rw [info.live, h.length]
  exact leNat_leBytes_of_lt width

/-- All in-region copy-ins read the original account table when every supplied SDK view agrees. -/
theorem callee_table {p : Profile} {c : InvCtx} {st out : InvState} {xs : List Translated}
    (abi : c.abi = .v1) (cfg : c.cfg = .L)
    (views : ∀ x ∈ xs, x.inRegion = true ∧ x.info.dataLen = (st.ts.acct x.t).data.length ∧
      Fields st.buf x.ser.offset (st.ts.acct x.t) ∧ (st.ts.acct x.t).lamports < 256^8 ∧
      x.t < st.ts.accts.length)
    (run : updateCallee p c st xs = .ok out) :
    out.buf = st.buf ∧ out.ts.accts = st.ts.accts ∧ out.ts.keys = st.ts.keys := by
  induction xs generalizing st with
  | nil => cases run; exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    simp only [updateCallee] at run
    split at run
    · contradiction
    · rename_i mid first
      obtain ⟨reg, len, fields, balance, index⟩ := views x (List.mem_cons_self ..)
      obtain ⟨buf, accts, keys⟩ := callee_fields abi cfg reg len fields balance index first
      have tail := ih (st := mid) (fun y hy => by
        simpa only [TxState.acct, buf, accts] using views y (List.mem_cons_of_mem _ hy)) run
      exact ⟨tail.1.trans buf, tail.2.1.trans accts, tail.2.2.trans keys⟩

/-- Copying one writable account back produces the new fields and its returned SDK length. -/
theorem copyback_fields {p : Profile} {c : InvCtx} {st out : InvState} {x : Translated}
    {old : Account} {n : Nat}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (live : x.info.dataLen = old.data.length) (fields : Fields st.buf x.ser.offset old)
    (grow : old.data.length ≤ (st.ts.acct x.t).data.length)
    (room : x.ser.offset + 88 + (st.ts.acct x.t).data.length ≤ st.buf.length)
    (copy : updateCallerOne p c st x = .ok (out, n)) :
    Fields out.buf x.ser.offset (st.ts.acct x.t) ∧
      Overwrite st.buf out.buf (x.ser.offset + 40) (48 + (st.ts.acct x.t).data.length) ∧
      n = (st.ts.acct x.t).data.length ∧ out.ts = st.ts := by
  obtain ⟨result, change⟩ := caller_refresh abi cfg region (live ▸ grow) copy
  have images := refreshed_fields st.buf x.ser.offset x.info.dataLen (st.ts.acct x.t)
    (live ▸ fields.length) room
  exact ⟨change ▸ images.1, change ▸ images.2, result, change ▸ rfl⟩

end Basalt.RuntimeBridge.EnrollmentBuffer
