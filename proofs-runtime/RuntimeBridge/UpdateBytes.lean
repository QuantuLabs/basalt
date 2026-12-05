/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentReadBack

/-! # In-place account data writes

A copied store inside the account data has the same effect on its local slice as on the
serialized buffer. The growing SDK branch also writes its length word, resize delta and zeros.
-/

open Solanalib.Runtime
open Basalt.RuntimeBridge.EnrollmentBuffer

namespace Basalt.RuntimeBridge.UpdateBytes

/-- Splits consecutive byte ranges at their shared boundary. -/
private theorem split_range (b : Bytes) (o i n : Nat) :
    slice b o (i+n) = slice b o i ++ slice b (o+i) n := by
  simp only [slice, List.take_add, List.drop_drop]

/-- A store inside a data slice performs the same relative overwrite in that slice. -/
theorem inside {b bs : Bytes} {o n i : Nat} (room : o+n ≤ b.length)
    (fit : i+bs.length ≤ n) :
    slice (writeAt b (o+i) bs) o n = writeAt (slice b o n) i bs := by
  have globalFit : o+i+bs.length ≤ b.length := by omega
  let tail := n - (i+bs.length)
  have size : n = i + bs.length + tail := by dsimp [tail]; omega
  have first : slice (writeAt b (o+i) bs) o i = slice b o i :=
    slice_writeAt_left globalFit (Nat.le_refl _)
  have second := slice_writeAt_self globalFit
  have last : slice (writeAt b (o+i) bs) (o+i+bs.length) tail =
      slice b (o+i+bs.length) tail := slice_writeAt_right globalFit (Nat.le_refl _)
  have head : (slice b o n).take i = slice b o i := by
    simp only [slice, List.take_take, Nat.min_eq_left (show i ≤ n by omega)]
  have suffix : (slice b o n).drop (i+bs.length) = slice b (o+i+bs.length) tail := by
    simp only [slice, List.drop_take, List.drop_drop, tail, Nat.add_assoc]
  calc
    _ = slice (writeAt b (o+i) bs) o i ++
        slice (writeAt b (o+i) bs) (o+i) bs.length ++
        slice (writeAt b (o+i) bs) (o+i+bs.length) tail := by
      conv_lhs => rw [size, split_range, split_range]
      simp only [List.append_assoc, Nat.add_assoc]
    _ = _ := by rw [first, second, last, writeAt, head, suffix]

/-- A single copied store has precisely the corresponding list overwrite and footprint. -/
private theorem one {c : InvCtx} {s d : InvState} (cfg : c.cfg = .L) (o : Nat) (bs : Bytes)
    (room : o+bs.length ≤ s.buf.length)
    (run : PaymentBuffer.stores c s [(o,bs)] = .ok d) :
    d.buf = writeAt s.buf o bs ∧ Overwrite s.buf d.buf o bs.length := by
  have eq := stores_chunks cfg o [bs] (by simpa using room) run
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at eq
  refine ⟨eq, PaymentBuffer.stores_length cfg run, ?_⟩
  intro k n sep
  rw [eq]
  exact sep.elim (slice_writeAt_left room) (slice_writeAt_right room)

/-- The copied views of two distinct accounts and the reservation for the account being edited. -/
structure Pair (buf : Bytes) (target peer cap : Nat) (a b : Account) : Prop where
  targetFields : Fields buf target a
  peerFields : Fields buf peer b
  room : target + 88 + cap ≤ buf.length
  separate : target + 88 + cap ≤ peer ∨ peer + 88 + b.data.length ≤ target
  fits : a.data.length ≤ cap

/-- Either SDK account borrow marker can change between data operations. -/
theorem Pair.marker {c : InvCtx} {s d : InvState} {t p cap : Nat} {a b : Account}
    (h : Pair s.buf t p cap a b) (cfg : c.cfg = .L) {o : Nat} {bs : Bytes}
    (marker : (o = t ∨ o = p) ∧ bs.length ≤ 1)
    (run : PaymentBuffer.stores c s [(o,bs)] = .ok d) : Pair d.buf t p cap a b := by
  have outside : Overwrite s.buf d.buf o bs.length :=
    ⟨PaymentBuffer.stores_length cfg run, fun k n sep =>
      PaymentBuffer.stores_slice cfg run k n (by
        intro op mem; obtain rfl := List.mem_singleton.mp mem; exact sep)⟩
  have apart := h.separate
  have fits := h.fits
  obtain ⟨whereAt, size⟩ := marker
  refine ⟨h.targetFields.disjoint outside ?_, h.peerFields.disjoint outside ?_,
    outside.length ▸ h.room, apart, fits⟩
  all_goals rcases whereAt with rfl | rfl <;> rcases apart with h | h <;> omega

/-- Consecutive normalized stores within the current data change precisely that subrange. -/
theorem Pair.patch {c : InvCtx} {s d : InvState} {t p cap : Nat} {a b : Account}
    (h : Pair s.buf t p cap a b) (cfg : c.cfg = .L) (i : Nat) (parts : List Bytes)
    (fit : i + parts.flatten.length ≤ a.data.length)
    (run : PaymentBuffer.stores c s (chunks (t+88+i) parts) = .ok d) :
    Pair d.buf t p cap {a with data := writeAt a.data i parts.flatten} b := by
  have room := h.room
  have fits := h.fits
  have globalFit : t+88+i+parts.flatten.length ≤ s.buf.length := by omega
  have eq := stores_chunks cfg _ _ globalFit run
  have fw : Overwrite s.buf d.buf (t+88+i) parts.flatten.length := by
    refine ⟨PaymentBuffer.stores_length cfg run, ?_⟩
    intro k n sep
    rw [eq]
    exact sep.elim (slice_writeAt_left globalFit) (slice_writeAt_right globalFit)
  have len := length_writeAt fit
  have apart := h.separate
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h.peerFields.disjoint fw (by rcases apart with h | h <;> omega),
    fw.length ▸ room, apart, len ▸ fits⟩
  · exact (fw.outside _ _ (Or.inl (by omega))).trans h.targetFields.owner
  · exact (fw.outside _ _ (Or.inl (by omega))).trans h.targetFields.lamports
  · exact (fw.outside _ _ (Or.inl (by omega))).trans
      (h.targetFields.length.trans (congrArg u64le len.symm))
  · change slice d.buf (t+88) (writeAt a.data i parts.flatten).length = _
    rw [len, eq, inside (by omega) fit, h.targetFields.data]

/-- The SDK's successful first growth changes its length, signed cumulative delta and new bytes
at the original ABI-v1 position. The serialized entry delta is zero. -/
def resize81 (t : Nat) : List (Nat × Bytes) :=
  [(t+80,u64le 121), (t+4,u32le 40), (t+88+81,List.replicate 40 0)]

/-- The loader initializes the four bytes read by the SDK as its signed resize delta to zero
in every full ABI-v1 entry, independently of account flags, data and rent epoch. -/
theorem initial_resize_delta (prof : Profile) (ts : TxState) (f : Frame) (j : Nat) (a : InstrAcct)
    (h : j < (records .v1 prof ts f).length)
    (rec : (records .v1 prof ts f)[j] = slotRecord .v1 prof ts (.acct a)) :
    slice (serialize .v1 prof ts f) (recordOffset .v1 prof ts f j + 4) 4 = u32le 0 := by
  rw [PaymentBuffer.entry_slice prof ts f j a h rec 4 4 (by omega)]
  unfold recordV1
  rw [slice_append_left (by simp [headerV1])]
  rfl

/-- Applying the three actual growth stores to an 81-byte view installs a 121-byte zero-extended
view, preserving the original 81 bytes, target owner and balance, and the peer’s loader fields. -/
theorem Pair.grow {c : InvCtx} {s d : InvState} {t p cap : Nat} {a b : Account}
    (h : Pair s.buf t p cap a b) (cfg : c.cfg = .L) (old : a.data.length = 81)
    (capacity : 121 ≤ cap) (run : PaymentBuffer.stores c s (resize81 t) = .ok d) :
    Pair d.buf t p cap {a with data := a.data ++ List.replicate 40 0} b := by
  let zeros : Bytes := List.replicate 40 0
  have lz : zeros.length = 40 := List.length_replicate ..
  have lu : (u64le 121).length = 8 := length_leBytes ..
  have ld : (u32le 40).length = 4 := length_leBytes ..
  have total : (a.data ++ zeros).length = 121 := by rw [List.length_append, old, lz]
  have room := h.room
  have apart := h.separate
  obtain ⟨s1, r1, tail⟩ := stores_append (xs := [(t+80,u64le 121)])
    (ys := [(t+4,u32le 40),(t+88+81,zeros)]) run
  obtain ⟨s2, r2, r3⟩ := stores_append (xs := [(t+4,u32le 40)])
    (ys := [(t+88+81,zeros)]) tail
  have f1 : t+80+(u64le 121).length ≤ s.buf.length := by omega
  obtain ⟨e1,w1⟩ := one cfg _ _ f1 r1
  have f2 : t+4+(u32le 40).length ≤ s1.buf.length := by rw [w1.length]; omega
  obtain ⟨_,w2⟩ := one cfg _ _ f2 r2
  have f3 : t+88+81+zeros.length ≤ s2.buf.length := by rw [w2.length,w1.length]; omega
  obtain ⟨e3,w3⟩ := one cfg _ _ f3 r3
  have oldData : slice d.buf (t+88) 81 = a.data := by
    rw [w3.outside _ _ (Or.inl (by omega)), w2.outside _ _ (Or.inr (by omega)),
      w1.outside _ _ (Or.inr (by omega)), ← old, h.targetFields.data]
  have newData : slice d.buf (t+88+81) 40 = zeros := by rw [e3, ← lz]; exact slice_writeAt_self f3
  have peer := ((h.peerFields.disjoint w1 (by rcases apart with h | h <;> omega)).disjoint w2
    (by rcases apart with h | h <;> omega)).disjoint w3 (by rcases apart with h | h <;> omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, peer, w3.length ▸ w2.length ▸ w1.length ▸ room,
    apart, total ▸ capacity⟩
  · rw [w3.outside _ _ (Or.inl (by omega)), w2.outside _ _ (Or.inr (by omega)),
      w1.outside _ _ (Or.inl (by omega))]; exact h.targetFields.owner
  · rw [w3.outside _ _ (Or.inl (by omega)), w2.outside _ _ (Or.inr (by omega)),
      w1.outside _ _ (Or.inl (by omega))]; exact h.targetFields.lamports
  · change slice d.buf (t+80) 8 = u64le (a.data ++ zeros).length
    rw [total, w3.outside _ _ (Or.inl (by omega)), w2.outside _ _ (Or.inr (by omega)),
      e1, ← lu]; exact slice_writeAt_self f1
  · change slice d.buf (t+88) (a.data ++ zeros).length = a.data ++ zeros
    rw [total, show 121 = 81+40 from rfl, split_range, oldData, newData]

/-- Copied input-region stores whose byte ranges fit can actually execute in sequence. -/
private theorem stores_possible {c : InvCtx} (cfg : c.cfg = .L) (s : InvState)
    (ops : List (Nat × Bytes)) (room : ∀ op ∈ ops, op.1 + op.2.length ≤ s.buf.length) :
    ∃ d, PaymentBuffer.stores c s ops = .ok d := by
  induction ops generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons op ops ih =>
    obtain ⟨off,bytes⟩ := op
    have fits := room (off,bytes) (List.mem_cons_self ..)
    have step : ∃ mid, storeRegion c s (MM_INPUT_START + off) bytes = .ok mid := by
      by_cases empty : bytes.length = 0
      · exact ⟨s,by simp [storeRegion,empty]⟩
      · have region : inRegion s (MM_INPUT_START + off) bytes.length = true := by
          simpa [inRegion] using fits
        exact ⟨{s with buf := writeAt s.buf off bytes},by simp [storeRegion,empty,
          region,storeAt,cfg]⟩
    obtain ⟨mid, step⟩ := step
    have single : PaymentBuffer.stores c s [(off,bytes)] = .ok mid := by
      simp [PaymentBuffer.stores,foldE,step]
    have len := PaymentBuffer.stores_length cfg single
    obtain ⟨d,tail⟩ := ih mid (fun item mem => len ▸ room item (List.mem_cons_of_mem _ mem))
    exact ⟨d,by simpa only [PaymentBuffer.stores,foldE,step] using tail⟩

/-- Every correctly reserved 81-byte pair admits all three SDK growth stores. The copied
result retains its original prefix and exposes the 121-byte logical data. -/
theorem Pair.resize_possible {c : InvCtx} {s : InvState} {t p cap : Nat} {a b : Account}
    (h : Pair s.buf t p cap a b) (cfg : c.cfg = .L) (old : a.data.length = 81)
    (capacity : 121 ≤ cap) : ∃ d, PaymentBuffer.stores c s (resize81 t) = .ok d ∧
      Pair d.buf t p cap {a with data := a.data ++ List.replicate 40 0} b := by
  have room := h.room
  obtain ⟨d,run⟩ := stores_possible cfg s (resize81 t) (by
    intro op mem
    simp only [resize81,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    all_goals simp only [u64le,u32le,length_leBytes,List.length_replicate]; omega)
  exact ⟨d,run,h.grow cfg old capacity run⟩


/-- A borrow marker outside both loader field spans preserves their complete images. -/
theorem Pair.marker_outside {c : InvCtx} {s d : InvState} {t p cap o : Nat}
    {a b : Account} {bs : Bytes} (h : Pair s.buf t p cap a b) (cfg : c.cfg = .L)
    (ta : o + bs.length ≤ t + 40 ∨ t + 88 + a.data.length ≤ o)
    (pa : o + bs.length ≤ p + 40 ∨ p + 88 + b.data.length ≤ o)
    (run : PaymentBuffer.stores c s [(o,bs)] = .ok d) : Pair d.buf t p cap a b := by
  have outside : Overwrite s.buf d.buf o bs.length :=
    ⟨PaymentBuffer.stores_length cfg run, fun k n sep =>
      PaymentBuffer.stores_slice cfg run k n (by
        intro op mem; obtain rfl := List.mem_singleton.mp mem; exact sep)⟩
  exact ⟨h.targetFields.disjoint outside ta.symm, h.peerFields.disjoint outside pa.symm,
    outside.length ▸ h.room,h.separate,h.fits⟩

end Basalt.RuntimeBridge.UpdateBytes
