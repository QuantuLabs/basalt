/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentBuffer

/-! # Copy-back after a callee shrinks or grows an account

The ABI-v1 loader keeps the original slot offset. Shortening clears the abandoned suffix and
updates the length word. All four live fields then describe the actual child account.
-/

open Solanalib.Runtime
open Basalt.RuntimeBridge.EnrollmentBuffer

namespace Basalt.RuntimeBridge.ExecuteCopyBack

/-- The five copied-buffer writes made when a callee shortens a translated in-region account. -/
private def shortened (b : Bytes) (o prev : Nat) (a : Account) : Bytes :=
  let balance := writeAt b (o+72) (u64le a.lamports)
  let owned := writeAt balance (o+40) a.owner.bytes
  let cleared := writeAt owned (o+88+a.data.length) (List.replicate (prev-a.data.length) 0)
  let sized := writeAt cleared (o+80) (u64le a.data.length)
  writeAt sized (o+88) a.data

/-- The shrinking path's final live fields, cleared bytes and total footprint all use the original
slot. -/
private theorem short_fields (b : Bytes) (o prev : Nat) (a : Account)
    (lt : a.data.length < prev) (room : o+88+prev ≤ b.length) :
    let d := shortened b o prev a
    Fields d o a ∧ slice d (o+88+a.data.length) (prev-a.data.length) =
      List.replicate (prev-a.data.length) 0 ∧ Overwrite b d (o+40) (48+prev) := by
  let b1 := writeAt b (o+72) (u64le a.lamports)
  let b2 := writeAt b1 (o+40) a.owner.bytes
  let zeros : Bytes := List.replicate (prev-a.data.length) 0
  let b3 := writeAt b2 (o+88+a.data.length) zeros
  let b4 := writeAt b3 (o+80) (u64le a.data.length)
  let b5 := writeAt b4 (o+88) a.data
  have l8 (v : Nat) : (u64le v).length = 8 := length_leBytes ..
  have lz : zeros.length = prev-a.data.length := List.length_replicate ..
  have f1 : o+72+(u64le a.lamports).length ≤ b.length := by rw [l8]; omega
  have c1 : Overwrite b b1 (o+72) 8 := l8 _ ▸ overwrite f1
  have f2 : o+40+a.owner.bytes.length ≤ b1.length := by rw [c1.length,a.owner.length_eq]; omega
  have c2 : Overwrite b1 b2 (o+40) 32 := a.owner.length_eq ▸ overwrite f2
  have f3 : o+88+a.data.length+zeros.length ≤ b2.length := by rw [c2.length,c1.length,lz]; omega
  have c3 : Overwrite b2 b3 (o+88+a.data.length) (prev-a.data.length) := lz ▸ overwrite f3
  have f4 : o+80+(u64le a.data.length).length ≤ b3.length := by
    rw [c3.length,c2.length,c1.length,l8]; omega
  have c4 : Overwrite b3 b4 (o+80) 8 := l8 _ ▸ overwrite f4
  have f5 : o+88+a.data.length ≤ b4.length := by rw [c4.length,c3.length,c2.length,c1.length]; omega
  have c5 : Overwrite b4 b5 (o+88) a.data.length := overwrite f5
  change Fields b5 o a ∧ slice b5 (o+88+a.data.length) (prev-a.data.length) = zeros ∧ _
  refine ⟨⟨?_,?_,?_,slice_writeAt_self f5⟩,?_,?_⟩
  · rw [c5.outside _ _ (Or.inl (by omega)),c4.outside _ _ (Or.inl (by omega)),
      c3.outside _ _ (Or.inl (by omega)),← a.owner.length_eq]
    exact slice_writeAt_self f2
  · rw [c5.outside _ _ (Or.inl (by omega)),c4.outside _ _ (Or.inl (by omega)),
      c3.outside _ _ (Or.inl (by omega)),c2.outside _ _ (Or.inr (by omega)),← l8 a.lamports]
    exact slice_writeAt_self f1
  · rw [c5.outside _ _ (Or.inl (by omega)),← l8 a.data.length]
    exact slice_writeAt_self f4
  · rw [c5.outside _ _ (Or.inr (by omega)),c4.outside _ _ (Or.inr (by omega)),← lz]
    exact slice_writeAt_self f3
  · have c12 : Overwrite b b2 (o+40) 40 := combine c1 c2 (by omega) (by omega) (by omega) (by omega)
    have c123 : Overwrite b b3 (o+40) (48+prev) :=
      combine c12 c3 (by omega) (by omega) (by omega) (by omega)
    have c1234 : Overwrite b b4 (o+40) (48+prev) :=
      combine c123 c4 (by omega) (by omega) (by omega) (by omega)
    exact combine c1234 c5 (by omega) (by omega) (by omega) (by omega)

/-- The caller-buffer result calculated from the original account-info and the returned child
record. -/
def returnedBuffer (b : Bytes) (x : Translated) (a : Account) : Bytes :=
  if a.data.length < x.info.dataLen then shortened b x.ser.offset x.info.dataLen a
  else refreshed b x.ser.offset x.info.dataLen a

/-- A successful translated write-back returns its exact length and ABI-v1 byte formula. -/
private theorem returned_one {p : Profile} {c : InvCtx} {s t : InvState} {x : Translated} {n : Nat}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (ok : updateCallerOne p c s x = .ok (t,n)) : n = (s.ts.acct x.t).data.length ∧
    t = {s with buf := returnedBuffer s.buf x (s.ts.acct x.t)} := by
  by_cases lt : (s.ts.acct x.t).data.length < x.info.dataLen
  · unfold updateCallerOne at ok
    dsimp only at ok
    split at ok
    · contradiction
    · simp [region,abi,cfg,InvCtx.dataStart,lt,Ne.symm (Nat.ne_of_lt lt),shortened,
        returnedBuffer] at ok ⊢
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,rfl⟩
  · simpa only [returnedBuffer,lt,↓reduceIte] using caller_refresh abi cfg region
      (Nat.le_of_not_gt lt) ok

/-- Every successful in-region copied ABI-v1 return installs the child's four fields, returns
the current SDK length and preserves the exact transaction table. Shrink also clears the removed
tail.
The footprint covers the larger of the old and new logical lengths. -/
theorem fields {p : Profile} {c : InvCtx} {s t : InvState} {x : Translated} {n : Nat}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (prev : slice s.buf (x.ser.offset+80) 8 = u64le x.info.dataLen)
    (room : x.ser.offset+88+max x.info.dataLen (s.ts.acct x.t).data.length ≤ s.buf.length)
    (ok : updateCallerOne p c s x = .ok (t,n)) :
    let a := s.ts.acct x.t
    Fields t.buf x.ser.offset a ∧ Overwrite s.buf t.buf (x.ser.offset+40)
      (48+max x.info.dataLen a.data.length) ∧ n = a.data.length ∧ t.ts = s.ts ∧
      (a.data.length < x.info.dataLen → slice t.buf (x.ser.offset+88+a.data.length)
        (x.info.dataLen-a.data.length) = List.replicate (x.info.dataLen-a.data.length) 0) := by
  dsimp only
  by_cases grow : x.info.dataLen ≤ (s.ts.acct x.t).data.length
  · rw [max_eq_right grow] at room ⊢
    obtain ⟨len,returned⟩ := caller_refresh abi cfg region grow ok
    have result := refreshed_fields _ _ _ _ prev room
    exact ⟨returned ▸ result.1,returned ▸ result.2,len,returned ▸ rfl,
      fun lt => (Nat.not_lt.mpr grow lt).elim⟩
  · have lt := Nat.lt_of_not_ge grow
    rw [max_eq_left (Nat.le_of_lt lt)] at room ⊢
    have h := short_fields s.buf x.ser.offset x.info.dataLen (s.ts.acct x.t) lt room
    have result : n = (s.ts.acct x.t).data.length ∧ t = {s with
        buf := shortened s.buf x.ser.offset x.info.dataLen (s.ts.acct x.t)} := by
      simpa only [returnedBuffer,lt,↓reduceIte] using returned_one abi cfg region ok
    obtain ⟨len,returned⟩ := result
    exact ⟨returned ▸ h.1,returned ▸ h.2.2,len,returned ▸ rfl,fun _ => returned ▸ h.2.1⟩

/-- Actual return synchronization applies the writable occurrences' child records in translated
order and returns exactly their (SDK info index, final length) pairs. Read-only occurrences
are skipped. The accumulator starts at the caller's existing buffer and retains the child table. -/
theorem ordered_return {p : Profile} {c : InvCtx} {s t : InvState} {xs : List Translated}
    {lens : List (Nat × Nat)} (abi : c.abi = .v1) (cfg : c.cfg = .L)
    (region : ∀ x ∈ xs, x.calleeWritable = true → x.inRegion = true)
    (ok : updateCaller p c s xs = .ok (t,lens)) :
    let writes := xs.filter Translated.calleeWritable
    t = {s with buf := writes.foldl (fun b x => returnedBuffer b x (s.ts.acct x.t)) s.buf} ∧
      lens = writes.map (fun x => (x.infoIdx,(s.ts.acct x.t).data.length)) := by
  induction xs generalizing s t lens with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have remaining : ∀ y ∈ xs, y.calleeWritable = true → y.inRegion = true :=
      fun y mem => region y (List.mem_cons_of_mem _ mem)
    cases flag : x.calleeWritable with
    | false =>
      simp only [updateCaller,flag,Bool.not_false,ite_true] at ok
      simpa only [List.filter_cons,flag,Bool.false_eq_true,↓reduceIte] using ih remaining ok
    | true =>
      simp only [updateCaller,flag,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
      split at ok
      · contradiction
      · rename_i mid n first
        obtain ⟨rfl,rfl⟩ := returned_one abi cfg (region x (List.mem_cons_self ..) flag) first
        split at ok
        · contradiction
        · rename_i last tail rest
          cases ok
          obtain ⟨equal,lengths⟩ := ih remaining rest
          simpa only [List.filter_cons,flag,ite_true,List.foldl_cons,List.map_cons,List.cons.injEq,
            true_and] using And.intro equal lengths


/-- A write starting after a byte prefix preserves that prefix. -/
private theorem write_after_prefix {pre buf : Bytes} (h : pre <+: buf) {off : Nat}
    (later : pre.length ≤ off) (bs : Bytes) : pre <+: writeAt buf off bs :=
  List.prefix_append_of_prefix (List.prefix_append_of_prefix
    (List.prefix_take_iff.mpr ⟨h, later⟩))

/-- All copy-back writes start at or beyond the returned record's owner field. -/
private theorem return_after_prefix {pre buf : Bytes} (h : pre <+: buf)
    (x : Translated) (a : Account) (later : pre.length ≤ x.ser.offset + 40) :
    pre <+: returnedBuffer buf x a := by
  unfold returnedBuffer shortened refreshed
  split
  · repeat apply write_after_prefix _ (by omega)
    exact h
  · split <;> repeat apply write_after_prefix _ (by omega)
    all_goals exact h

/-- In copied ABI-v1 memory every field of an earlier record survives all writable in-region
returns whose writes start beyond its logical data, including growth and shrinkage. -/
theorem earlier_fields {p : Profile} {c : InvCtx} {s t : InvState} {xs : List Translated}
    {lens : List (Nat × Nat)} {off : Nat} {a : Account} (abi : c.abi = .v1) (cfg : c.cfg = .L)
    (fields : Fields s.buf off a) (room : off + 88 + a.data.length ≤ s.buf.length)
    (region : ∀ x ∈ xs, x.calleeWritable = true → x.inRegion = true)
    (later : ∀ x ∈ xs, x.calleeWritable = true → off + 88 + a.data.length ≤ x.ser.offset + 40)
    (ok : updateCaller p c s xs = .ok (t, lens)) : Fields t.buf off a := by
  let pre := s.buf.take (off + 88 + a.data.length)
  have size : pre.length = off + 88 + a.data.length := List.length_take_of_le room
  have original : pre <+: s.buf := List.take_prefix ..
  obtain ⟨back, _⟩ := ordered_return abi cfg region ok
  have finalPrefix : pre <+: t.buf := by
    rw [back]
    apply List.foldlRecOn _ _ original
    intro b hb x hx
    obtain ⟨mem, flag⟩ := List.mem_filter.mp hx
    exact return_after_prefix hb _ _ (size ▸ later x mem flag)
  have same (i n : Nat) (within : i + n ≤ off + 88 + a.data.length) :
      slice t.buf i n = slice s.buf i n := by
    have bound : i + n ≤ pre.length := size ▸ within
    obtain ⟨tail, ht⟩ := finalPrefix
    have orig := List.prefix_iff_eq_append.mp original
    calc
      slice t.buf i n = slice pre i n := ht ▸ slice_append_left bound
      _ = slice s.buf i n := orig ▸ (slice_append_left bound).symm
  exact ⟨(same _ _ (by omega)).trans fields.owner, (same _ _ (by omega)).trans fields.lamports,
    (same _ _ (by omega)).trans fields.length, (same _ _ (by omega)).trans fields.data⟩

end Basalt.RuntimeBridge.ExecuteCopyBack
