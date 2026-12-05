/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.UpdateBytes

/-! # Copied store schedules for in-place account updates

The program can borrow either input and issue loads and pure syscalls between writes. Only
the declared data edits and the optional vault resize change loader-visible bytes.
-/

open Solanalib.Runtime
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentReadBack

namespace Basalt.RuntimeBridge.UpdateBytes

/-- A source-level byte copy, possibly split into consecutive field stores, or the SDK growth. -/
inductive Edit where
  | put (off : Nat) (parts : List Bytes)
  | grow

/-- Absolute VM input offsets of an edit at the original target record. -/
def Edit.stores (target : Nat) : Edit → List (Nat × Bytes)
  | .put k parts => chunks (target + 88 + k) parts
  | .grow => resize81 target

/-- Effect on the account's logical bytes alone. -/
def Edit.apply (old : Bytes) : Edit → Bytes
  | .put k parts => writeAt old k parts.flatten
  | .grow => old ++ List.replicate 40 0

/-- Local buffer bounds for one source edit. -/
def Edit.Fits (old : Bytes) (cap : Nat) : Edit → Prop
  | .put k parts => k + parts.flatten.length ≤ old.length
  | .grow => old.length = 81 ∧ 121 ≤ cap

/-- Every local edit is in bounds on the logical state reached by its predecessors. -/
def Admitted (cap : Nat) (old : Bytes) : List Edit → Prop
  | [] => True
  | e :: rest => e.Fits old cap ∧ Admitted cap (e.apply old) rest

/-- VM stores consist of the chosen edits in order, with arbitrary one-byte SDK borrow-marker
stores on either role interspersed between them. -/
inductive Ordered (t p : Nat) : List Edit → List (Nat × Bytes) → Prop where
  | done : Ordered t p [] []
  | marker {ed : List Edit} {ops : List (Nat × Bytes)} {o : Nat} {bs : Bytes} (atHeader : (o = t ∨
    o = p) ∧ bs.length ≤ 1) :
      Ordered t p ed ops → Ordered t p ed ((o,bs) :: ops)
  | edit {ed ops} (e : Edit) : Ordered t p ed ops →
      Ordered t p (e :: ed) (e.stores t ++ ops)

/-- Execution of the ordered SDK and program stores installs the local byte edits and preserves
the peer’s loader-visible fields even when the caller supplied a writable peer. -/
theorem ordered_fields {c : InvCtx} {s d : InvState} {t p cap : Nat} {a b : Account}
    {ed : List Edit} {ops : List (Nat × Bytes)} (cfg : c.cfg = .L)
    (pair : Pair s.buf t p cap a b) (schedule : Ordered t p ed ops)
    (safe : Admitted cap a.data ed) (ran : PaymentBuffer.stores c s ops = .ok d) :
    Pair d.buf t p cap {a with data := ed.foldl Edit.apply a.data} b := by
  induction schedule generalizing s a with
  | done => cases ran; exact pair
  | @marker ed ops o bs header _ ih =>
    obtain ⟨mid, step, tail⟩ := stores_append (xs := [(o,bs)]) (ys := ops) ran
    exact ih (pair.marker cfg header step) safe tail
  | @edit ed ops e _ ih =>
    obtain ⟨mid, step, tail⟩ := stores_append ran
    obtain ⟨fits, remaining⟩ := safe
    cases e with
    | put off parts => exact ih (pair.patch cfg off parts fits step) remaining tail
    | grow => exact ih (pair.grow cfg fits.1 fits.2 step) remaining tail

/-- The selected target can be first (vault) or second (receipt) in the ordered frame. -/
inductive Side where
  | first
  | second

/-- Orders a target and its peer in the actual instruction frame. -/
def Side.order {α : Type} : Side → α → α → List α
  | .first, t, p => [t,p]
  | .second, t, p => [p,t]

/-- Index of the selected target in its two-account frame. -/
def Side.index : Side → Nat
  | .first => 0
  | .second => 1

/-- Index of the other account in the same frame. -/
def Side.peerIndex : Side → Nat
  | .first => 1
  | .second => 0

/-- The serialized frame supplies both field images, the target growth reservation and disjoint
account extents in either instruction order. -/
theorem entry_pair (prof : Profile) (ts : TxState) (f : Frame) (side : Side) (t p : InstrAcct)
    (refs : f.accounts = side.order t p) (different : t.txIdx ≠ p.txIdx) :
    let T := PaymentBuffer.recordAt prof ts f side.index t
    let P := PaymentBuffer.recordAt prof ts f side.peerIndex p
    Pair (serialize .v1 prof ts f) T.offset P.offset (T.entryLen + MAX_PERMITTED_DATA_INCREASE)
      (ts.acct t.txIdx) (ts.acct p.txIdx) ∧
      T ∈ layout .v1 prof ts f ∧ P ∈ layout .v1 prof ts f := by
  have ordered (x y : InstrAcct) (hs : f.accounts = [x,y]) (hd : x.txIdx ≠ y.txIdx) :
      Fields (serialize .v1 prof ts f) (recordOffset .v1 prof ts f 0) (ts.acct x.txIdx) ∧
      Fields (serialize .v1 prof ts f) (recordOffset .v1 prof ts f 1) (ts.acct y.txIdx) ∧
      recordOffset .v1 prof ts f 0 + 88 + (ts.acct x.txIdx).data.length +
        MAX_PERMITTED_DATA_INCREASE ≤ (serialize .v1 prof ts f).length ∧
      recordOffset .v1 prof ts f 1 + 88 + (ts.acct y.txIdx).data.length +
        MAX_PERMITTED_DATA_INCREASE ≤ (serialize .v1 prof ts f).length ∧
      recordOffset .v1 prof ts f 0 + 88 + (ts.acct x.txIdx).data.length +
        MAX_PERMITTED_DATA_INCREASE ≤ recordOffset .v1 prof ts f 1 := by
    have recs := PaymentBuffer.records_two prof ts f x y hs hd
    have h0 : 0 < (records .v1 prof ts f).length := by simp [records_length, hs]
    have h1 : 1 < (records .v1 prof ts f).length := by simp [records_length, hs]
    have rec0 : (records .v1 prof ts f)[0] = slotRecord .v1 prof ts (.acct x) := by
      simp only [recs, List.getElem_cons_zero]
    have rec1 : (records .v1 prof ts f)[1] = slotRecord .v1 prof ts (.acct y) := by
      simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero]
    have gap : recordOffset .v1 prof ts f 0 + 88 + (ts.acct x.txIdx).data.length +
        MAX_PERMITTED_DATA_INCREASE ≤ recordOffset .v1 prof ts f 1 := by
      simp only [recordOffset, prefixLen, recs, List.take_zero, List.map_nil, List.sum_nil,
        List.take_succ_cons, List.map_cons, List.sum_cons, slotRecord, length_recordV1]
      omega
    exact And.intro (serialized_fields prof ts f 0 x h0 rec0) <|
      And.intro (serialized_fields prof ts f 1 y h1 rec1) <|
      And.intro (serialized_room prof ts f 0 x h0 rec0) <|
      And.intro (serialized_room prof ts f 1 y h1 rec1) gap
  cases side with
  | first =>
    obtain ⟨ft,fp,room,_,gap⟩ := ordered t p refs different
    have lay := PaymentBuffer.layout_two prof ts f t p refs different
    refine ⟨⟨ft,fp,?_,Or.inl ?_,by apply Nat.le_add_right⟩, ?_, ?_⟩
    · simpa only [PaymentBuffer.recordAt, Side.index, Nat.add_assoc] using room
    · simpa only [PaymentBuffer.recordAt, Side.index, Side.peerIndex, Nat.add_assoc] using gap
    all_goals simp [lay, Side.index, Side.peerIndex]
  | second =>
    obtain ⟨fp,ft,_,room,gap⟩ := ordered p t refs (Ne.symm different)
    have lay := PaymentBuffer.layout_two prof ts f p t refs (Ne.symm different)
    refine ⟨⟨ft,fp,?_,Or.inr ?_,by apply Nat.le_add_right⟩, ?_, ?_⟩
    · simpa only [PaymentBuffer.recordAt, Side.index, Nat.add_assoc] using room
    · change recordOffset .v1 prof ts f 0 + 88 + (ts.acct p.txIdx).data.length ≤
          recordOffset .v1 prof ts f 1
      omega
    all_goals simp [lay, Side.index, Side.peerIndex]


/-- The same schedule also preserves a later sponsor, including a writable signing record. -/
theorem ordered_fields_later {c : InvCtx} {s d : InvState} {t p q cap : Nat} {a b : Account}
    {ed : List Edit} {ops : List (Nat × Bytes)} (cfg : c.cfg = .L)
    (pair : Pair s.buf t q cap a b) (schedule : Ordered t p ed ops)
    (gap : t + 88 + cap ≤ p) (later : p + 1 ≤ q)
    (safe : Admitted cap a.data ed) (ran : PaymentBuffer.stores c s ops = .ok d) :
    Pair d.buf t q cap {a with data := ed.foldl Edit.apply a.data} b := by
  induction schedule generalizing s a with
  | done => cases ran; exact pair
  | @marker ed ops o bs header _ ih =>
    obtain ⟨mid, step, tail⟩ := stores_append (xs := [(o,bs)]) (ys := ops) ran
    have fits := pair.fits
    have next := pair.marker_outside cfg (by
      rcases header.1 with rfl | rfl
      · left; have size := header.2; omega
      · right; omega) (by
      left; rcases header.1 with rfl | rfl <;> have size := header.2 <;> omega) step
    exact ih next safe tail
  | @edit ed ops e _ ih =>
    obtain ⟨mid, step, tail⟩ := stores_append ran
    obtain ⟨fits, remaining⟩ := safe
    cases e with
    | put off parts => exact ih (pair.patch cfg off parts fits step) remaining tail
    | grow => exact ih (pair.grow cfg fits.1 fits.2 step) remaining tail

/-- Three distinct serialized slots supply both preserved peers and the original reservation. -/
theorem entry_three (prof : Profile) (ts : TxState) (f : Frame) (t p q : InstrAcct)
    (refs : f.accounts = [t,p,q]) (distinct : (f.accounts.map InstrAcct.txIdx).Nodup) :
    let T := PaymentBuffer.recordAt prof ts f 0 t
    let P := PaymentBuffer.recordAt prof ts f 1 p
    let Q := PaymentBuffer.recordAt prof ts f 2 q
    Pair (serialize .v1 prof ts f) T.offset P.offset (T.entryLen + MAX_PERMITTED_DATA_INCREASE)
      (ts.acct t.txIdx) (ts.acct p.txIdx) ∧
    Pair (serialize .v1 prof ts f) T.offset Q.offset (T.entryLen + MAX_PERMITTED_DATA_INCREASE)
      (ts.acct t.txIdx) (ts.acct q.txIdx) ∧
    T.offset + 88 + (T.entryLen + MAX_PERMITTED_DATA_INCREASE) ≤ P.offset ∧
    P.offset + 1 ≤ Q.offset ∧
    T ∈ layout .v1 prof ts f ∧ P ∈ layout .v1 prof ts f ∧ Q ∈ layout .v1 prof ts f := by
  have recs := PaymentBuffer.records_three prof ts f t p q refs distinct
  have h0 : 0 < (records .v1 prof ts f).length := by simp [records_length,refs]
  have h1 : 1 < (records .v1 prof ts f).length := by simp [records_length,refs]
  have h2 : 2 < (records .v1 prof ts f).length := by simp [records_length,refs]
  have r0 : (records .v1 prof ts f)[0] = slotRecord .v1 prof ts (.acct t) := by simp [recs]
  have r1 : (records .v1 prof ts f)[1] = slotRecord .v1 prof ts (.acct p) := by simp [recs]
  have r2 : (records .v1 prof ts f)[2] = slotRecord .v1 prof ts (.acct q) := by simp [recs]
  have ft := serialized_fields prof ts f 0 t h0 r0
  have fp := serialized_fields prof ts f 1 p h1 r1
  have fq := serialized_fields prof ts f 2 q h2 r2
  have room := serialized_room prof ts f 0 t h0 r0
  have gap : recordOffset .v1 prof ts f 0 + 88 +
      ((ts.acct t.txIdx).data.length + MAX_PERMITTED_DATA_INCREASE) ≤
        recordOffset .v1 prof ts f 1 := by
    simp only [recordOffset,prefixLen,recs,List.take_zero,List.take_succ_cons,
      List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,slotRecord,length_recordV1]
    omega
  have later : recordOffset .v1 prof ts f 1 + 1 ≤ recordOffset .v1 prof ts f 2 := by
    simp only [recordOffset,prefixLen,recs,List.take_zero,List.take_succ_cons,
      List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,slotRecord,length_recordV1]
    omega
  have lay := PaymentBuffer.layout_three prof ts f t p q refs distinct
  refine ⟨⟨ft,fp,?_,Or.inl gap,by apply Nat.le_add_right⟩,
    ⟨ft,fq,?_,Or.inl (by
      dsimp only [PaymentBuffer.recordAt]
      omega),by apply Nat.le_add_right⟩,gap,later,?_,?_,?_⟩
  · simpa only [PaymentBuffer.recordAt,Nat.add_assoc] using room
  · simpa only [PaymentBuffer.recordAt,Nat.add_assoc] using room
  all_goals simp [lay]

end Basalt.RuntimeBridge.UpdateBytes
