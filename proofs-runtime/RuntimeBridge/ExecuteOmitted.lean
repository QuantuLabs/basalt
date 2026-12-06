/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteTrace
import RuntimeBridge.ExecutePreparation

/-! # A stored vault omitted from the requested metadata

A copied SDK store is immediately present in the caller buffer. Only translated input accounts
are synchronized before the child. An omitted vault keeps its original transaction record there.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentTrace Basalt.RuntimeBridge.ExecuteMetas

namespace Basalt.RuntimeBridge.ExecuteTrace

/-- Each translation comes from a selected occurrence in the prepared child frame. -/
private theorem translated_origin {p : Profile} {c : InvCtx} {s : TxState} {req : CpiReq}
    {f : Frame} {tr : List Translated} (ok : translateInfos p c s req f = .ok tr)
    {x : Translated} (present : x ∈ tr) :
    ∃ a ∈ f.accounts, translateOne p c s req a = .ok (some x) := by
  unfold translateInfos at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · rename_i options mapped
        cases ok
        obtain ⟨entry,member,found⟩ := List.mem_filterMap.mp present
        simp only [id] at found
        subst entry
        obtain ⟨a,first,translated⟩ := mapE_mem mapped (some x) member
        refine ⟨a, ?_, translated⟩
        obtain ⟨slot,ins,selected⟩ := List.mem_filterMap.mp first
        cases slot with
        | dup _ => contradiction
        | acct b =>
          cases selected
          obtain ⟨i,valid,atIndex⟩ := List.mem_mapIdx.mp ins
          rw [slotOf_acct atIndex]
          exact List.getElem_mem valid

/-- Translated input records originate at actual first occurrences in the prepared child frame. -/
theorem translated_member {p : Profile} {c : InvCtx} {s : TxState} {req : CpiReq}
    {f : Frame} {tr : List Translated} (ok : translateInfos p c s req f = .ok tr)
    {x : Translated} (present : x ∈ tr) : ∃ a ∈ f.accounts, a.txIdx = x.t := by
  obtain ⟨a, mem, one⟩ := translated_origin ok present
  exact ⟨a, mem, (translateOne_spec one).1.symm⟩

/-- A translated index uses the matching full record from the caller layout. -/
private theorem translated_slot {p : Profile} {c : InvCtx} {s : TxState} {req : CpiReq}
    {f : Frame} {tr : List Translated} (ok : translateInfos p c s req f = .ok tr)
    {x : Translated} (present : x ∈ tr) : serOf c x.t = some x.ser := by
  obtain ⟨a, _, one⟩ := translated_origin ok present
  unfold translateOne at one
  split at one
  · cases one
  · split at one
    · contradiction
    · contradiction
    · rename_i k slot found atSlot
      dsimp only at one
      split at one
      · contradiction
      · split at one
        · contradiction
        · cases one; exact atSlot

/-- Translated peers in a vault-first ABI-v1 layout have their first copy-back write beyond
the entire first account's logical data. -/
theorem translated_after_first {p : Profile} {c : InvCtx} {s ts : TxState} {req : CpiReq}
    {f : Frame} {tr : List Translated} {a : InstrAcct} {rest : List InstrAcct}
    (ok : translateInfos p c s req f = .ok tr) (head : c.frame.accounts = a :: rest)
    (layoutEq : c.layout = layout .v1 p ts c.frame) {x : Translated} (present : x ∈ tr)
    (apart : x.t ≠ a.txIdx) : 8 + 88 + (ts.acct a.txIdx).data.length ≤ x.ser.offset + 40 := by
  have slot := translated_slot ok present
  unfold serOf at slot
  have sel := List.find?_some slot
  have mem := List.mem_of_find?_eq_some slot
  rw [layoutEq] at mem
  obtain ⟨j, hj, hjSlot⟩ := List.mem_mapIdx.mp mem
  have first : slotOf c.frame 0 a = .acct a := by
    unfold slotOf
    split <;> simp
  cases j with
  | zero =>
    rw [← hjSlot] at sel
    have atZero : c.frame.accounts[0] = a := by simp [head]
    simp only [atZero, first, beq_iff_eq] at sel
    exact (apart sel.symm).elim
  | succ j =>
    rw [← hjSlot]
    change 8 + 88 + (ts.acct a.txIdx).data.length ≤ recordOffset .v1 p ts c.frame (j+1) + 40
    simp only [recordOffset, prefixLen, records, slots, head, List.mapIdx_cons, List.map_cons,
      first, List.take_succ_cons, List.sum_cons, slotRecord, length_recordV1]
    omega

/-- An account with no requested occurrence has its entry record throughout copy-in, child return
and caller resumption. A prior copied store can still be pending in the caller's byte buffer. -/
theorem omitted_record {W : World} {c : InvCtx} {s : InvState} {req : CpiReq} {answer : SysAns}
    (call : Invocation W c s req answer) (coherent : IndexCoherent call.sync.ts) (i : Nat)
    (omitted : ∀ a ∈ call.prep.callee.accounts, a.txIdx ≠ i) :
    call.sync.ts.acct i = s.ts.acct i ∧ call.child.acct i = s.ts.acct i ∧
      call.resumed.ts.acct i = s.ts.acct i := by
  obtain ⟨_,_,_,translated⟩ := InitCpi.prepared_frame call.prepare
  have synced := (Changes.of_updateCallee call.enter).other i (by
    rintro ⟨x,mem,eq,_⟩
    obtain ⟨a,ma,idx⟩ := translated_member translated mem
    exact omitted a ma (idx.trans eq))
  have returned := call.inner.readonly_account coherent i (by
    rintro ⟨a,mem,eq,_⟩; exact omitted a mem eq)
  have both := returned.trans synced
  exact ⟨synced,both,by rw [updateCaller_ts call.leave]; exact both⟩


/-- Copied entry synchronization applies setters to transaction accounts and retains the
caller's entire byte buffer, including pending stores on omitted accounts. -/
theorem copy_in_buffer {p : Profile} {c : InvCtx} {s t : InvState} {xs : List Translated}
    (cfg : c.cfg = .L) (ok : updateCallee p c s xs = .ok t) : t.buf = s.buf := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [updateCallee] at ok
    split at ok
    · contradiction
    · rename_i mid first
      rw [ih ok]
      unfold updateCalleeOne at first
      dsimp only at first
      simp only [cfg] at first
      split at first
      · contradiction
      · split at first
        · contradiction
        · rename_i state dataOk
          split at dataOk
          · contradiction
          · cases dataOk
            split at first
            · contradiction
            · cases first; rfl

end Basalt.RuntimeBridge.ExecuteTrace
