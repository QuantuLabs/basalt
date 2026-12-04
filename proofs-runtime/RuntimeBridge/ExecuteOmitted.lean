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

/-- Translated input records originate at actual first occurrences in the prepared child frame. -/
theorem translated_member {p : Profile} {c : InvCtx} {s : TxState} {req : CpiReq}
    {f : Frame} {tr : List Translated} (ok : translateInfos p c s req f = .ok tr)
    {x : Translated} (present : x ∈ tr) : ∃ a ∈ f.accounts, a.txIdx = x.t := by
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
        refine ⟨a,?_,(translateOne_spec translated).1.symm⟩
        obtain ⟨slot,ins,selected⟩ := List.mem_filterMap.mp first
        cases slot with
        | dup _ => contradiction
        | acct b =>
          cases selected
          obtain ⟨i,valid,atIndex⟩ := List.mem_mapIdx.mp ins
          rw [slotOf_acct atIndex]
          exact List.getElem_mem valid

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

end Basalt.RuntimeBridge.ExecuteTrace
