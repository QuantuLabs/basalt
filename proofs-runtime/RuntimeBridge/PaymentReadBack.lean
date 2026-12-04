/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Execution

/-! # Payment write authority

The vault and recipient setters used by `program/src/lib.rs` (2d148fe1) run during
loader read-back. A successful setter sequence supplies the ownership, writability and
length conditions on each changed buffer record.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge

/-- A successful complete record read-back implies the runtime's write permissions,
including ownership for debits, changes of logical bytes and owner reassignment. -/
theorem readback_permissions {ts out : TxState} {pid len : Nat} {ia : InstrAcct} {v : BufVals}
    {release : Release} (valid : ia.txIdx < ts.accts.length) (whole : v.data.length = v.postLen)
    (read : readBackAcct .v1 .L ts (setterCtxOf ts pid ia release) v len = .ok out) :
    AcctLegal (ts.acct ia.txIdx) (ts.key pid) ia.writable len v := by
  let sc := setterCtxOf ts pid ia release
  change readBackAcct .v1 .L ts sc v len = .ok out at read
  change AcctLegal (ts.acct sc.txIdx) (ts.key pid) sc.writable len v
  unfold readBackAcct at read
  split at read
  · cases read
  · rename_i one first
    split at read
    · cases read
    · rename_i bounded
      split at read
      · cases read
      · rename_i two second
        have firstEq := (lamportStep_result valid first).1
        have hi : sc.txIdx < one.accts.length := (Changes.of_lamportStep first).length.symm ▸ valid
        have hj : sc.txIdx < two.accts.length := (Changes.of_dataStep second).length.symm ▸ hi
        have secondEq := (dataStepL_result hi whole second).1
        have money := (lamportStep_ok_iff valid).mp ⟨_, first⟩
        have data := (dataStepL_ok_iff hi whole).mp ⟨_, second⟩
        have owner := (ownerStep_ok_iff hj).mp ⟨_, read⟩
        have owns (z : TxState) : sc.owned z = true ↔ (z.acct sc.txIdx).owner = ts.key pid := by
          simp [SetterCtx.owned, sc, setterCtxOf]
        refine ⟨?_, ?_, whole, ?_, ?_⟩
        · rcases money with equal | ⟨w, o | credit⟩
          · exact Or.inl equal
          · exact Or.inr ⟨w, Or.inl ((owns ts).1 o)⟩
          · exact Or.inr ⟨w, Or.inr credit⟩
        · simpa only [lengthBoundOk, Bool.not_eq_false, decide_eq_true_eq] using bounded
        · rcases data with equal | ⟨w, o, _⟩
          · exact Or.inl (by simpa only [firstEq] using equal)
          · exact Or.inr ⟨w, by simpa only [firstEq] using (owns one).1 o⟩
        · rcases owner with equal | ⟨o, w, zero⟩
          · exact Or.inl (by simpa only [secondEq, firstEq] using equal)
          · exact Or.inr ⟨by simpa only [secondEq, firstEq] using (owns two).1 o, w,
              by simpa only [secondEq] using zero⟩

/-- A successful read-back applies its actual buffer values once at each nonduplicate
slot. The permissions at that slot refer to the entry account and program. -/
theorem readback_slot {pid : Nat} {buf : Bytes} {release : Release} {lay : List SerAcct}
    {ts out : TxState} (distinct : NonDupDistinct lay)
    (valid : ∀ s ∈ lay, ∀ ia, s.slot = .acct ia → ia.txIdx < ts.accts.length)
    (whole : ∀ s ∈ lay, ∀ ia, s.slot = .acct ia →
      (bufVals .v1 buf s).data.length = (bufVals .v1 buf s).postLen)
    (read : readBack .v1 .L pid buf ts lay release = .ok out)
    (s : SerAcct) (mem : s ∈ lay) (ia : InstrAcct) (selected : s.slot = .acct ia) :
    out.acct ia.txIdx = applied (ts.acct ia.txIdx) (bufVals .v1 buf s) ∧
      AcctLegal (ts.acct ia.txIdx) (ts.key pid) ia.writable s.entryLen (bufVals .v1 buf s) := by
  induction lay generalizing ts with
  | nil => cases mem
  | cons h t ih =>
    have inRest {z : SerAcct} (hz : z ∈ t) := List.mem_cons_of_mem h hz
    cases head : h.slot with
    | dup k =>
      simp only [readBack, head] at read
      rcases List.mem_cons.mp mem with eq | tail
      · subst s; rw [head] at selected; cases selected
      · exact ih distinct.2 (fun z hz => valid z (inRest hz)) (fun z hz => whole z (inRest hz))
          read tail
    | acct a =>
      simp only [readBack, head] at read
      split at read
      · cases read
      · rename_i mid first
        have c := Changes.of_readBackAcct first
        have separate := distinct.1 a head
        rcases List.mem_cons.mp mem with eq | tail
        · subst s
          rw [head] at selected
          cases selected
          have hi := valid h (List.mem_cons_self ..) ia head
          have slice := whole h (List.mem_cons_self ..) ia head
          have kept := (Changes.of_readBack read).other ia.txIdx (by
            rintro ⟨z, hz, b, slot, eq, _⟩
            exact separate z hz b slot eq)
          exact ⟨kept.trans (readback_account hi slice first).1,
            readback_permissions hi slice first⟩
        · have atEntry := c.other ia.txIdx (fun hit => separate s tail ia selected hit.1)
          have result := ih distinct.2
            (fun z hz b slot => c.length.symm ▸ valid z (inRest hz) b slot)
            (fun z hz => whole z (inRest hz)) read tail
          simpa only [atEntry, TxState.key, c.keys] using result

end Basalt.RuntimeBridge
