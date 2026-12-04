/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteRuntimeRights
import RuntimeBridge.ExecuteSystemRights

/-! # Protected ancestors in nested calls

Successful push forbids returning to a non-immediate ancestor. The special Instructions sysvar
update is restricted to the sysvar owner, independently of instruction-account writability.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteAuthority

/-- The protected program is present somewhere on the transaction's current invocation stack. -/
def OnStack (p : Pubkey) (s : TxState) : Prop :=
  ∃ f ∈ s.stack, s.key f.programIdx = p

/-- A foreign program is the actual stack head above a protected ancestor. -/
structure ForeignFrame (p : Pubkey) (s : TxState) (f : Frame) : Prop where
  ancestor : OnStack p s
  head : s.stack.head? = some f
  foreign : s.key f.programIdx ≠ p

/-- Operations preserving keys and stack also preserve the protected ancestor and current issuer. -/
theorem ForeignFrame.preserve {p : Pubkey} {s t : TxState} {f : Frame} (h : ForeignFrame p s f)
    (keys : t.keys = s.keys) (stack : t.stack = s.stack) : ForeignFrame p t f := by
  obtain ⟨⟨g,mem,id⟩,head,foreign⟩ := h
  exact ⟨⟨g,stack ▸ mem,by simpa only [TxState.key,keys] using id⟩,stack ▸ head,
    by simpa only [TxState.key,keys] using foreign⟩

/-- A nested request cannot immediately reenter the protected program from this stack head. -/
theorem ForeignFrame.current {p : Pubkey} {s : TxState} {f : Frame} (h : ForeignFrame p s f) :
    s.currentProgram ≠ some p := by simpa [TxState.currentProgram,h.head] using h.foreign

/-- A successful push above the protected program enters a foreign frame when the target or
the caller is known to be different. The latter case uses the actual reentry rejection. -/
theorem enter_foreign {p : Pubkey} {s t : TxState} {f : Frame} {prof : Profile}
    (ancestor : OnStack p s) (other : s.key f.programIdx ≠ p ∨ s.currentProgram ≠ some p)
    (ok : push prof s f = .ok t) : ForeignFrame p (resetReturnData t) f := by
  obtain ⟨g,mem,id⟩ := ancestor
  have keys := (push_spec ok).1.keys
  have stack := (push_stack ok).1
  have outside : s.key f.programIdx ≠ p := by
    rcases other with already | caller
    · exact already
    · intro same
      have any : s.stack.any (fun x => s.key x.programIdx == s.key f.programIdx) = true :=
        List.any_eq_true.mpr ⟨g,mem,by simp [id,same]⟩
      have denied : isReentry s f = true := by
        unfold isReentry
        rw [any]
        cases hd : s.stack.head? with
        | none => rfl
        | some top =>
          have distinct : s.key top.programIdx ≠ p := by
            simpa [TxState.currentProgram,hd] using caller
          simp [same,distinct]
      simp only [push,denied,ite_true] at ok
      contradiction
  change ForeignFrame p (resetReturnData t) f
  refine ⟨⟨g,?_,?_⟩,?_,?_⟩
  · change g ∈ t.stack
    rw [stack]; exact List.mem_cons_of_mem _ mem
  · simpa only [resetReturnData,TxState.key,keys] using id
  · change t.stack.head? = some f
    rw [stack]; rfl
  · simpa only [resetReturnData,TxState.key,keys] using outside

/-- The administrative write only changes data on an account it verified belongs to the sysvar
owner. -/
private theorem administrative {p : Pubkey} {s t : TxState} (distinct : Ids.sysvarOwner ≠ p)
    (ok : writeIxSysvarIndex s = .ok t) : Protects p s t := by
  unfold writeIxSysvarIndex at ok
  dsimp only at ok
  split at ok
  · cases ok; exact Protects.of_accounts rfl
  · rename_i j selected
    split at ok
    · contradiction
    · rename_i own
      split at ok
      · contradiction
      · rename_i size
        cases ok
        intro i
        let a := s.acct j
        let updated := {a with data := writeAt a.data (a.data.length - 2) (u16le s.topIndex)}
        change Protection p (s.acct i) ((s.setAcct j updated).acct i)
        by_cases hit : j = i
        · subst i
          by_cases valid : j < s.accts.length
          · rw [TxState.acct_setAcct_self _ _ _ valid]
            have foreign : a.owner ≠ p := fun h => distinct ((not_ne_iff.mp own).symm.trans h)
            exact ⟨fun h => (foreign h).elim,fun _ h => (foreign h).elim⟩
          · simp only [TxState.setAcct,TxState.acct,List.set_eq_of_length_le
              (Nat.le_of_not_gt valid)]
            exact Protection.refl _ _
        · rw [TxState.acct_setAcct_ne _ _ _ _ hit]
          exact Protection.refl _ _

/-- Push preserves ownership of every non-sysvar owner without any coherence assumption. -/
theorem push_rights {p : Pubkey} {s t : TxState} {f : Frame} {prof : Profile}
    (distinct : Ids.sysvarOwner ≠ p) (ok : push prof s f = .ok t) : Protects p s
      (resetReturnData t) := by
  unfold push at ok
  repeat' first | split at ok | contradiction
  rename_i mid changed
  cases ok
  exact administrative (t := mid) distinct changed

end Basalt.RuntimeBridge.ExecuteAuthority
