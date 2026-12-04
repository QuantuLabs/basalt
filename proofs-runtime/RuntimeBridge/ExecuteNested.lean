/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteStack

/-! # Ownership throughout a successful foreign CPI

The induction follows the actual execution tree, including opaque native programs, SBF, nested
CPI entry and return, administrative sysvar writes, and the loader's final read-back.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteAuthority

/-- The active-frame or push-entry hypotheses required for each kind of runtime judgment. -/
private def Rights (B : Pubkey) : Judgment → Prop
  | .procInstr s f r => ∀ t, r = .ok t → OnStack B s →
      (s.key f.programIdx ≠ B ∨ s.currentProgram ≠ some B) → Protects B s t
  | .runProgram s f r | .havoc s f r => ∀ t, r = .ok t → ForeignFrame B s f → Protects B s t
  | .invoke c s _ _ r => c.cfg = .L → ∀ t, r = .ok t → ForeignFrame B s.ts c.frame →
    Protects B s.ts t

/-- An accepted copied-input store changes only the caller's byte buffer. -/
private theorem copied_store {c : InvCtx} {s t : InvState} {addr : Nat} {bs : Bytes}
    (cfg : c.cfg = .L) (ok : storeRegion c s addr bs = .ok t) : t.ts = s.ts := by
  unfold storeRegion at ok
  split at ok
  · cases ok; rfl
  · split at ok
    · contradiction
    · simp only [storeAt,cfg] at ok
      cases ok; rfl

/-- Every successful judgment below a foreign frame preserves the protected ancestor's accounts. -/
private theorem execution {B : Pubkey} {W : World} {j : Judgment} (cfg : W.prof.memConfig = .L)
    (distinct : Ids.sysvarOwner ≠ B) (ran : Exec W j) : Rights B j := by
  induction ran with
  | pushFail _ => intro t eq; cases eq
  | @run s pushed f result entered _ ih =>
    intro t eq anc diff
    obtain ⟨mid,returned,popped⟩ := afterProgram_ok eq
    exact (push_rights distinct entered).trans ((ih mid returned
      (enter_foreign anc diff entered)).trans
      (Protects.of_accounts (pop_spec popped).2.1))
  | compute _ => intro t eq; cases eq
  | unsupported _ => intro t eq; cases eq
  | serializationFailed _ _ => intro t eq; cases eq
  | system _ done =>
    intro t eq act
    subst eq
    exact native_system act.foreign done
  | systemNonce _ _ _ ih => exact ih
  | computeBudget _ => intro t eq _; cases eq; exact Protects.of_accounts rfl
  | unmodelled _ _ _ ih => exact ih
  | loaderV3 _ _ done _ ih =>
    intro t eq act
    obtain ⟨mid,body,rfl⟩ := finishLoaderV3_ok (done.trans eq)
    exact (ih mid body act).trans (Protects.of_accounts (applyLoaderV3Effect_accts ..))
  | sbf _ _ _ _ ih => intro t eq act; exact ih cfg t eq act
  | havocDone => intro t eq _; cases eq; exact Protects.of_accounts rfl
  | havocFail => intro t eq; cases eq
  | havocReturnData _ _ _ ih => intro t eq act; exact ih t eq (act.preserve rfl rfl)
  | @havocSetter s m f result operation account _ step _ ih =>
    intro t eq act
    have ch := applySetter_step step
    exact (setter act.foreign step).trans (ih t eq (act.preserve ch.keys ch.stack))
  | @havocInvoke s m f callee result _ _ _ _ _ called _ enter resume =>
    intro t eq act
    have child := enter m rfl act.ancestor (Or.inr act.current)
    have next := act.preserve (ProcInstr.frame called m rfl).keys (ProcInstr.stack called)
    exact child.trans (resume t eq next)
  | exit0 read =>
    intro copied t eq act
    subst eq
    rw [copied] at read
    exact loader act.foreign read
  | exitErr _ => intro _ t eq; cases eq
  | fault => intro _ t eq; cases eq
  | invCompute _ => intro _ t eq; cases eq
  | load _ _ ih => exact ih
  | loadFail _ => intro _ t eq; cases eq
  | @store c s m addr bs _ _ _ stored _ ih =>
    intro copied t eq act
    have table := copied_store copied stored
    have next : ForeignFrame B m.ts c.frame := table ▸ act
    simpa only [table] using ih copied t eq next
  | storeFail _ => intro _ t eq; cases eq
  | unregistered _ => intro _ t eq; cases eq
  | sys _ step _ ih =>
    intro copied t eq act
    obtain ⟨accts,keys,_,_,stack,_,_,_⟩ := sysStep_accts step
    exact (Protects.of_accounts accts).trans (ih copied t eq (act.preserve keys stack))
  | sysFail _ _ _ _ => intro _ t eq; cases eq
  | remainingComputeUnits _ _ ih => exact ih
  | @cpi c s entered returned req prep child lengths rest fin result ready enteredEq
    called left _ ie ir =>
    intro copied t eq act
    have first := sync copied act.foreign enteredEq
    have ch := Changes.of_updateCallee enteredEq
    have innerAct := act.preserve ch.keys ch.stack
    have childRights := ie child rfl innerAct.ancestor (Or.inr innerAct.current)
    have back := updateCaller_ts left
    have next : ForeignFrame B returned.ts c.frame := by
      rw [back]
      exact innerAct.preserve (ProcInstr.frame called child rfl).keys (ProcInstr.stack called)
    have tail := ir copied t eq next
    rw [back] at tail
    exact first.trans (childRights.trans tail)
  | cpiPrepareFail _ => intro _ t eq; cases eq
  | cpiCalleeSyncFail _ _ => intro _ t eq; cases eq
  | cpiCalleeFail _ _ _ _ => intro _ t eq; cases eq
  | cpiCallerSyncFail _ _ _ _ _ => intro _ t eq; cases eq

/-- A successful foreign callee, including all its native and SBF descendants, cannot debit,
change ownership, write or resize any account owned by its active caller program. New assignments
to that caller have zero data. The comparison starts at the synchronized child's entry table. -/
theorem nested {B : Pubkey} {W : World} {s t : TxState} {f : Frame}
    (copied : W.prof.memConfig = .L) (ordinary : Ids.sysvarOwner ≠ B)
    (caller : s.currentProgram = some B) (different : s.key f.programIdx ≠ B)
    (ran : ProcInstr W s f (.ok t)) : Protects B s t := by
  obtain ⟨g,head,key⟩ : ∃ g, s.stack.head? = some g ∧ s.key g.programIdx = B := by
    cases h : s.stack.head? with
    | none => simp [TxState.currentProgram,h] at caller
    | some g => exact ⟨g,rfl,by simpa [TxState.currentProgram,h] using caller⟩
  have ancestor : OnStack B s := ⟨g,List.mem_of_head? head,key⟩
  exact execution copied ordinary ran t rfl ancestor (Or.inl different)

end Basalt.RuntimeBridge.ExecuteAuthority
