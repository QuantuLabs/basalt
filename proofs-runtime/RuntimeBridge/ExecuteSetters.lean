/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteAuthority

/-! # Ownership checks of direct runtime setters

Both clauses of the external-call ownership relation follow from the five concrete operations
in BorrowedAccount, including an opaque builtin's setter API.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteAuthority

/-- Equal account arrays preserve all protected accounts. -/
theorem Protects.of_accounts {p : Pubkey} {s t : TxState} (eq : t.accts =
    s.accts) : Protects p s t := by
  intro i
  simp only [TxState.acct,eq]
  exact Protection.refl _ _

/-- Protection composes by transaction index. -/
theorem Protects.trans {p : Pubkey} {a b d : TxState} (x : Protects p a b)
    (y : Protects p b d) : Protects p a d := fun i => (x i).trans (y i)

/-- Holding the same owner rules out a new assignment, so only protected bytes and funds matter. -/
private theorem stable {p : Pubkey} {a b : Account} (owner : b.owner = a.owner)
    (kept : a.owner = p → b.data = a.data ∧ a.lamports ≤ b.lamports) : Protection p a b :=
  ⟨fun old => ⟨owner,kept old⟩,fun no yes => (no (owner.symm.trans yes)).elim⟩

/-- A runtime permission to change data identifies its current owner as the setter program. -/
private theorem writer {ts : TxState} {sc : SetterCtx} {n : Nat}
    (h : canDataBeResized ts sc n = .ok ()) : (ts.acct sc.txIdx).owner = sc.program := by
  simpa only [SetterCtx.owned,beq_iff_eq] using canDataBeChanged_owned (canDataBeResized_changed h)

/-- The direct lamport setter cannot debit an account owned by a different program. -/
private theorem lamport {p : Pubkey} {ts out : TxState} {sc : SetterCtx} {v : Nat}
    (external : sc.program ≠ p) (h : setLamports ts sc v = .ok out) :
    Protection p (ts.acct sc.txIdx) (out.acct sc.txIdx) := by
  unfold setLamports at h
  split at h
  · rename_i hi
    split at h
    · contradiction
    · rename_i allowed
      split at h
      · contradiction
      · split at h
        · cases h; exact Protection.refl _ _
        · cases h
          change Protection p _ ((ts.setAcct sc.txIdx {ts.acct sc.txIdx with lamports :=
            v}).acct sc.txIdx)
          rw [TxState.acct_setAcct_self _ _ _ hi]
          refine stable (a := ts.acct sc.txIdx) (b := {ts.acct sc.txIdx with lamports := v}) rfl ?_
          intro old
          refine ⟨rfl, Nat.le_of_not_gt fun debit => allowed ⟨?_, debit⟩⟩
          simpa [SetterCtx.owned,old] using Ne.symm external
  · contradiction

/-- Changing the direct data slice succeeds only for its owner. -/
private theorem data {p : Pubkey} {ts out : TxState} {sc : SetterCtx} {bytes : Bytes}
    (external : sc.program ≠ p) (h : setDataFromSlice ts sc bytes = .ok out) :
    Protection p (ts.acct sc.txIdx) (out.acct sc.txIdx) := by
  unfold setDataFromSlice at h
  split at h
  · rename_i hi
    split at h
    · contradiction
    · rename_i passed
      cases h
      change Protection p _ ((ts.setAcct sc.txIdx {ts.acct sc.txIdx with data :=
        bytes}).acct sc.txIdx)
      rw [TxState.acct_setAcct_self _ _ _ hi]
      exact stable rfl fun old => (external ((writer passed).symm.trans old)).elim
  · contradiction

/-- The nontrivial direct resize is restricted to the owner of the input account. -/
private theorem resize {p : Pubkey} {ts out : TxState} {sc : SetterCtx} {n : Nat}
    (external : sc.program ≠ p) (h : setDataLength ts sc n = .ok out) :
    Protection p (ts.acct sc.txIdx) (out.acct sc.txIdx) := by
  unfold setDataLength at h
  split at h
  · rename_i hi
    split at h
    · contradiction
    · rename_i passed
      split at h
      · cases h; exact Protection.refl _ _
      · cases h
        change Protection p _ ((ts.setAcct sc.txIdx {ts.acct sc.txIdx with
          data := resizeZero (ts.acct sc.txIdx).data n}).acct sc.txIdx)
        rw [TxState.acct_setAcct_self _ _ _ hi]
        exact stable rfl fun old => (external ((writer passed).symm.trans old)).elim
  · contradiction

/-- A changed owner belongs to the old owner’s setter and can be installed only on zero data. -/
private theorem owner {p : Pubkey} {ts out : TxState} {sc : SetterCtx} {o : Pubkey}
    (external : sc.program ≠ p) (h : setOwner ts sc o = .ok out) :
    Protection p (ts.acct sc.txIdx) (out.acct sc.txIdx) := by
  unfold setOwner at h
  split at h
  · rename_i hi
    split at h
    · contradiction
    · rename_i owned
      split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i zero
          split at h
          · cases h; exact Protection.refl _ _
          · cases h
            rw [TxState.acct_setAcct_self _ _ _ hi]
            have own : (ts.acct sc.txIdx).owner = sc.program := by
              simpa [SetterCtx.owned] using owned
            exact ⟨fun old => (external (own.symm.trans old)).elim,fun _ _ => by simpa using zero⟩
  · contradiction

/-- A change to the executable bit alone retains the owner, bytes, and balance. -/
private theorem executable {p : Pubkey} {ts out : TxState} {sc : SetterCtx} {r : RentParams}
    {b : Bool} (h : setExecutable ts r sc b = .ok out) :
    Protection p (ts.acct sc.txIdx) (out.acct sc.txIdx) := by
  unfold setExecutable at h
  split at h
  · rename_i hi
    repeat' first | split at h | contradiction
    all_goals cases h
    · exact Protection.refl _ _
    · rw [TxState.acct_setAcct_self _ _ _ hi]
      exact stable rfl fun _ => ⟨rfl,Nat.le_refl _⟩
  · contradiction

/-- Each of the actual five successful runtime setters protects every account of the foreign
owner and requires zero data for new assignments to that owner. -/
theorem setter {p : Pubkey} {ts out : TxState} {sc : SetterCtx} {r : RentParams} {op : SetterOp}
    (external : sc.program ≠ p) (h : applySetter r op ts sc = .ok out) : Protects p ts out := by
  intro i
  by_cases hit : i = sc.txIdx
  · subst i
    cases op with
    | lamports _ => exact lamport external h
    | dataFromSlice _ => exact data external h
    | dataLength _ => exact resize external h
    | owner _ => exact owner external h
    | executable _ => exact executable h
  · rw [(applySetter_step h).other i hit]
    exact Protection.refl _ _

end Basalt.RuntimeBridge.ExecuteAuthority
