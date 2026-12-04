/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.PaymentReadBack

/-! # Account authority at an external call

A foreign program can credit an account of the protected owner. Its successful direct changes
preserve that account's owner and bytes. A new assignment to the protected owner has zero data.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteAuthority

/-- The two ownership clauses that survive a sequence of operations by other programs. -/
structure Protection (pid : Pubkey) (a b : Account) : Prop where
  owned : a.owner = pid → b.owner = a.owner ∧ b.data = a.data ∧ a.lamports ≤ b.lamports
  assigned : a.owner ≠ pid → b.owner = pid → isZeroed b.data = true

/-- An unchanged account satisfies both ownership clauses. -/
theorem Protection.refl (p : Pubkey) (a : Account) : Protection p a a :=
  ⟨fun _ => ⟨rfl,rfl,Nat.le_refl _⟩,fun no yes => (no yes).elim⟩

/-- An assignment during an earlier step retains its zero data throughout later foreign calls. -/
theorem Protection.trans {p : Pubkey} {a b d : Account} (first : Protection p a b)
    (last : Protection p b d) : Protection p a d := by
  constructor
  · intro old
    obtain ⟨bo,bd,bl⟩ := first.owned old
    obtain ⟨own,bytes,balance⟩ := last.owned (bo.trans old)
    exact ⟨own.trans bo,bytes.trans bd,Nat.le_trans bl balance⟩
  · intro no yes
    by_cases mid : b.owner = p
    · rw [(last.owned mid).2.1]
      exact first.assigned no mid
    · exact last.assigned mid yes

/-- Every account meets the two ownership clauses between the indicated transaction tables. -/
def Protects (p : Pubkey) (ts out : TxState) : Prop :=
  ∀ i, Protection p (ts.acct i) (out.acct i)

/-- A successful complete copied ABI-v1 loader record derives debit, owner, data and resize
restrictions for a non-owner and the zero-data condition for any new assignment. -/
theorem direct_readback {ts out : TxState} {pid len : Nat} {ia : InstrAcct} {v : BufVals}
    {release : Release} (valid : ia.txIdx < ts.accts.length) (whole : v.data.length = v.postLen)
    (read : readBackAcct .v1 .L ts (setterCtxOf ts pid ia release) v len = .ok out) :
    let a := ts.acct ia.txIdx
    let b := out.acct ia.txIdx
    (a.owner ≠ ts.key pid → b.owner = a.owner ∧ b.data = a.data ∧
      b.data.length = a.data.length ∧ a.lamports ≤ b.lamports) ∧
    (b.owner ≠ a.owner → a.owner = ts.key pid ∧ ia.writable = true ∧ isZeroed b.data = true) := by
  have legal := readback_permissions valid whole read
  dsimp only
  have effect : out.acct ia.txIdx = applied (ts.acct ia.txIdx) v :=
    (readback_account valid whole read).1
  rw [effect]
  change (_ → v.owner = _ ∧ v.data = _ ∧ v.data.length = _ ∧ _ ≤ v.lamports) ∧
    (v.owner ≠ _ → _ ∧ _ ∧ isZeroed v.data = true)
  constructor
  · intro foreign
    have data := legal.data.elim id fun h => (foreign h.2).elim
    refine ⟨legal.owner.elim id (fun h => (foreign h.1).elim), data, congrArg List.length data, ?_⟩
    rcases legal.lamports with same | ⟨_,own | credit⟩
    · exact Nat.le_of_eq same.symm
    · exact (foreign own).elim
    · exact credit
  · intro changed
    exact legal.owner.resolve_left changed

end Basalt.RuntimeBridge.ExecuteAuthority
