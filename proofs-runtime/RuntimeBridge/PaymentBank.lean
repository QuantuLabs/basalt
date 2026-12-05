/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Representation
import RuntimeBridge.Commit
import Basalt.ShellLedger

/-! # Payment rent and committed vault presence

Connects successful withdrawal and claim exits to rent coverage at the actual vault allocation
length. In represented committed traces, an enrolled vault stays positive even under zero
modeled rent and remains present at bank commit when it was already present or is selected for
saving, with aligned unique message keys.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge

variable {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {slot : U64}
  {v r t sponsor : Shell.Ref n} {post : TxState} {p : Profile}

/-- A represented positive vault covers the effective floor at its actual runtime data length. -/
private theorem cell_rent {c : Shell.Cell} {a : Account} (rep : CellRep c a)
    (rent : 0 < c.lamports.val ∧ (w.rent c.data.length).val ≤ c.lamports.val) :
    0 < a.lamports ∧ (w.rent a.data.length).val ≤ a.lamports := by
  have len : a.data.length = c.data.length := by
    simpa [Slh.bytes] using congrArg List.length rep.data
  simpa only [len, rep.balance] using rent

/-- A represented withdrawal covers the program-computed floor at its actual exit allocation. -/
theorem withdraw_exit_rent (x : Shell.Withdrawn w l slot v r t sponsor) (d : v.idx ≠ r.idx)
    (rep : Represents w x.ledger post) :
    0 < (post.acct v.idx.val).lamports ∧
      (w.rent (post.acct v.idx.val).data.length).val ≤ (post.acct v.idx.val).lamports :=
  cell_rent (rep.cell _) (x.exit_rent d)

/-- A represented claim covers the program-computed floor at its actual exit allocation. -/
theorem claim_exit_rent (x : Shell.Claimed w l slot v r) (d : v.idx ≠ r.idx)
    (rep : Represents w x.ledger post) :
    0 < (post.acct v.idx.val).lamports ∧
      (w.rent (post.acct v.idx.val).data.length).val ≤ (post.acct v.idx.val).lamports :=
  cell_rent (rep.cell _) (x.exit_rent d)

/-- Mathematical withdrawal reserve coverage follows when the actual effective floor agrees. -/
theorem withdraw_exit_reserve (x : Shell.Withdrawn w l slot v r t sponsor) (d : v.idx ≠ r.idx)
    (rep : Represents w x.ledger post)
    (floor : (w.rent (post.acct v.idx.val).data.length).val =
      p.rent.minBalance (post.acct v.idx.val).data.length) :
    0 < (post.acct v.idx.val).lamports ∧
      p.rent.minBalance (post.acct v.idx.val).data.length ≤ (post.acct v.idx.val).lamports := by
  simpa only [floor] using withdraw_exit_rent x d rep

/-- Mathematical claim reserve coverage follows when the actual effective floor agrees. -/
theorem claim_exit_reserve (x : Shell.Claimed w l slot v r) (d : v.idx ≠ r.idx)
    (rep : Represents w x.ledger post)
    (floor : (w.rent (post.acct v.idx.val).data.length).val =
      p.rent.minBalance (post.acct v.idx.val).data.length) :
    0 < (post.acct v.idx.val).lamports ∧
      p.rent.minBalance (post.acct v.idx.val).data.length ≤ (post.acct v.idx.val).lamports := by
  simpa only [floor] using claim_exit_rent x d rep

/-- After a represented committed trace from a positive enrolled vault, aligned unique transaction
keys and either an existing bank record or a save decision ensure a positive final vault and bank
presence, with the full final account stored when saved. -/
theorem committed_vault_present {c : Shell.Callee n} {out : Shell.Ledger n}
    (trace : Shell.CommittedTrace w c l out) (rep : Represents w out post)
    (i : Fin n) (record : basalt_core.Record) (owned : (l i).owner = w.program)
    (decoded : basalt_core.decode (l i).data = .ok (some record)) (funded : 0 < (l i).lamports.val)
    (B : BankEnv) (tx : Tx) (old : Accounts)
    (aligned : tx.message.keys = post.keys) (unique : tx.message.keys.Nodup)
    (present : (old (pubkey (w.addr i))).isSome ∨ savesAccount B tx post i.val = true) :
    0 < (post.acct i.val).lamports ∧
      (commitSuccess B tx old post (pubkey (w.addr i))).isSome ∧
      (savesAccount B tx post i.val = true →
        commitSuccess B tx old post (pubkey (w.addr i)) = some (post.acct i.val)) := by
  have positive : 0 < (post.acct i.val).lamports :=
    (rep.cell i).balance.symm ▸ (trace.vault_persists i record owned decoded).positive funded
  have hi : i.val < tx.message.keys.length := by rw [aligned, rep.keyCount]; exact i.isLt
  let j : Fin tx.message.keys.length := ⟨i.val, hi⟩
  have key : tx.message.keys.get j = pubkey (w.addr i) := by
    rw [← rep.key i]
    simp [TxState.key, ← aligned, List.getD_eq_getElem?_getD, j, hi]
  have committed := commit_at B tx old post j unique
  rw [key] at committed
  change commitSuccess B tx old post (pubkey (w.addr i)) =
    (if savesAccount B tx post i.val then
      if (post.acct i.val).lamports = 0 then none else some (post.acct i.val)
    else old (pubkey (w.addr i))) at committed
  rw [ite_eq_right (Nat.ne_of_gt positive)] at committed
  cases saved : savesAccount B tx post i.val
  · have oldPresent := present.resolve_right (by simp [saved])
    refine ⟨positive, ?_, by simp⟩
    simpa only [committed, saved, Bool.false_eq_true, ite_false] using oldPresent
  · exact ⟨positive, by simp [committed, saved], fun _ => by simpa [saved] using committed⟩

/-- With mainnet base rent, a represented committed trace after enrollment leaves a positive
bank-present vault when transaction keys are aligned and unique and the bank already contains it or
saves it. -/
theorem enrolled_vault_committed {c : Shell.Callee n} {out : Shell.Ledger n}
    {payer system : Shell.Ref n} (x : Shell.Initialized w l payer v system)
    (trace : Shell.CommittedTrace w c x.ledger out) (rep : Represents w out post)
    (price : w.rent 81 = word64 (mainnet.rent.minBalance 81))
    (B : BankEnv) (tx : Tx) (old : Accounts)
    (aligned : tx.message.keys = post.keys) (unique : tx.message.keys.Nodup)
    (present : (old (pubkey (w.addr v.idx))).isSome ∨ savesAccount B tx post v.idx.val = true) :
    0 < (post.acct v.idx.val).lamports ∧
      (commitSuccess B tx old post (pubkey (w.addr v.idx))).isSome := by
  obtain ⟨_, _, _, owner, _, decodes⟩ := x.enrollment_record
  have funded : 0 < (x.ledger v.idx).lamports.val := by
    rw [x.vault_effect]
    refine Nat.lt_of_lt_of_le ?_ x.postcheck.2.2
    rw [x.rent_call, price]
    decide
  have kept := committed_vault_present trace rep v.idx _ owner decodes funded B tx old
    aligned unique present
  exact ⟨kept.1, kept.2.1⟩

/-- Enrollment's one-lamport floor gives a surviving bank account under every rent schedule. -/
theorem enrollment_bank_presence {c : Shell.Callee n} {out : Shell.Ledger n}
    {payer system : Shell.Ref n} (x : Shell.Initialized w l payer v system)
    (trace : Shell.CommittedTrace w c x.ledger out) (rep : Represents w out post)
    (B : BankEnv) (tx : Tx) (old : Accounts)
    (aligned : tx.message.keys = post.keys) (unique : tx.message.keys.Nodup)
    (present : (old (pubkey (w.addr v.idx))).isSome ∨ savesAccount B tx post v.idx.val = true) :
    0 < (post.acct v.idx.val).lamports ∧
      (commitSuccess B tx old post (pubkey (w.addr v.idx))).isSome := by
  have funded := (x.vault_persists (Shell.CommittedTrace.nil (w := w) (c := c))).1
  obtain ⟨_, _, _, owner, _, decodes⟩ := x.enrollment_record
  have kept := committed_vault_present trace rep v.idx _ owner decodes funded B tx old
    aligned unique present
  exact ⟨kept.1, kept.2.1⟩

end Basalt.RuntimeBridge
