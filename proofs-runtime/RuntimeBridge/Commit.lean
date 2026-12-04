/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Solanalib.Runtime
import Mathlib.Data.List.Nodup

/-! # The bank boundary

The effect of `close` in `program/src/lib.rs` (2d148fe1) is saved by transaction
index. The bank examines the final balance, after all instructions. On failure it
uses the validated payer and, when present, the advanced durable nonce.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge

/-- At a unique message key the bank applies its own save predicate to the last
execution state. A saved zero disappears, a saved positive record is stored in full,
and an unsaved account retains its previous bank value. -/
theorem commit_at (B : BankEnv) (tx : Tx) (old : Accounts) (post : TxState)
    (i : Fin tx.message.keys.length) (unique : tx.message.keys.Nodup) :
    commitSuccess B tx old post (tx.message.keys.get i) =
      if savesAccount B tx post i.val then
        if (post.acct i.val).lamports = 0 then none else some (post.acct i.val)
      else old (tx.message.keys.get i) := by
  let ks := tx.message.keys
  let key := ks.get i
  let value := if (post.acct i.val).lamports = 0 then none else some (post.acct i.val)
  let step := fun (bank : Accounts) (j : Nat) =>
    if savesAccount B tx post j then storeAccount bank (ks.getD j default) (post.acct j) else bank
  have one (bank : Accounts) (j : Nat) (hj : j < ks.length) :
      step bank j key = if j = i.val ∧ savesAccount B tx post i.val then value else bank key := by
    have readKey : ks.getD j default = ks.get ⟨j, hj⟩ := by
      simp [List.getD_eq_getElem?_getD, hj]
    by_cases same : j = i.val
    · subst j
      simp only [step, readKey]
      cases hs : savesAccount B tx post i.val <;> simp [storeAccount, key, value]
    · have diff : key ≠ ks.get ⟨j, hj⟩ :=
        fun e => same (congrArg Fin.val (unique.get_inj_iff.mp e)).symm
      simp only [step, readKey, same, false_and, ite_false]
      cases hs : savesAccount B tx post j <;> simp only [Bool.false_eq_true, ite_false,
        ite_true, storeAccount, ite_eq_right diff]
  have fold (js : List Nat) (bank : Accounts) (valid : ∀ j ∈ js, j < ks.length) :
      js.foldl step bank key = if i.val ∈ js ∧ savesAccount B tx post i.val then value
        else bank key := by
    induction js generalizing bank with
    | nil => simp
    | cons j js ih =>
      rw [List.foldl_cons, ih _ (fun x mem => valid x (List.mem_cons_of_mem _ mem)),
        one bank j (valid j (List.mem_cons_self ..))]
      by_cases saved : savesAccount B tx post i.val <;>
        by_cases hit : j = i.val <;> simp [saved, hit, eq_comm] at *
  have result := fold (List.range ks.length) old (fun _ => List.mem_range.mp)
  have hi : i.val < ks.length := i.isLt
  change (List.range ks.length).foldl step old key =
    if savesAccount B tx post i.val then value else old key
  simpa only [List.mem_range, hi, true_and] using result

/-- On a processing failure ordinary application keys keep their pretransaction records,
even if earlier instructions had already run. -/
theorem refusal_keeps_account {B : BankEnv} {tx : Tx} {old new : Accounts} {out : TxOutcome}
    (processed : ProcTx B old tx new out) (failed : out ≠ .executed (.ok ())) (k : Pubkey)
    (payer : k ≠ tx.payerKey) (nonce : ∀ a account,
      validateNonce B old tx = .ok (some (a, account)) → k ≠ a) : new k = old k := by
  have rollback (pay : Account) (non : Option (Pubkey × Account))
      (checked : validateNonce B old tx = .ok non) :
      commitRollback tx old pay non k = old k := by
    cases non with
    | none => simp [commitRollback, storeAccount, payer]
    | some pair =>
      rcases pair with ⟨a, account⟩
      have off := nonce a account checked
      by_cases same : a = tx.payerKey <;> simp [commitRollback, same, storeAccount, payer, off]
  cases processed with
  | rejected | nonceRejected | payerRejected => rfl
  | loadFailed _ h _ _ => exact rollback _ _ h
  | executedOk => exact False.elim (failed rfl)
  | executedErr _ h _ _ _ => exact rollback _ _ h

/-- Refusal can leave a different payer balance. The rollback helper retains one
lamport from a validated payer where the stored pretransaction balance was two. -/
theorem Fixtures.rollback_payer_witness (tx : Tx) :
    let old : Accounts := fun _ => some { Account.missing with lamports := 2 }
    (commitRollback tx old { Account.missing with lamports := 1 } none tx.payerKey).map
      Account.lamports = some 1 ∧ (old tx.payerKey).map Account.lamports = some 2 := by
  simp [commitRollback, storeAccount]

end Basalt.RuntimeBridge
