/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger

/-! # Wallet helper correspondence

The signing, store, refusal and payee helpers in `program/src/entry.rs` have the stated return
values and refusal classes under the ledger interpretation.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

/-- The production receipt check has the shell result and preserves the ledger on every return. -/
theorem signed_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (receipt : Ref n)
    (key : Addr) (parts : Slice (Slice U8)) :
    entry.signed (runtime w o slot v) l receipt key parts =
      .ok ((match Shell.signed w (l receipt.idx) key (parts.val.flatMap Slice.val) with
        | .ok valid => .Ok valid
        | .error e => .Err (code e)), l) := by
  by_cases owned : (l receipt.idx).owner = w.program
  · cases binding : w.crypto.binding basalt_core.WALLET_CONTEXT.val
        (w.crypto.sha256 (parts.val.flatMap Slice.val)).val with
    | none =>
      simp [entry.signed, runtime, Shell.signed, owned, binding, fromOption, code,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some b =>
      simp [entry.signed, runtime, Shell.signed, owned, binding, fromOption,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift]
  · simp [entry.signed, runtime, Shell.signed, owned, pure, Except.pure]

/-- Production store has exactly the shell encode result, including unchanged refused bytes. -/
theorem store_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (account : Ref n)
    (vault : basalt_core.Vault) :
    entry.store (runtime w o slot v) l account vault =
      writeResult l (Except.map
        (fun bytes => put l account.idx { l account.idx with data := bytes.val })
        (Shell.store (l account.idx).data vault)) := by
  obtain ⟨⟨written, bytes⟩, encoded⟩ := Basalt.encode_total (l account.idx).data vault
  have hx : extracted (basalt_core.encode (l account.idx).data vault) =
      .ok ⟨(written, bytes), encoded⟩ := by
    generalize hm : basalt_core.encode (l account.idx).data vault = m at encoded ⊢
    cases encoded
    rfl
  cases written with
  | false =>
    have same := Basalt.encode_false_no_write _ _ _ encoded
    subst bytes
    have unchanged : put l account.idx
        { l account.idx with data := (l account.idx).data } = l := by
      funext i
      by_cases hi : i = account.idx
      · subst i; simp
      · simp [hi]
    simp [entry.store, runtime, encoded, Shell.store, hx, writeResult, code,
      core.result.Result.Insts.CoreOpsTry.branch, unchanged, Bind.bind, Except.bind,
      Except.map]
  | true =>
    simp [entry.store, runtime, encoded, Shell.store, hx, writeResult,
      core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Except.bind, pure, Except.pure,
      Except.map]

/-- Every refusal of a core decision reaches the translated handler with its original code. -/
theorem refuse_result (e : basalt_core.Refusal) : entry.refuse e = .ok (code (Shell.refuse e)) := by
  cases e <;> first | rfl | simp only [entry.refuse, entry.INVALID_SIGNATURE, Shell.refuse, code]

/-- The payment account checks run before loading the vault. -/
theorem payee_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (first : Option (Fin n)) (l : Ledger n) (v r : Ref n) :
    entry.payee (runtime w o slot first) l v r = .ok
      (if v.writable = true ∧ r.writable = true ∧ (l r.idx).executable = false then .Ok ()
       else .Err .InvalidArgument) := by
  cases hv : v.writable <;> cases hr : r.writable <;> cases he : (l r.idx).executable <;>
    simp [entry.payee, runtime, hv, hr, he]

/-- An acting sponsor needs the signer privilege of its own account reference. -/
theorem sponsor_signs_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (sponsor : Ref n) :
    entry.sponsor_signs (runtime w o slot first) l sponsor = .ok
      (if sponsor.signer = true then .Ok () else .Err .MissingRequiredSignature) := by
  cases h : sponsor.signer <;> simp [entry.sponsor_signs, runtime, h]

/-- The data store followed by both balance writes produces the payment ledger. -/
theorem paid_ledger {n : Nat} (l : Ledger n) (v r : Ref n) (p : basalt_core.Paid)
    (data : Slice U8) (distinct : v.idx ≠ r.idx) :
    (let stored := put l v.idx { l v.idx with data }
     let debited := put stored v.idx { stored v.idx with lamports := p.vault.lamports }
     put debited r.idx { debited r.idx with lamports := p.recipient_lamports }) =
      paymentLedger l v r p data := by
  funext i
  by_cases hr : i = r.idx
  · subst i
    simp [paymentLedger, distinct.symm]
  · by_cases hv : i = v.idx
    · subst i
      simp [paymentLedger, distinct]
    · simp [paymentLedger, hv, hr]

end Basalt.EntryLedger
