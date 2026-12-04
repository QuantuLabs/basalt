/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryAccess
import Basalt.EntryParse
import Basalt.EntryLoad

/-! # Production claim correspondence

The translated `program/src/entry.rs::claim` at source 17235294f2dd agrees with the
account-ledger claim, including refusals and payment updates. SBF execution is outside this result.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false in
private theorem observed_ok {α : Type} {m : Res α} {a : α} (h : m = .ok a) :
    observe m = .ok ⟨a, h⟩ := by cases h; rfl

set_option autoImplicit false in
private theorem observed_error {α : Type} {m : Res α} {e : Err} (h : m = .error e) :
    observe m = .error e := by cases h; rfl

set_option autoImplicit false in
private theorem extracted_ok {α : Type} {m : Result α} {a : α} (h : m = .ok a) :
    extracted m = .ok ⟨a, h⟩ := by cases h; rfl

set_option autoImplicit false in
private theorem decision_ok {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {a : α} (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl

set_option autoImplicit false in
private theorem decision_error {α : Type}
    {m : Result (core.result.Result α basalt_core.Refusal)} {e : basalt_core.Refusal}
    (h : m = .ok (.Err e)) : decision m = .error (Shell.refuse e) := by cases h; rfl

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem claim_result_of_helpers {n : Nat} (w : World n) {c : Callee n}
    (o : Oracle w c) (slot : U64) (first : Option (Fin n)) (l : Ledger n)
    (vault recipient : Ref n) (fields : Slice U8) (distinct : vault.idx ≠ recipient.idx)
    (toLoaded : Shell.Loaded w l vault.idx → entry.Loaded)
    (parse_eq : entry.plan_fields fields = .ok (match Shell.planFields fields.val with
      | .ok f => .Ok f | .error e => .Err (code e)))
    (load_eq : entry.load (runtime w o slot first) l vault = .ok
      (match Shell.load w l vault.idx with
        | .ok x => (.Ok (toLoaded x), l) | .error e => (.Err (code e), l)))
    (vault_eq : ∀ x, (toLoaded x).vault = x.vault)
    (scope_eq : ∀ x, entry.Loaded.scope (runtime w o slot first) (toLoaded x) l vault =
      .ok x.scope) :
    outcome false (entry.claim (runtime w o slot first) l vault recipient fields) =
      Except.map Shell.Claimed.ledger (Shell.walletClaim w l slot vault recipient fields.val) := by
  unfold entry.claim
  rw [parse_eq]
  cases parsed : Shell.planFields fields.val with
  | error e =>
    simp [Shell.walletClaim, observed_error parsed, parsed,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map]
  | ok f =>
    rcases f with ⟨amount, nonce, next⟩
    simp only [Shell.walletClaim, observed_ok parsed, parsed, uncurry_apply_pair,
      bind_ok, Bind.bind, Except.bind]
    rw [payee_result]
    by_cases writable : vault.writable = true ∧ recipient.writable = true ∧
        (l recipient.idx).executable = false
    · simp only [ite_eq_left writable, check, dite_eq_left writable,
        core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok,
          Bind.bind, Except.bind]
      rw [load_eq]
      cases loaded : Shell.load w l vault.idx with
      | error e =>
        simp [loaded, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map]
      | ok x =>
        simp only [loaded, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
        rw [scope_eq]
        simp only [store_result]
        obtain ⟨message, message_eq⟩ := Basalt.pay_message_total x.scope
          (w.addr recipient.idx) amount nonce x.vault.expiry next
        simp only [extracted_ok message_eq, uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
        simp only [runtime, vault_eq, message_eq,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok,
          Bind.bind, Except.bind]
        simp only [paymentAt]
        obtain ⟨answer, answer_eq⟩ := Basalt.wallet_claim_total x.vault
          (paymentAt w l vault recipient amount nonce) next slot
          (w.crypto.sha256 message.val)
        simp only [paymentAt] at answer_eq
        simp only [lift, Array.val_to_slice, Array.make_val, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Slice.len_val, answer_eq,
          uncurry_apply_pair, bind_ok]
        cases answer with
        | Err e =>
          simp [core.result.Result.map_err,
            P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
            refuse_result, decision_error answer_eq, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map, paymentAt,
              answer_eq, pure, Except.pure]
        | Ok paid =>
          simp only [decision_ok answer_eq, core.result.Result.map_err,
            core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok,
          Bind.bind, Except.bind]
          cases stored : Shell.store (l vault.idx).data paid.vault with
          | error e =>
            simp [stored, writeResult, core.result.Result.map_err, decision, extracted,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map, paymentAt,
              answer_eq, pure, Except.pure]
          | ok data =>
            simp only [stored, writeResult, core.result.Result.Insts.CoreOpsTry.branch,
              uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map,
              pure, Except.pure, Shell.Claimed.ledger, outcome_ok]
            exact congrArg Except.ok (paid_ledger l vault recipient paid data.val distinct)
    · simp [writable, check, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map, code, errorClass]

set_option autoImplicit false in
/-- The production claim equals the account-ledger claim on every return and refusal.
The instruction slice is representable and the vault and recipient have distinct positions. -/
theorem claim_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (vault recipient : Ref n)
    (fields : Slice U8) (distinct : vault.idx ≠ recipient.idx) :
    outcome false (entry.claim (runtime w o slot first) l vault recipient fields) =
      Except.map Shell.Claimed.ledger
        (Shell.walletClaim w l slot vault recipient fields.val) := by
  apply claim_result_of_helpers w o slot first l vault recipient fields distinct loadedRecord
  · exact plan_fields_code fields
  · exact load_result w o slot first l vault
  · intro x; rfl
  · exact loaded_scope_result w o slot first l vault

set_option autoImplicit false in
/-- Two account positions satisfy the claim account-separation premise. -/
theorem claim_distinct_witness :
    (⟨0, true, false⟩ : Ref 2).idx ≠ (⟨1, true, false⟩ : Ref 2).idx := by decide

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
/-- The production claim refuses empty fields before observing account state. -/
theorem claim_empty_refused {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (vault recipient : Ref n) :
    outcome false (entry.claim (runtime w o slot first) l vault recipient
      (Aeneas.Std.Array.empty U8).to_slice) = .error .instruction := by
  unfold entry.claim
  rw [plan_fields_empty_refused]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    outcome, errorClass]
  rfl


end Basalt.EntryLedger
