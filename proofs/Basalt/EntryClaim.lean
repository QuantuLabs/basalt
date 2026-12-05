/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryAccess
import Basalt.EntryParse
import Basalt.EntryLoad
import Basalt.EntryRent

/-! # Plan claim correspondence

Relates the translated claim handler to the account-ledger claim, including refusal classes,
encoded vault data and payment balances. SBF execution is outside these equalities.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- The extracted branches share a simp list for their Rust result and ledger equations.
set_option linter.unusedSimpArgs false in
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
    simp [Shell.walletClaim, Shell.observe_error parsed, parsed,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map]
  | ok f =>
    rcases f with ⟨amount, nonce, next⟩
    simp only [Shell.walletClaim, Shell.observe_of_ok parsed, parsed, uncurry_apply_pair,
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
        have sizes := ((Basalt.decode_accepts_iff _).mp ⟨x.record, x.decoded⟩).1
        have bound : 128 + (l vault.idx).data.len.val ≤ U64.max := by
          change 128 + (l vault.idx).data.length ≤ U64.max
          rw [U64.max_eq]
          omega
        have rent_eq := rent_floor_result w o slot first l (l vault.idx).data.len bound
        simp only [loaded, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
        rw [scope_eq]
        simp only [store_result]
        obtain ⟨message, message_eq⟩ := Basalt.pay_message_total x.scope
          (w.addr recipient.idx) amount nonce x.vault.expiry next
        simp only [Shell.extracted_ok message_eq, uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
        simp only [
          show (runtime w o slot first).address l recipient = .ok (w.addr recipient.idx) from rfl,
          show (runtime w o slot first).lamports l recipient = .ok (l recipient.idx).lamports from rfl,
          show (runtime w o slot first).data_len l vault = .ok (l vault.idx).data.len from rfl,
          vault_eq, message_eq, uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
        rw [rent_eq]
        simp only [runtime, vault_eq, message_eq, rent_eq,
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
            refuse_result, Shell.decision_error answer_eq, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map, paymentAt,
              answer_eq, pure, Except.pure]
        | Ok paid =>
          simp only [Shell.decision_ok answer_eq, core.result.Result.map_err,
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
