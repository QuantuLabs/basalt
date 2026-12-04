/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryAccess
import Basalt.EntryLoad
import Basalt.EntryParse
import Basalt.ShellWitness

/-! # Withdrawal on the account ledger

The result of `program/src/entry.rs::withdraw` includes the vault write and both balances.
The loader's duplicate check gives the separation of the two payment accounts.
The instruction source is pinned at SHA-256 prefix 17235294f2dd.
-/

open Aeneas Aeneas.Std Result Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

private theorem observe_error {α : Type} {m : Res α} {e : Err} (h : m = .error e) :
    observe m = .error e := by cases h; rfl

private theorem result_cases {α : Type} (m : Res α) :
    (∃ e, m = .error e) ∨ ∃ a, m = .ok a := by
  cases m with
  | error e => exact .inl ⟨e, rfl⟩
  | ok a => exact .inr ⟨a, rfl⟩

private theorem extracted_ok {α : Type} {m : Result α} {v : α} (h : m = .ok v) :
    Shell.extracted m = .ok ⟨v, h⟩ := by cases h; rfl

private theorem decision_ok {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {v : α} (h : m = .ok (.Ok v)) : Shell.decision m = .ok ⟨v, h⟩ := by cases h; rfl

private theorem decision_err {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {e : basalt_core.Refusal} (h : m = .ok (.Err e)) :
    Shell.decision m = .error (Shell.refuse e) := by cases h; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
/-- Withdrawal returns the same refusal or the same full ledger as its account transition. -/
theorem withdraw_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (v r t : Ref n) (fields : Slice U8)
    (distinct : v.idx ≠ r.idx) :
    outcome false (entry.withdraw (runtime w o slot first) l v r t fields) =
      Except.map Withdrawn.ledger (walletWithdraw w l slot v r t fields.val) := by
  by_cases len : fields.val.length = 24
  · obtain ⟨a, k, e, parsed⟩ := withdraw_fields_exist fields.val len
    obtain ⟨size, s₁, s₂, s₃, b₁, u₁, b₂, u₂, b₃, u₃⟩ := withdraw_fields_reads _ _ _ _ parsed
    have sx := Fixture.observe_of_ok parsed
    simp only [entry.withdraw, size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      b₁, b₂, b₃, u₁, u₂, u₃, core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair, bind_ok, payee_result, walletWithdraw, sx, Bind.bind, Except.bind]
    by_cases allowed : v.writable = true ∧ r.writable = true ∧ (l r.idx).executable = false
    · simp only [ite_eq_left allowed, check, dite_eq_left allowed, uncurry_apply_pair, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, Except.bind, load_result]
      cases hl : Shell.load w l v.idx with
      | error err =>
        simp [hl, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Except.map, Except.bind]
      | ok x =>
        obtain ⟨msg, hm⟩ := Basalt.withdraw_message_total x.scope (w.addr r.idx) a k e
        have hmx := extracted_ok hm
        simp only [hl, uncurry_apply_pair, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          Bind.bind, Except.bind]
        rw [loaded_scope_result]
        simp only [signed_result, store_result, hmx, uncurry_apply_pair, bind_ok,
          Bind.bind, Except.bind]
        simp only [runtime, loadedRecord, hm, lift, core.result.Result.Insts.CoreOpsTry.branch,
          Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Slice.len_val, uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
        rcases result_cases (Shell.signed w (l t.idx) x.record.key msg.val) with
          ⟨err, hs⟩ | ⟨valid, hs⟩
        · simp [observe_error hs, hs, Except.bind, Except.map, uncurry_apply_pair,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from]
        ·
          have hso := Fixture.observe_of_ok hs
          obtain ⟨answer, ha⟩ := Basalt.wallet_withdraw_total x.vault (paymentAt w l v r a k)
            e slot valid
          simp only [paymentAt] at ha
          simp only [hso, hs, paymentAt, core.result.Result.Insts.CoreOpsTry.branch,
            uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
          cases answer with
          | Err reason =>
            have hd := decision_err ha
            simp [hs, hso, hd, Except.bind, Except.map, uncurry_apply_pair,
              paymentAt, ha, core.result.Result.map_err, refuse_result,
              P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from]
          | Ok paid =>
            have hd := decision_ok ha
            simp only [hd, ha, core.result.Result.map_err,
              core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok,
              Bind.bind, Except.bind]
            cases ht : Shell.store (l v.idx).data paid.vault with
            | error err =>
              simp [hs, hso, hd, Except.bind, Except.map, uncurry_apply_pair,
                paymentAt, ha, core.result.Result.map_err, store_result, ht, writeResult,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from]
            | ok bytes =>
              simp only [ht, writeResult, core.result.Result.Insts.CoreOpsTry.branch,
                uncurry_apply_pair, bind_ok, Bind.bind, Except.bind, Except.map,
                pure, Except.pure, Withdrawn.ledger, outcome_ok]
              exact congrArg Except.ok (paid_ledger l v r paid bytes.val distinct)
    · simp [allowed, check, Except.map, Except.bind,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, errorClass]
  · have sh := withdraw_fields_length_refusal fields.val len
    have rust := withdraw_length_refusal (runtime w o slot first) l v r t fields len
    simp [rust, walletWithdraw, observe_error sh, Except.map, Bind.bind, Except.bind, errorClass]

end Basalt.EntryLedger
