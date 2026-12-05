/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryAccess
import Basalt.EntryParse
import Basalt.EntryLoad
import Basalt.EntryRent

/-! # Plan authorization correspondence

The translated authorization handler in `program/src/entry.rs` agrees with the account model on
refusal classes and vault bytes after optional growth under the ledger runtime. SBF execution is
a separate boundary.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

section
set_option autoImplicit false
variable {n : Nat}

/-- The runtime resize at the base allocation retains its prefix and adds forty zero bytes. -/
theorem resize_data_base (s : Slice U8) (size : s.length = 81) :
    resizeData s 121#usize = growData s := by
  simp only [Slice.eq_iff]
  simp [resizeData, growData, size, Slice.length, List.take_of_length_le]

/-- The generated authorize tail, beginning at its optional account growth. -/
def authorizeStore (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (a : Ref n)
    (next : basalt_core.Vault) : Result (core.result.Result Unit Code × Ledger n) := do
  if next.extended then
    let size ← (runtime w o slot first).data_len l a
    if size = basalt_core.VAULT_LEN then
      let (r, l') ← (runtime w o slot first).resize l a basalt_core.PLAN_VAULT_LEN
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        entry.store (runtime w o slot first) l' a next
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame Code) residual
        .ok (r, l')
    else entry.store (runtime w o slot first) l a next
  else entry.store (runtime w o slot first) l a next

set_option backward.isDefEq.respectTransparency false in
-- The extracted branches share a simp list for their Rust result and ledger equations.
set_option linter.unusedSimpArgs false in
/-- Optional resize and storage agree with the shell on the refusal class or the complete successful
ledger. -/
theorem authorize_store_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (a : Ref n)
    (next : basalt_core.Vault) :
    outcome false (authorizeStore w o slot first l a next) =
      Except.map (fun bytes => put l a.idx {l a.idx with data := bytes.val})
        (Shell.store (storeInput (l a.idx).data true next) next) := by
  have classify (before : Ledger n) (r : Res (Ledger n)) :
      outcome false (writeResult before r) = r := by
    cases r <;> simp [writeResult]
  have data_len_eq : (runtime w o slot first).data_len l a = .ok (l a.idx).data.len := rfl
  have resize_eq : (runtime w o slot first).resize l a basalt_core.PLAN_VAULT_LEN =
      .ok (.Ok (), put l a.idx
        {l a.idx with data := resizeData (l a.idx).data 121#usize}) := by
    simp only [runtime, basalt_core.PLAN_VAULT_LEN]
  cases he : next.extended with
  | false =>
    rw [show storeInput (l a.idx).data true next = (l a.idx).data by
      simp [storeInput, he]]
    simp [authorizeStore, he, store_result, classify]
  | true =>
    rw [show storeInput (l a.idx).data true next = growData (l a.idx).data by
      simp [storeInput, he]]
    by_cases hs : (l a.idx).data.length = 81
    · have hlen : (l a.idx).data.len = basalt_core.VAULT_LEN := by
        apply UScalar.eq_of_val_eq
        simpa [basalt_core.VAULT_LEN] using hs
      rw [resize_data_base _ hs] at resize_eq
      simp only [authorizeStore, he, data_len_eq, bind_ok, bind_tc_ok, hlen, ↓reduceIte,
        resize_eq, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
      rw [store_result, classify]
      rw [put_here]
      simp only [Except.map]
      cases Shell.store (growData (l a.idx).data) next with
      | error e => rfl
      | ok bytes =>
        dsimp only
        congr 1
        funext i
        by_cases hi : i = a.idx
        · subst i; simp
        · simp [hi]
    · have hlen : (l a.idx).data.len ≠ basalt_core.VAULT_LEN := by
        intro h
        apply hs
        simpa [Slice.length, basalt_core.VAULT_LEN] using congrArg UScalar.val h
      simp only [authorizeStore, he, data_len_eq, bind_ok, bind_tc_ok, hlen, ↓reduceIte]
      rw [store_result, classify]
      rw [show growData (l a.idx).data = (l a.idx).data by
        unfold growData
        rw [dite_eq_right hs]]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- The extracted branches share a simp list for their Rust result and ledger equations.
set_option linter.unusedSimpArgs false in
/-- The extracted authorization handler agrees with the account model given its parse and load correspondences. -/
private theorem authorize_result_of_helpers (w : World n) {c : Callee n}
    (o : Oracle w c) (slot : U64) (first : Option (Fin n)) (l : Ledger n)
    (vault receipt sponsor : Ref n) (fields : Slice U8)
    (toLoaded : Shell.Loaded w l vault.idx → entry.Loaded)
    (parse_eq : entry.plan_fields fields = .ok (match Shell.planFields fields.val with
      | .ok f => .Ok f | .error e => .Err (code e)))
    (load_eq : entry.load (runtime w o slot first) l vault = .ok
      (match Shell.load w l vault.idx with
        | .ok x => (.Ok (toLoaded x), l) | .error e => (.Err (code e), l)))
    (vault_eq : ∀ x, (toLoaded x).vault = x.vault)
    (key_eq : ∀ x, (toLoaded x).key = x.record.key)
    (scope_eq : ∀ x, entry.Loaded.scope (runtime w o slot first) (toLoaded x) l vault =
      .ok x.scope) :
    outcome false (entry.authorize (runtime w o slot first) l vault receipt sponsor fields) =
      Except.map Shell.Authorized.ledger
        (Shell.walletAuthorize w l slot vault receipt sponsor fields.val) := by
  have obs_ok {α : Type} {m : Res α} {a : α} (h : m = .ok a) :
      observe m = .ok ⟨a, h⟩ := by cases h; rfl
  have obs_error {α : Type} {m : Res α} {e : Err} (h : m = .error e) :
      observe m = .error e := by cases h; rfl
  have ext_ok {α : Type} {m : Result α} {a : α} (h : m = .ok a) :
      extracted m = .ok ⟨a, h⟩ := by cases h; rfl
  have dec_ok {m : Result (core.result.Result basalt_core.Vault basalt_core.Refusal)}
      {a : basalt_core.Vault} (h : m = .ok (.Ok a)) :
      decision m = .ok ⟨a, h⟩ := by cases h; rfl
  have dec_error {m : Result (core.result.Result basalt_core.Vault basalt_core.Refusal)}
      {e : basalt_core.Refusal} (h : m = .ok (.Err e)) :
      decision m = .error (Shell.refuse e) := by cases h; rfl
  unfold entry.authorize
  rw [parse_eq]
  cases parsed : Shell.planFields fields.val with
  | error e =>
    simp [Shell.walletAuthorize, obs_error parsed, parsed,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Bind.bind, Except.bind, Except.map]
  | ok f =>
    rcases f with ⟨nonce, expiry, head⟩
    simp only [parsed, observe, Bind.bind, Except.bind,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok, uncurry_apply_pair]
    by_cases writable : vault.writable = true
    · simp only [show (runtime w o slot first).writable l vault = .ok vault.writable from rfl,
        writable, ↓reduceIte, bind_tc_ok, bind_ok, uncurry_apply_pair]
      rw [sponsor_signs_result]
      by_cases sponsorSigner : sponsor.signer = true
      · simp only [sponsorSigner, ↓reduceIte,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok, uncurry_apply_pair]
        rw [load_eq]
        cases loaded : Shell.load w l vault.idx with
        | error e =>
          simp [Shell.walletAuthorize, obs_ok parsed, parsed, writable, sponsorSigner, check, loaded,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            Bind.bind, Except.bind, Except.map]
        | ok x =>
          simp only [loaded, core.result.Result.Insts.CoreOpsTry.branch,
            Bind.bind, Except.bind, bind_tc_ok, bind_ok, uncurry_apply_pair]
          rw [scope_eq]
          have rent_eq := rent_floor_result w o slot first l basalt_core.PLAN_VAULT_LEN
            (by simp [basalt_core.PLAN_VAULT_LEN, U64.max_eq])
          have rentValue : basalt_core.PLAN_VAULT_LEN.val = 121 := by simp [basalt_core.PLAN_VAULT_LEN]
          rw [rentValue] at rent_eq
          obtain ⟨message, message_eq⟩ := Basalt.plan_message_total x.scope (w.addr sponsor.idx) nonce expiry head
          simp only [show (runtime w o slot first).address l sponsor =
              .ok (w.addr sponsor.idx) from rfl, message_eq, bind_tc_ok, bind_ok, uncurry_apply_pair, lift]
          rw [signed_result]
          simp only [key_eq, Array.val_to_slice, Array.make, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          cases signed : Shell.signed w (l receipt.idx) x.record.key message.val with
          | error e =>
            simp [Shell.walletAuthorize, obs_ok parsed, parsed, writable, sponsorSigner, check, loaded, signed,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              Bind.bind, Except.bind, Except.map, obs_error signed, ext_ok message_eq,
              bind_ok, uncurry_apply_pair]
          | ok valid =>
            unfold Shell.walletAuthorize
            simp only [obs_ok parsed, parsed, writable, sponsorSigner, check, ↓reduceDIte, loaded,
              ext_ok message_eq, obs_ok signed, bind_tc_ok, bind_ok, uncurry_apply_pair, Bind.bind,
                Except.bind]
            conv_lhs =>
              simp only [Array.to_slice, Array.make, Array.from_val, Slice.from_val,
                List.flatMap_cons, List.flatMap_nil, List.append_nil]
              rw [signed]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok,
              uncurry_apply_pair, show (runtime w o slot first).clock l = .ok (.Ok slot) from rfl]
            rw [rent_eq]
            simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, vault_eq]
            obtain ⟨answer, answer_eq⟩ := Basalt.wallet_authorize_total x.vault nonce expiry
              head slot (w.rent 121) valid
            conv_lhs => rw [answer_eq]
            cases answer with
            | Err e =>
              simp [core.result.Result.map_err,
                P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
                refuse_result, dec_error answer_eq, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                Bind.bind, Except.bind, Except.map, bind_ok, uncurry_apply_pair]
            | Ok next =>
              simp only [core.result.Result.map_err, dec_ok answer_eq,
                core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok,
                  uncurry_apply_pair, Bind.bind, Except.bind,
                pure, Except.pure]
              have tail := authorize_store_result w o slot first l vault next
              simp only [authorizeStore, runtime, bind_ok, bind_tc_ok, uncurry_apply_pair,
                core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Except.bind,
                pure, Except.pure] at tail ⊢
              rw [tail]
              cases stored : Shell.store (storeInput (l vault.idx).data true next) next <;>
                simp [stored, Except.map, Shell.Authorized.ledger]
      · simp [Shell.walletAuthorize, obs_ok parsed, parsed, writable, sponsorSigner, check,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Bind.bind, Except.bind, Except.map, code, errorClass]
    · have hfalse : vault.writable = false := Bool.eq_false_iff.mpr writable
      simp [Shell.walletAuthorize, obs_ok parsed, parsed, runtime, hfalse, writable, check,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Bind.bind, Except.bind, Except.map, code, errorClass]

/-- The entire production authorize handler equals the shell on every representable input. -/
theorem authorize_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (vault receipt sponsor : Ref n)
    (fields : Slice U8) :
    outcome false (entry.authorize (runtime w o slot first) l vault receipt sponsor fields) =
      Except.map Shell.Authorized.ledger
        (Shell.walletAuthorize w l slot vault receipt sponsor fields.val) := by
  exact authorize_result_of_helpers w o slot first l vault receipt sponsor fields loadedRecord
    (plan_fields_code fields) (load_result w o slot first l vault)
    (fun _ => rfl) (fun _ => rfl) (loaded_scope_result w o slot first l vault)

end
end Basalt.EntryLedger

