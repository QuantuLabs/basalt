/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellCases
import Basalt.ShellHistory
import Basalt.ShellWire

/-! # Annotated plan-history examples

Uses a constant test hash to exhibit both a matching three-lamport intent and collision evidence
for a four-lamport intent on the same successful authorize-and-claim instructions. A late
invocation refusal restores the complete nonempty-plan entry ledger.
-/

open Aeneas Aeneas.Std basalt_core
open Basalt.ShellPlan

namespace Basalt.Shell.Cases

private def paymentIntent (amount : U64) : Pay :=
  ⟨world.addr recipientRef.idx, amount, 1#u64⟩

private theorem plan_fields_read :
    plan.nonce = 0#u64 ∧ plan.expiry = 90#u64 ∧ plan.head = digest := by
  have hp := plan.parsed
  rw [authorize_fields plan_handler] at hp
  have eq := Except.ok.inj (hp.symm.trans auth_parse)
  simpa only [Prod.mk.injEq] using eq

private theorem fold_at (amount : U64) :
    plan.head = root plan.loaded.scope world.crypto.sha256 plan.expiry [paymentIntent amount] := by
  change plan.head = digest
  exact plan_fields_read.2.2

/-- The fixture dispatches the three-role authorization and installs its chosen plan. -/
private theorem authorize_run :
    run world identityCallee identityOracle entry 90#u64 [vaultRef,receiptRef,sponsorRef] (2#u8 :: authFields) =
      .ok (.authorize plan) := by
  have h := plan_handler
  simp only [vaultRef, receiptRef, sponsorRef] at h
  simp [run, route, check, vaultRef, receiptRef, h, Bind.bind, Except.bind, pure, Except.pure, sponsorRef]

/-- The constant-hash shell fixture successfully authorizes and claims a plan matching a
three-lamport intent while also exhibiting collision evidence for the alternative four-lamport
intent. -/
theorem plan_history_examples :
    ∃ (a : Claimed world planned 90#u64 vaultRef recipientRef),
      run world identityCallee identityOracle entry 90#u64 [vaultRef,receiptRef,sponsorRef] (2#u8 :: authFields) =
        .ok (.authorize plan) ∧
      run world identityCallee identityOracle planned 90#u64 [vaultRef,recipientRef] (3#u8 :: claimFields) =
        .ok (.claim (by decide) a) ∧
      plan.head = root plan.loaded.scope world.crypto.sha256 plan.expiry [paymentIntent 3#u64] ∧
      plan.head = root plan.loaded.scope world.crypto.sha256 plan.expiry [paymentIntent 4#u64] ∧
      ShellHistory.Matches (c := identityCallee) plan.loaded.scope vaultRef.idx
        (some ⟨plan.expiry, [paymentIntent 3#u64]⟩) (.claim (by decide) a) ∧
      ShellHistory.CollisionEvidence world identityCallee plan.loaded.scope vaultRef.idx := by
  obtain ⟨a,handler,_⟩ := claim_handler
  have raw : run world identityCallee identityOracle planned 90#u64 [vaultRef,recipientRef]
      (3#u8 :: claimFields) = .ok (.claim (by decide) a) := by
    have h := handler
    simp only [vaultRef, recipientRef] at h
    simp [run, route, check, vaultRef, recipientRef, h, Bind.bind, Except.bind, pure, Except.pure]
  have hp := a.parsed
  rw [claim_fields handler] at hp
  have eq := Except.ok.inj (hp.symm.trans claim_parse)
  simp only [Prod.mk.injEq] at eq
  have decoded := a.loaded.decoded.symm.trans plannedLoad.decoded
  simp only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] at decoded
  have expiry : a.loaded.vault.expiry = plan.expiry :=
    (congrArg Record.expiry decoded).trans plan_fields_read.2.1.symm
  refine ⟨a, authorize_run, raw, fold_at _, fold_at _, ?_, ?_⟩
  · change (∃ intended rest, [paymentIntent 3#u64] = intended :: rest ∧
        world.addr recipientRef.idx = intended.recipient ∧ a.amount = intended.amount ∧
        a.nonce = intended.nonce ∧ a.next = root plan.loaded.scope world.crypto.sha256 plan.expiry rest) ∧ _
    exact ⟨⟨_, [], rfl, rfl, eq.1, eq.2.1, eq.2.2⟩, fun _ => expiry⟩
  · let tr := ShellHistory.History.success (s := plan.loaded.scope) (i := vaultRef.idx)
      (t := some ⟨plan.expiry, [paymentIntent 4#u64]⟩) (ps := none) raw (by rfl)
      ShellHistory.History.nil
    rcases ShellHistory.plan_history_conforms_or_collision plan authorize_run [paymentIntent 4#u64] (fold_at _) tr with yes | collision
    · have h := (ShellHistory.Matches.claim_fields _ a yes.2.1)
      obtain ⟨p,_,list,_,different,_⟩ := h
      have value := congrArg Pay.amount (List.cons.inj list).1
      have bad : 3#u64 = 4#u64 := eq.1.symm.trans (different.trans value.symm)
      exact False.elim ((by decide : 3#u64 ≠ 4#u64) bad)
    · exact collision.2

private theorem prefix_refusal {m : Res α} {f g : α → Res β} {x : β} {e : Err}
    (h : (m >>= f) = .ok x) (next : ∀ a, f a = .ok x → g a = .error e) :
    (m >>= g) = .error e := by
  cases hm : m with
  | error err => simp [hm, Bind.bind, Except.bind] at h
  | ok a => exact next a (by simpa [hm, Bind.bind, Except.bind] using h)

/-- In the planned shell fixture, a runtime refusal during execute returns the runtime error and
commits the unchanged entry ledger with its nonzero head and expiry 90. -/
theorem late_execute_refusal :
    let refused : Oracle world identityCallee := fun _ _ => .error .runtime
    let result := dispatch world identityCallee refused planned 90#u64
      [vaultRef,receiptRef,targetRef,sponsorRef] (4#u8 :: executeFields)
    result = .error .runtime ∧ commit planned result = planned ∧
      plannedLoad.vault.head ≠ Basalt.zeroHead ∧ plannedLoad.vault.expiry = 90#u64 := by
  intro refused result
  obtain ⟨_,h,_,_⟩ := execute_handler
  have handler : walletExecute world identityCallee refused planned 90#u64
      vaultRef receiptRef targetRef sponsorRef [] executeFields (by decide) = .error .runtime := by
    unfold walletExecute at h ⊢
    iterate 14
      apply prefix_refusal h
      clear h
      intro _ h
    rfl
  have outer : result = .error .runtime := by
    simp only [vaultRef, receiptRef, targetRef, sponsorRef] at handler
    simp [result, dispatch, run, route, check, vaultRef, receiptRef, targetRef, handler,
      Bind.bind, Except.bind, sponsorRef]
  exact ⟨outer, by rw [outer]; rfl, planned_nonempty.1, planned_nonempty.2.1⟩

end Basalt.Shell.Cases
