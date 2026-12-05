/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Sequence

/-! # Finite-ledger wallet journey examples

Constructs concrete withdrawal, authorization, claim and execute sequences with one recipient
and explicit balance and nonce states. Demonstrates conservation, retained rent and replay
refusal under the supplied test verifier.
-/

open Aeneas Aeneas.Std Result basalt_core

namespace Basalt.Sequence

/-- The one-recipient fixture uses an address distinct from its vault, rent ten for either
allocation, a constant zero hash, and an always-accepting verifier. -/
def witnessContext : Context 1 where
  scope := ⟨Array.repeat 32#usize 2#u8, Array.repeat 32#usize 3#u8,
    Array.repeat 32#usize 1#u8, Array.repeat 32#usize 4#u8⟩
  address := fun _ => Array.repeat 32#usize 0#u8
  distinct := fun _ _ _ => Subsingleton.elim _ _
  separate := by intro i; decide +kernel
  rent := fun _ => 10#u64
  hash := fun _ => Array.repeat 32#usize 0#u8
  verify := fun _ _ _ _ => true
/-- Starts the one-recipient withdrawal fixture with 210 vault lamports, nonce zero and recipient
balance zero. -/
def witnessInitial : State 1 :=
  ⟨⟨210#u64, 0#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 0#u64⟩
/-- Records the first withdrawal's 110 vault lamports, nonce one and recipient balance 100. -/
def witnessFirst : State 1 :=
  ⟨⟨110#u64, 1#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 100#u64⟩
/-- Records two withdrawals leaving 10 vault lamports, nonce two and recipient balance 200. -/
def witnessFinal : State 1 :=
  ⟨⟨10#u64, 2#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 200#u64⟩
/-- Requests a withdrawal of 100 lamports to recipient zero using the supplied nonce and expiry 10.
-/
def witnessRequest (nonce : U64) : Request 1 := .withdraw zeroHead 0 100#u64 nonce 10#u64 []
/-- The head used by the Rust `claim` fixture is nonzero. Its test hash is supplied explicitly. -/
private theorem nonzero_head : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by
  decide +kernel
/-- The first Rust `withdraw` fixture can increment its nonce. This is a fixed arithmetic
input. -/
private theorem first_nonce_succ : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide +kernel
/-- The second Rust `withdraw` fixture advances its nonce from one to two. This calculation
covers one input. -/
private theorem second_nonce_succ : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide +kernel
/-- The first Rust `withdraw` fixture debits 100 from a vault holding 210. The balance is
supplied. -/
private theorem first_vault_debit : U64.checked_sub 210#u64 100#u64 = some 110#u64 := by decide +kernel
/-- The second Rust `withdraw` fixture debits 100 from the remaining 110. The balance is
supplied. -/
private theorem second_vault_debit : U64.checked_sub 110#u64 100#u64 = some 10#u64 := by decide +kernel
/-- The first Rust `withdraw` fixture credits 100 to an empty recipient. The balance is
supplied. -/
private theorem first_recipient_credit : U64.checked_add 0#u64 100#u64 = some 100#u64 := by decide +kernel
/-- The second Rust `withdraw` fixture can credit the recipient. This is a fixed arithmetic
input. -/
private theorem second_recipient_credit : U64.checked_add 100#u64 100#u64 = some 200#u64 := by decide +kernel
attribute [local simp] witnessContext witnessInitial witnessFirst witnessFinal
  payment paidState vaultState withdraw authorize claim settle live next_nonce
  wallet_array_eq wallet_array_ne lift zeroHead nonzero_head
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  first_nonce_succ second_nonce_succ first_vault_debit second_vault_debit
  first_recipient_credit second_recipient_credit

/-- In the sequence fixture, the first 100-lamport withdrawal succeeds at slot one, leaving vault
balance 110, recipient balance 100, and nonce one. -/
theorem witness_first_success :
    attempt witnessContext witnessInitial 1#u64 (witnessRequest 0#u64) = .ok (some witnessFirst) := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope zeroHead (witnessContext.address 0)
    100#u64 0#u64 10#u64
  simp only [attempt, witnessRequest, hm]
  simp
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- Rust `withdraw` applies the successful balance update to the core ledger.
The fixture uses the supplied verifier. -/
theorem witness_transfer :
    step witnessContext witnessInitial (1#u64, witnessRequest 0#u64) = .ok witnessFirst := by
  unfold step
  rw [witness_first_success]
  simp

/-- In the sequence fixture, the second 100-lamport withdrawal at slot two leaves the vault at rent
ten, the recipient at 200, and the nonce at two. -/
theorem witness_rent_boundary :
    step witnessContext witnessFirst (2#u64, witnessRequest 1#u64) = .ok witnessFinal := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope zeroHead (witnessContext.address 0)
    100#u64 1#u64 10#u64
  simp only [step, attempt, witnessRequest, hm]
  simp
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- In the sequence fixture with an always-accepting verifier, retrying the original nonce-zero
withdrawal at slot three after two withdrawals is refused. -/
theorem witness_replay_refusal :
    attempt witnessContext witnessFinal 3#u64 (witnessRequest 0#u64) = .ok none := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope zeroHead (witnessContext.address 0)
    100#u64 0#u64 10#u64
  simp only [attempt, witnessRequest, hm]
  simp

/-- In the sequence fixture, stepping the original nonce-zero withdrawal at slot three leaves the
final vault and recipient state unchanged. -/
theorem witness_separated_replay :
    step witnessContext witnessFinal (3#u64, witnessRequest 0#u64) = .ok witnessFinal :=
  refusal_unchanged _ _ _ witness_replay_refusal

/-- The sequence fixture runs two successful 100-lamport withdrawals followed by the refused
original request, ending with vault ten, recipient 200, and nonce two. -/
theorem witness_trace : Runs witnessContext witnessInitial
    [(1#u64, witnessRequest 0#u64), (2#u64, witnessRequest 1#u64),
      (3#u64, witnessRequest 0#u64)] witnessFinal :=
  .cons witness_transfer (.cons witness_rent_boundary (.cons witness_separated_replay (.nil _)))
/-- Rust authorize concrete allocation expands a funded vault under the signed plan. -/
def witnessPlanContext : Context 1 :=
  { witnessContext with hash := fun _ => Array.repeat 32#usize 1#u8 }
/-- Records authorization with 210 vault lamports, nonce one, a nonzero plan head and expiry 10. -/
def witnessPlan : State 1 :=
  ⟨⟨210#u64, 1#u64, true, Array.repeat 32#usize 1#u8, 10#u64⟩, fun _ => 0#u64⟩
/-- Records the claim's 110 vault lamports, nonce 2, cleared plan head and expiry, and recipient
balance 100. -/
def witnessClaimed : State 1 :=
  ⟨⟨110#u64, 2#u64, true, zeroHead, 0#u64⟩, fun _ => 100#u64⟩
attribute [local simp] witnessPlanContext witnessPlan witnessClaimed

/-- In the plan fixture, authorization at slot one expands the 210-lamport base vault, installs the
nonzero head with expiry ten, and advances the nonce to one. -/
theorem witness_authorize : step witnessPlanContext witnessInitial
    (1#u64, .authorize zeroHead 0#u64 10#u64 (Array.repeat 32#usize 1#u8) []) = .ok witnessPlan := by
  obtain ⟨msg,hm⟩ := plan_message_total witnessPlanContext.scope zeroHead 0#u64 10#u64
    (Array.repeat 32#usize 1#u8)
  simp only [step, attempt, hm]
  simp

/-- In the constant-hash plan fixture, the slot-two claim pays 100 lamports, advances the nonce to
two, and clears the plan while retaining extended allocation. -/
theorem witness_claim : step witnessPlanContext witnessPlan
    (2#u64, .claim 0 100#u64 1#u64 zeroHead) = .ok witnessClaimed := by
  obtain ⟨msg,hm⟩ := pay_message_total witnessPlanContext.scope (witnessPlanContext.address 0)
    100#u64 1#u64 witnessPlan.vault.expiry zeroHead
  simp only [step, attempt, hm]
  simp
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- The sequence fixture's final vault and recipient balances sum to the same total as its initial
balances. -/
theorem witness_conservation : total witnessFinal = total witnessInitial := by
  exact runs_total witness_trace
/-- The sequence fixture's final ten-lamport vault satisfies its supplied rent requirement. -/
theorem witness_rent : RentSafe witnessContext witnessFinal := by
  apply runs_rent witness_trace
  change 10 ≤ 210
  omega
/-- Records execute's unchanged 210 vault lamports, nonce 1, base allocation and zero recipient
balance. -/
def witnessExecuted : State 1 :=
  ⟨⟨210#u64, 1#u64, false, zeroHead, 0#u64⟩, fun _ => 0#u64⟩
attribute [local simp] witnessExecuted

/-- Rust execute nonvacuity proves only its authenticated pre-CPI wallet transition. -/
theorem witness_execute : step witnessContext witnessInitial
    (1#u64, .execute zeroHead 0#u64 10#u64 zeroHead 0#u8 [] []) = .ok witnessExecuted := by
  obtain ⟨msg,hm⟩ := execute_header_total witnessContext.scope zeroHead 0#u64 10#u64 zeroHead 0#u8
  simp only [step, attempt, hm]
  simp [execute]

end Basalt.Sequence
