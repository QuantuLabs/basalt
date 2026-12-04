/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.WalletConsequences

/-! # Wallet decision success and refusal examples

Supplies concrete witnesses for withdrawal, execute, cancellation, installation, replacement and
claims, including expiry, rent, nonce and credit boundaries. Refusal examples exercise wrong
nonce, expired requests and base-allocation plan guards.
-/

open Aeneas Aeneas.Std Aeneas.Std.Result basalt_core
namespace Basalt
/-- Rust wallet fixtures: pure decoded inputs; no claim about wrapper cryptography. -/
def walletFixture : Vault := ⟨20#u64, 5#u64, true, Array.repeat 32#usize 1#u8, 90#u64⟩
/-- Supplies amount 3, nonce 5, recipient balance 40 and rent floor 17 to the wallet decision
fixtures. -/
def walletPayment : Payment := ⟨3#u64, 5#u64, 40#u64, 17#u64⟩
/-- The Rust `next_nonce` fixture advances from five to six. This calculation covers one input. -/
private theorem fixture_nonce_succ : U64.checked_add 5#u64 1#u64 = some 6#u64 := by decide
/-- Rust `settle` debits three lamports from the funded fixture. The starting balance is
supplied. -/
private theorem fixture_debit : U64.checked_sub 20#u64 3#u64 = some 17#u64 := by decide
/-- Rust `settle` credits three lamports to the fixture recipient. The starting balance is
supplied. -/
private theorem fixture_credit : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
/-- The Rust `next_nonce` fixture at the largest u64 has no successor. This calculation covers
that boundary. -/
private theorem fixture_nonce_exhausted : U64.checked_add 18446744073709551615#u64 1#u64 = none := by decide
/-- The stored Rust `claim` fixture head differs from the empty head. No hash implementation is
used. -/
private theorem fixture_head_ne_zero : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
attribute [local simp] authorize claim withdraw execute live settle next_nonce
  walletFixture walletPayment lift wallet_array_eq wallet_array_ne
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  fixture_nonce_succ fixture_debit fixture_credit fixture_head_ne_zero fixture_nonce_exhausted

/-- The withdrawal fixture succeeds at expiry slot 90, leaving vault balance 17, recipient balance
43, and nonce six. -/
theorem wallet_withdraw_witness : ∃ out,
    withdraw walletFixture walletPayment 90#u64 90#u64 true = .ok (.Ok out) ∧
    out.vault.lamports = 17#u64 ∧ out.recipient_lamports = 43#u64 ∧ out.vault.nonce = 6#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,true,zeroHead,0#u64⟩,43#u64⟩,?_,rfl,rfl,rfl⟩
  simp

/-- The core execution fixture succeeds at expiry slot 90 and clears its previous head and expiry.
-/
theorem wallet_execute_witness : ∃ out,
    execute walletFixture 5#u64 90#u64 90#u64 true = .ok (.Ok out) ∧
    out.head = zeroHead ∧ out.expiry = 0#u64 := by
  refine ⟨⟨20#u64,6#u64,true,zeroHead,0#u64⟩,?_,rfl,rfl⟩
  simp

/-- The authorization fixture cancels its plan at slot 90 by setting head and expiry to zero while
retaining extended allocation. -/
theorem wallet_cancel_witness : ∃ out,
    authorize walletFixture 5#u64 90#u64 zeroHead 90#u64 17#u64 true = .ok (.Ok out) ∧
    out.head = zeroHead ∧ out.expiry = 0#u64 ∧ out.extended = true := by
  refine ⟨⟨20#u64,6#u64,true,zeroHead,0#u64⟩,?_,rfl,rfl,rfl⟩
  simp

/-- The final-link claim fixture succeeds at slot 90, leaves vault balance 17, and clears expiry. -/
theorem wallet_claim_witness : ∃ out,
    claim walletFixture walletPayment zeroHead 90#u64 walletFixture.head = .ok (.Ok out) ∧
    out.vault.lamports = 17#u64 ∧ out.vault.expiry = 0#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,true,zeroHead,0#u64⟩,43#u64⟩,?_,rfl,rfl⟩
  simp

/-- The liveness fixtures return Expired for expiry zero at slot zero and for slot 91 with expiry
90. -/
theorem wallet_expiry_witness : live 0#u64 0#u64 = .ok (.Err Refusal.Expired) ∧
    live 91#u64 90#u64 = .ok (.Err Refusal.Expired) := by exact ⟨rfl,rfl⟩
/-- Settlement in the fixture returns Funds when the remaining 17 lamports are below the supplied
rent floor of 18. -/
theorem wallet_rent_witness : settle walletFixture {walletPayment with rent_floor := 18#u64} =
    .ok (.Err Refusal.Funds) := by
  simp

/-- The maximum-u64 nonce fixture returns NonceExhausted instead of incrementing. -/
theorem wallet_nonce_boundary_witness : next_nonce {walletFixture with nonce := 18446744073709551615#u64}
    18446744073709551615#u64 = .ok (.Err Refusal.NonceExhausted) := by
  simp


/-- The base-vault fixture cancels successfully with supplied expansion rent 30 and retains base
allocation with zero head and expiry. -/
theorem wallet_base_cancel_witness : ∃ out,
    authorize {walletFixture with extended := false, head := zeroHead, expiry := 0#u64}
      5#u64 90#u64 zeroHead 90#u64 30#u64 true = .ok (.Ok out) ∧
    out.extended = false ∧ out.head = zeroHead ∧ out.expiry = 0#u64 := by
  refine ⟨⟨20#u64,6#u64,false,zeroHead,0#u64⟩,?_,rfl,rfl,rfl⟩
  simp
/-- The base-vault fixture installs a nonzero head and expiry 90 with extended allocation when its
20-lamport balance exactly meets expansion rent. -/
theorem wallet_install_witness : ∃ out,
    authorize {walletFixture with extended := false, head := zeroHead, expiry := 0#u64}
      5#u64 90#u64 walletFixture.head 90#u64 20#u64 true = .ok (.Ok out) ∧
    out.extended = true ∧ out.head = walletFixture.head ∧ out.expiry = 90#u64 := by
  refine ⟨⟨20#u64,6#u64,true,walletFixture.head,90#u64⟩,?_,rfl,rfl,rfl⟩
  simp
/-- The extended-vault fixture replaces its head and sets expiry 100 despite supplied expansion rent
30 exceeding its balance. -/
theorem wallet_replace_witness : ∃ out,
    authorize walletFixture 5#u64 100#u64 (Array.repeat 32#usize 2#u8) 90#u64 30#u64 true =
      .ok (.Ok out) ∧ out.head ≠ walletFixture.head ∧ out.expiry = 100#u64 := by
  have active : Array.repeat 32#usize 2#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  refine ⟨⟨20#u64,6#u64,true,Array.repeat 32#usize 2#u8,100#u64⟩,?_,by decide,rfl⟩
  simp [active]
/-- The nonzero-successor claim fixture succeeds and retains the supplied nonzero head and stored
expiry 90. -/
theorem wallet_claim_keep_witness : ∃ out,
    claim walletFixture walletPayment walletFixture.head 90#u64 walletFixture.head = .ok (.Ok out) ∧
    out.vault.head = walletFixture.head ∧ out.vault.expiry = 90#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,true,walletFixture.head,90#u64⟩,43#u64⟩,?_,rfl,rfl⟩
  simp
/-- The base withdrawal fixture succeeds with rent floor 16, retaining base allocation and leaving
vault balance 17. -/
theorem wallet_base_rent_witness : ∃ out,
    withdraw {walletFixture with extended := false, head := zeroHead, expiry := 0#u64}
      {walletPayment with rent_floor := 16#u64} 90#u64 90#u64 true = .ok (.Ok out) ∧
    out.vault.extended = false ∧ out.vault.lamports = 17#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,false,zeroHead,0#u64⟩,43#u64⟩,?_,rfl,rfl⟩
  simp
/-- The fixtures refuse unsigned withdrawal and authorization with Signature, wrong-nonce execution
with Nonce, and an empty-head claim with Plan. -/
theorem wallet_refusal_witness :
    withdraw walletFixture walletPayment 90#u64 90#u64 false = .ok (.Err Refusal.Signature) ∧
    execute walletFixture 4#u64 90#u64 90#u64 true = .ok (.Err Refusal.Nonce) ∧
    authorize walletFixture 5#u64 90#u64 zeroHead 90#u64 20#u64 false = .ok (.Err Refusal.Signature) ∧
    claim {walletFixture with head := zeroHead} walletPayment zeroHead 90#u64 zeroHead =
      .ok (.Err Refusal.Plan) := by
  simp
/-- The recipient addition in Rust `settle` exceeds u64 at this fixture balance. The starting
balance is supplied. -/
private theorem fixture_credit_overflows : U64.checked_add 18446744073709551615#u64 3#u64 = none := by decide
/-- The settlement fixture returns Overflow when crediting a recipient already at the maximum u64
balance. -/
theorem wallet_credit_boundary_witness :
    settle walletFixture {walletPayment with recipient_lamports := 18446744073709551615#u64} =
      .ok (.Err Refusal.Overflow) := by
  simp [fixture_credit_overflows]

/-- All four wallet operations refuse nonce four in the fixture whose stored nonce is five. -/
theorem wallet_wrong_nonce_witness :
    let p : Payment := { walletPayment with nonce := 4#u64 }
    (∃ e, withdraw walletFixture p 90#u64 90#u64 true = .ok (.Err e)) ∧
    (∃ e, authorize walletFixture 4#u64 90#u64 zeroHead 90#u64 20#u64 true = .ok (.Err e)) ∧
    (∃ e, claim walletFixture p zeroHead 90#u64 walletFixture.head = .ok (.Err e)) ∧
    (∃ e, execute walletFixture 4#u64 90#u64 90#u64 true = .ok (.Err e)) := by
  intro p
  exact ⟨wallet_withdraw_wrong_nonce _ _ _ _ _ (by decide),
    wallet_authorize_wrong_nonce _ _ _ _ _ _ _ (by decide),
    wallet_claim_wrong_nonce _ _ _ _ _ (by decide), wallet_execute_wrong_nonce _ _ _ _ _ (by decide)⟩

/-- All four wallet operations refuse the fixture requests at slot 91 with expiry 90. -/
theorem wallet_all_expired_witness :
    (∃ e, withdraw walletFixture walletPayment 90#u64 91#u64 true = .ok (.Err e)) ∧
    (∃ e, authorize walletFixture 5#u64 90#u64 zeroHead 91#u64 20#u64 true = .ok (.Err e)) ∧
    (∃ e, claim walletFixture walletPayment zeroHead 91#u64 walletFixture.head = .ok (.Err e)) ∧
    (∃ e, execute walletFixture 5#u64 90#u64 91#u64 true = .ok (.Err e)) := by
  exact ⟨wallet_withdraw_expired _ _ _ _ _ (Or.inr (by decide)),
    wallet_authorize_expired _ _ _ _ _ _ _ (Or.inr (by decide)),
    wallet_claim_expired _ _ _ _ _ (Or.inr (by decide)), wallet_execute_expired _ _ _ _ _ (Or.inr (by decide))⟩
/-- The base-vault fixture refuses plan expansion requiring rent 21 with Funds and refuses a claim
with Plan. -/
theorem wallet_base_plan_guards_witness :
    let v : Vault := { walletFixture with extended := false, head := zeroHead, expiry := 0#u64 }
    authorize v 5#u64 90#u64 walletFixture.head 90#u64 21#u64 true = .ok (.Err Refusal.Funds) ∧
      claim v walletPayment zeroHead 90#u64 v.head = .ok (.Err Refusal.Plan) := by
  intro v
  constructor
  · simp [v]
  · exact wallet_claim_base_refused _ _ _ _ _ rfl

end Basalt
