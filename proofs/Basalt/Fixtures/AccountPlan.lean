/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellPlan
import Basalt.Fixtures.WalletWitness
import Basalt.Fixtures.EncodingLayout

/-! # Installed payment-chain examples

Instantiates a two-payment plan with a constant test hash and demonstrates successive claims,
replacement, clearing and preservation of tracked intent.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.ShellPlan

/-- Maps every payment encoding to the fixture's fixed nonzero commitment head. -/
def fixtureHash : Hash := fun _ => walletFixture.head

/-- Specifies a three-lamport payment to the zero address with nonce 5 in the two-payment plan. -/
def firstPay : Pay := ⟨encodingZero, 3#u64, 5#u64⟩
/-- Specifies a one-lamport payment to the zero address with nonce 6 in the two-payment plan. -/
def secondPay : Pay := ⟨encodingZero, 1#u64, 6#u64⟩
/-- Tracks the two fixture payments with expiry 90. -/
def fixturePlan : Tracked := ⟨90#u64, [firstPay, secondPay]⟩
/-- Records the first claim's 17 vault lamports, nonce 6, retained nonzero head and expiry 90, and
recipient balance 43. -/
def afterFirst : Paid := ⟨⟨17#u64, 6#u64, true, walletFixture.head, 90#u64⟩, 43#u64⟩
/-- Supplies amount 1, nonce 6, recipient balance zero and rent floor zero for the final fixture
claim. -/
def secondPayment : Payment := ⟨1#u64, 6#u64, 0#u64, 0#u64⟩
/-- Records the final claim's 16 vault lamports, nonce 7, cleared plan head and expiry, and
recipient balance 1. -/
def afterSecond : Paid := ⟨⟨16#u64, 7#u64, true, zeroHead, 0#u64⟩, 1#u64⟩
/-- Clears the fixture vault's head and expiry and sets nonce 4 before installing the payment plan.
-/
def beforeInstall : Vault := {walletFixture with nonce := 4#u64, head := zeroHead, expiry := 0#u64}

private theorem fixtureRooted :
    authorize beforeInstall 4#u64 90#u64
      (root encodingScope fixtureHash 90#u64 [firstPay, secondPay]) 90#u64 20#u64 true =
      .ok (.Ok walletFixture) := by
  have ar : U64.checked_add 4#u64 1#u64 = some 5#u64 := by decide
  have nz : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  simp [authorize, live, next_nonce, beforeInstall, root, fixtureHash, walletFixture,
    wallet_array_ne, lift, ar, nz, core.result.Result.Insts.CoreOpsTry.branch]

private theorem fixtureFirst :
    claim walletFixture walletPayment walletFixture.head 90#u64 walletFixture.head =
      .ok (.Ok afterFirst) := by
  have ar : U64.checked_add 5#u64 1#u64 = some 6#u64 := by decide
  have debit : U64.checked_sub 20#u64 3#u64 = some 17#u64 := by decide
  have credit : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
  have nz : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  simp [claim, live, settle, next_nonce, walletFixture, walletPayment, afterFirst,
    wallet_array_eq, wallet_array_ne, lift, ar, debit, credit, nz,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem fixtureSecond :
    claim afterFirst.vault secondPayment zeroHead 90#u64 walletFixture.head =
      .ok (.Ok afterSecond) := by
  have ar : U64.checked_add 6#u64 1#u64 = some 7#u64 := by decide
  have debit : U64.checked_sub 17#u64 1#u64 = some 16#u64 := by decide
  have credit : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have nz : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  simp [claim, live, settle, next_nonce, walletFixture, secondPayment, afterFirst, afterSecond,
    wallet_array_eq, wallet_array_ne, lift, ar, debit, credit, nz,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- Pairs the first observed claim with its exact payment encoding and remaining nonzero chain head.
-/
noncomputable def firstEvent : Event := .paid encodingZero walletPayment walletFixture.head
  (payBytes encodingScope firstPay 90#u64 walletFixture.head)
/-- Pairs the final observed claim with its exact payment encoding and zero terminating chain head.
-/
noncomputable def secondEvent : Event := .paid encodingZero secondPayment zeroHead
  (payBytes encodingScope secondPay 90#u64 zeroHead)

/-- Two successive extracted claims from authorization, ending at zero. -/
theorem successive_claims_witness :
    authorize beforeInstall 4#u64 90#u64
      (root encodingScope fixtureHash 90#u64 fixturePlan.payments) 90#u64 20#u64 true =
      .ok (.Ok walletFixture) ∧
    claim walletFixture walletPayment walletFixture.head 90#u64 walletFixture.head =
      .ok (.Ok afterFirst) ∧
    claim afterFirst.vault secondPayment zeroHead 90#u64 walletFixture.head =
      .ok (.Ok afterSecond) ∧
    Matches encodingScope fixtureHash fixturePlan firstEvent ∧
    Matches encodingScope fixtureHash ⟨90#u64, [secondPay]⟩ secondEvent ∧
    afterSecond.vault.head = zeroHead ∧ afterSecond.vault.expiry = 0#u64 := by
  refine ⟨fixtureRooted, fixtureFirst, fixtureSecond, ?_, ?_, rfl, rfl⟩
  · exact ⟨firstPay, [secondPay], rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨secondPay, [], rfl, rfl, rfl, rfl, rfl⟩

/-- Replacement is receipt-authorized and overwrites both commitment and expiry. -/
theorem replacement_witness : ∃ out,
    Step encodingScope (fun _ => Array.repeat 32#usize 2#u8) walletFixture fixturePlan
      (.install 100#u64 [firstPay]) out ⟨100#u64, [firstPay]⟩ ∧
    out.head ≠ walletFixture.head ∧ out.expiry = 100#u64 := by
  obtain ⟨out, success, changed, expiry⟩ := wallet_replace_witness
  exact ⟨out, Step.install success, changed, expiry⟩

/-- Cancellation and both signed clearing operations are real extracted successes. -/
theorem clearing_witness :
    (∃ out, Step encodingScope fixtureHash walletFixture fixturePlan .cancel out ⟨0#u64, []⟩ ∧
      out.head = zeroHead ∧ out.expiry = 0#u64) ∧
    (∃ out, Step encodingScope fixtureHash walletFixture fixturePlan .withdraw out ⟨0#u64, []⟩ ∧
      out.head = zeroHead ∧ out.expiry = 0#u64) ∧
    (∃ out, Step encodingScope fixtureHash walletFixture fixturePlan .execute out ⟨0#u64, []⟩ ∧
      out.head = zeroHead ∧ out.expiry = 0#u64) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨out, success, head, expiry, _⟩ := wallet_cancel_witness
    exact ⟨out, Step.cancel success, head, expiry⟩
  · obtain ⟨out, success, _⟩ := wallet_withdraw_witness
    have f := wallet_withdraw_success _ _ _ _ _ _ success
    exact ⟨out.vault, Step.withdraw success, f.head, f.expiry⟩
  · obtain ⟨out, success, head, expiry⟩ := wallet_execute_witness
    exact ⟨out, Step.execute success, head, expiry⟩

/-- Refusal and a non-plan balance change leave the tracked list untouched. -/
theorem preserving_witness :
    Step encodingScope fixtureHash walletFixture fixturePlan .refused walletFixture fixturePlan ∧
    Step encodingScope fixtureHash walletFixture fixturePlan .preserving
      {walletFixture with lamports := 21#u64} fixturePlan := by
  refine ⟨Step.refused (.inl ⟨walletPayment, 90#u64, 90#u64, false,
    Refusal.Signature, wallet_refusal_witness.1⟩), Step.preserving rfl rfl⟩

end Basalt.ShellPlan
