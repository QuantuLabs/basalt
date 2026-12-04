/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Commitment
import Basalt.Fixtures.WalletWitness

/-! # Claim commitment example

Instantiates the claim commitment theorem on concrete wallet fields to exhibit the
agreement-or-collision conclusion.
-/

open Aeneas Aeneas.Std Result basalt_core

namespace Basalt

/-- With the fixture's constant hash, a claim succeeds although its canonical payment bytes differ
from a four-lamport payment's bytes and both hash to the stored head. -/
theorem claim_commitment_witness :
    let scope : Scope := ⟨Array.repeat 32#usize 1#u8, Array.repeat 32#usize 2#u8,
      Array.repeat 32#usize 3#u8, Array.repeat 32#usize 4#u8⟩
    let recipient := Array.repeat 32#usize 5#u8
    let hash : List U8 → Array U8 32#usize := fun _ => walletFixture.head
    ∃ actual other out,
      pay_message scope recipient walletPayment.amount walletPayment.nonce walletFixture.expiry
        zeroHead = ok actual ∧
      pay_message scope recipient 4#u64 walletPayment.nonce walletFixture.expiry zeroHead = ok other ∧
      claim walletFixture walletPayment zeroHead 90#u64 (hash actual.val) = ok (.Ok out) ∧
      walletFixture.head = hash actual.val ∧ walletFixture.head = hash other.val ∧
      actual.val ≠ other.val ∧ hash actual.val = hash other.val := by
  intro scope recipient hash
  obtain ⟨out, paid, _⟩ := wallet_claim_witness
  obtain ⟨actual, message⟩ := pay_message_total scope recipient walletPayment.amount walletPayment.nonce
    walletFixture.expiry zeroHead
  obtain ⟨other, intended⟩ := pay_message_total scope recipient 4#u64 walletPayment.nonce
    walletFixture.expiry zeroHead
  refine ⟨actual, other, out, message, intended, paid, rfl, rfl, ?_, rfl⟩
  intro same
  have eq := Std.Array.ext actual other same
  rw [← eq] at intended
  have amount := (pay_message_injective _ _ _ _ _ _ _ _ _ _ _ _ _ message intended).2.2.1
  exact (by decide : walletPayment.amount ≠ 4#u64) amount

end Basalt
