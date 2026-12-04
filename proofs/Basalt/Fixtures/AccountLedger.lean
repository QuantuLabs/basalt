/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellLedger
import Basalt.Fixtures.WalletWitness
import Basalt.Fixtures.AccountStorage

/-! # Vault identity and nonce examples

Checks nonce advancement and replay refusal for a concrete extracted withdrawal, and
enrollment-identity byte preservation for a concrete extended vault encoding.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell


/-- Concrete decoded-core conformance: 20/40 become 17/43, nonce 5 becomes 6,
and another request retaining nonce 5 is refused. -/
theorem ledger_nonce_witness : ∃ paid,
    withdraw Basalt.walletFixture Basalt.walletPayment 90#u64 90#u64 true = .ok (.Ok paid) ∧
    paid.vault.lamports = 17#u64 ∧ paid.recipient_lamports = 43#u64 ∧
    paid.vault.nonce = 6#u64 ∧
    ∃ err, withdraw paid.vault Basalt.walletPayment 90#u64 90#u64 true = .ok (.Err err) := by
  obtain ⟨paid, success, debit, credit, nonce⟩ := Basalt.wallet_withdraw_witness
  refine ⟨paid, success, debit, credit, nonce, ?_⟩
  apply Basalt.wallet_withdraw_wrong_nonce
  change 5#u64 ≠ paid.vault.nonce
  rw [nonce]
  decide

/-- The existing storage witness supplies a 121-byte result with identical identity bytes. -/
theorem ledger_identity_witness : ∃ out : Slice U8, out.length = 121 ∧
    ∀ j : Nat, j < 72 ∨ j = 80 → out.val[j]! =
      (initialData witnessDomain witnessKey 254#u8).val[j]! := by
  obtain ⟨out, _, _, length, identity⟩ := store_witness
  exact ⟨out, length, identity⟩

end Basalt.Shell
