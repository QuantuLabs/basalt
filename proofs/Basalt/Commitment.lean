/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EncodingInjectivity
import Basalt.WalletPlans

/-! # Claim commitment binding

When actual and intended payment messages encode and the stored head hashes the intended bytes,
a claim succeeding with the actual message hash matches every intended payment field or supplies
distinct encoded byte strings with equal supplied hashes.
-/

open Aeneas Aeneas.Std Result basalt_core

namespace Basalt

/-- A successful claim against an intended canonical payment commitment matches its scope,
recipient, amount, nonce, stored expiry, and successor, or yields distinct actual and intended bytes
with the same hash. -/
theorem claim_matches_or_collision
    (hash : List U8 → Array U8 32#usize)
    {v : Vault} {p : Payment} {slot : U64} {out : Paid}
    {scope intendedScope : Scope} {recipient intendedRecipient next intendedNext : Array U8 32#usize}
    {intendedAmount intendedNonce intendedExpiry : U64}
    {actual intended : Array U8 228#usize}
    (message : pay_message scope recipient p.amount p.nonce v.expiry next = ok actual)
    (commitment : pay_message intendedScope intendedRecipient intendedAmount intendedNonce
      intendedExpiry intendedNext = ok intended)
    (stored : v.head = hash intended.val)
    (paid : claim v p next slot (hash actual.val) = ok (.Ok out)) :
    (scope = intendedScope ∧ recipient = intendedRecipient ∧ p.amount = intendedAmount ∧
      p.nonce = intendedNonce ∧ v.expiry = intendedExpiry ∧ next = intendedNext) ∨
    (actual.val ≠ intended.val ∧ hash actual.val = hash intended.val) := by
  by_cases same : actual.val = intended.val
  · have eq := Std.Array.ext actual intended same
    subst intended
    exact Or.inl (pay_message_injective _ _ _ _ _ _ _ _ _ _ _ _ _ message commitment)
  · exact Or.inr ⟨same, (wallet_claim_success _ _ _ _ _ _ paid).committed.symm.trans stored⟩

end Basalt
