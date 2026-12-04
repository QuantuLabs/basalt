import Basalt.EncodingInjectivity
import Basalt.WalletPlans

open Aeneas Aeneas.Std Result basalt_core

namespace Basalt

/-- Rust `claim` with the hash of its actual `pay_message`: a stored commitment to an
intended message binds every payment field or yields two different byte strings with
the same hash. The hash is a parameter. Rent and account balances come from the caller. -/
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
