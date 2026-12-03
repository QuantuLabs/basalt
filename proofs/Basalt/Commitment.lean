import Basalt.EncodingInjectivity
import Basalt.WalletWitness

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

/-- A successful Rust `claim` has the same `pay_message` as one intended payment and
differs in amount from a second with the same hash. The example uses a constant hash. -/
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
