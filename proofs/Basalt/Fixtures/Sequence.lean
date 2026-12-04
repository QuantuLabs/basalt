import Basalt.Sequence

/-! # Sequence fixtures

Concrete examples of the extracted wallet core. -/

open Aeneas Aeneas.Std Result basalt_core

namespace Basalt.Sequence

/-- Concrete one-recipient context. Constant cryptographic answers are a parameter fixture,
    not a claim about SHA-256 or SLH-DSA. Addresses remain distinct from the vault. -/
def witnessContext : Context 1 where
  scope := ⟨Array.repeat 32#usize 2#u8, Array.repeat 32#usize 3#u8,
    Array.repeat 32#usize 1#u8, Array.repeat 32#usize 4#u8⟩
  address := fun _ => Array.repeat 32#usize 0#u8
  distinct := fun _ _ _ => Subsingleton.elim _ _
  separate := by intro i; decide +kernel
  rent := fun _ => 10#u64
  hash := fun _ => Array.repeat 32#usize 0#u8
  verify := fun _ _ _ _ => true
def witnessInitial : State 1 :=
  ⟨⟨210#u64, 0#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 0#u64⟩
def witnessFirst : State 1 :=
  ⟨⟨110#u64, 1#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 100#u64⟩
def witnessFinal : State 1 :=
  ⟨⟨10#u64, 2#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 200#u64⟩
def witnessRequest (nonce : U64) : Request 1 := .withdraw 0 100#u64 nonce 10#u64 []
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

/-- A concrete Rust `withdraw` succeeds against a funded ledger. The verifier is a parameter. -/
theorem witness_first_success :
    attempt witnessContext witnessInitial 1#u64 (witnessRequest 0#u64) = .ok (some witnessFirst) := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope (witnessContext.address 0)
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

/-- A second Rust `withdraw` reaches the rent floor exactly. The fixture supplies the rent
schedule. -/
theorem witness_rent_boundary :
    step witnessContext witnessFirst (2#u64, witnessRequest 1#u64) = .ok witnessFinal := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope (witnessContext.address 0)
    100#u64 1#u64 10#u64
  simp only [step, attempt, witnessRequest, hm]
  simp
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- Rust `withdraw` refuses the original signed request after a different successful withdrawal.
The verifier in this example is constant. -/
theorem witness_replay_refusal :
    attempt witnessContext witnessFinal 3#u64 (witnessRequest 0#u64) = .ok none := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope (witnessContext.address 0)
    100#u64 0#u64 10#u64
  simp only [attempt, witnessRequest, hm]
  simp

/-- After the intervening transfer, a replayed Rust `withdraw` leaves every projected balance and
vault field unchanged. The fixture supplies the verification answer. -/
theorem witness_separated_replay :
    step witnessContext witnessFinal (3#u64, witnessRequest 0#u64) = .ok witnessFinal :=
  refusal_unchanged _ _ _ witness_replay_refusal

/-- A concrete trace of Rust `withdraw` includes two successes and a refusal at a later slot. The
clock comes from the caller. -/
theorem witness_trace : Runs witnessContext witnessInitial
    [(1#u64, witnessRequest 0#u64), (2#u64, witnessRequest 1#u64),
      (3#u64, witnessRequest 0#u64)] witnessFinal :=
  .cons witness_transfer (.cons witness_rent_boundary (.cons witness_separated_replay (.nil _)))
/-- Rust authorize concrete allocation expands a funded vault under the signed plan. -/
def witnessPlanContext : Context 1 :=
  { witnessContext with hash := fun _ => Array.repeat 32#usize 1#u8 }
def witnessPlan : State 1 :=
  ⟨⟨210#u64, 1#u64, true, Array.repeat 32#usize 1#u8, 10#u64⟩, fun _ => 0#u64⟩
def witnessClaimed : State 1 :=
  ⟨⟨110#u64, 2#u64, true, zeroHead, 0#u64⟩, fun _ => 100#u64⟩
attribute [local simp] witnessPlanContext witnessPlan witnessClaimed

/-- A concrete Rust `authorize` expands a rent-funded base vault. Runtime reallocation is
external. -/
theorem witness_authorize : step witnessPlanContext witnessInitial
    (1#u64, .authorize 0#u64 10#u64 (Array.repeat 32#usize 1#u8) []) = .ok witnessPlan := by
  obtain ⟨msg,hm⟩ := plan_message_total witnessPlanContext.scope 0#u64 10#u64
    (Array.repeat 32#usize 1#u8)
  simp only [step, attempt, hm]
  simp

/-- A concrete Rust `claim` pays against a nonzero matching head. The example uses its own hash
function. -/
theorem witness_claim : step witnessPlanContext witnessPlan
    (2#u64, .claim 0 100#u64 1#u64 zeroHead) = .ok witnessClaimed := by
  obtain ⟨msg,hm⟩ := pay_message_total witnessPlanContext.scope (witnessPlanContext.address 0)
    100#u64 1#u64 witnessPlan.vault.expiry zeroHead
  simp only [step, attempt, hm]
  simp
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- Two Rust `withdraw` calls and a refused replay conserve the sum over the vault and recipient.
External transfers are outside the fixture. -/
theorem witness_conservation : total witnessFinal = total witnessInitial := by
  exact runs_total witness_trace
/-- A concrete Rust `withdraw` trace ends at the supplied rent floor. Rent collection is outside
the trace. -/
theorem witness_rent : RentSafe witnessContext witnessFinal := by
  apply runs_rent witness_trace
  change 10 ≤ 210
  omega
def witnessExecuted : State 1 :=
  ⟨⟨210#u64, 1#u64, false, zeroHead, 0#u64⟩, fun _ => 0#u64⟩
attribute [local simp] witnessExecuted

/-- Rust execute nonvacuity proves only its authenticated pre-CPI wallet transition. -/
theorem witness_execute : step witnessContext witnessInitial
    (1#u64, .execute 0#u64 10#u64 zeroHead 0#u8 [] []) = .ok witnessExecuted := by
  obtain ⟨msg,hm⟩ := execute_header_total witnessContext.scope 0#u64 10#u64 zeroHead 0#u8
  simp only [step, attempt, hm]
  simp [execute]

end Basalt.Sequence
