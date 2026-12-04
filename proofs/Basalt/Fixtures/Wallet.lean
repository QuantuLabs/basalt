import Basalt.Fixtures.Sequence
import Basalt.Fixtures.WalletWitness

open Aeneas Aeneas.Std Result
open Basalt.Sequence

namespace Basalt

/-- Two Rust `withdraw` successes and a refused replay reach the rent floor.
The verifier and rent schedule here are concrete parameters to the pure core. -/
theorem wallet_trace_witness :
    trace witnessContext witnessInitial [(1#u64, witnessRequest 0#u64),
      (2#u64, witnessRequest 1#u64), (3#u64, witnessRequest 0#u64)] = ok witnessFinal ∧
    witnessFinal.vault.nonce.val = 2 ∧ total witnessFinal = total witnessInitial ∧
    RentSafe witnessContext witnessFinal :=
  ⟨runs_trace witness_trace, rfl, witness_conservation, witness_rent⟩

/-- In a two-recipient ledger a successful Rust `withdraw` leaves the other balance
untouched and conserves the sum of all three balances. No external transfer occurs. -/
theorem wallet_other_recipient_witness :
    let s : State 2 := ⟨walletFixture, fun i => if i = 0 then 40#u64 else 25#u64⟩
    ∃ p, basalt_core.withdraw s.vault walletPayment 90#u64 90#u64 true = ok (.Ok p) ∧
      (paidState s 0 p).balances 1 = 25#u64 ∧ total (paidState s 0 p) = total s := by
  intro s
  obtain ⟨p, paid, _⟩ := wallet_withdraw_witness
  refine ⟨p, paid, other_recipient s 0 1 p (by decide), paid_total s 0 p ?_⟩
  exact wallet_withdraw_conservation _ _ _ _ _ _ paid

end Basalt
