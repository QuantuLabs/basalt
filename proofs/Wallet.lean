import Basalt.Sequence
import Basalt.Commitment
import Basalt.Uniform
import Basalt.CodecWitnesses
import Basalt.CodecRoundTrip
import Basalt.EncodingSeparation
import Basalt.Link
import Basalt.EntryCorrespondence
import Basalt.ShellJourney
import Basalt.ShellHistoryWitness
import Basalt.ShellActive

/-! Properties of the extracted Rust wallet. The account runtime supplies the
ledger, rent, hash, and verifier inputs to the core. -/

open Aeneas Aeneas.Std Result
open Basalt.Sequence

namespace Basalt

/-- Every finite list of Rust `withdraw`, `authorize`, `claim` and `execute`
requests returns a state. Its nonce cannot decrease, its complete ledger
conserves lamports, and a positive, rent-safe start stays positive and rent-safe. This projection
ends before any external CPI or deposit. -/
theorem wallet_trace (c : Context n) (initial : State n) (inputs : List (U64 × Request n)) :
    ∃ final, trace c initial inputs = ok final ∧
      initial.vault.nonce.val ≤ final.vault.nonce.val ∧ total final = total initial ∧
      (RentSafe c initial → RentSafe c final) ∧
      (0 < initial.vault.lamports.val → 0 < final.vault.lamports.val) := by
  obtain ⟨final, run⟩ := runs_exist c initial inputs
  exact ⟨final, runs_trace run, runs_nonce run, runs_total run, runs_rent run, runs_positive run⟩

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
