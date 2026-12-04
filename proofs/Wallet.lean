import Basalt.Sequence
import Basalt.Commitment
import Basalt.Uniform
import Basalt.CodecRoundTrip
import Basalt.EncodingSeparation
import Basalt.Link
import Basalt.EntryCorrespondence
import Basalt.Fixtures.AccountIntegrity
import Basalt.Fixtures.AccountLedger
import Basalt.Fixtures.AccountPlan
import Basalt.Fixtures.AccountReceipt
import Basalt.Fixtures.AccountWire
import Basalt.Fixtures.CodecWitnesses
import Basalt.Fixtures.Commitment
import Basalt.Fixtures.EncodingSeparation
import Basalt.Fixtures.EntryCorrespondence
import Basalt.Fixtures.EntryExamples
import Basalt.Fixtures.ShellActive
import Basalt.Fixtures.ShellHistoryWitness
import Basalt.Fixtures.ShellJourney
import Basalt.Fixtures.Uniform
import Basalt.Fixtures.Wallet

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

end Basalt
