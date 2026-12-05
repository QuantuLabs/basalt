/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Sequence
import Basalt.Commitment
import Basalt.Uniform
import Basalt.CodecRoundTrip
import Basalt.EncodingSeparation
import Basalt.Link
import Basalt.EntryCorrespondence
import Basalt.Sponsor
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

/-! # Finite wallet traces

Under supplied rent, hash and verifier inputs, composes the four extracted wallet decisions over
a finite recipient ledger and proves lamport conservation and nonce monotonicity. Initial rent
safety and positivity persist under their respective hypotheses.
-/

open Aeneas Aeneas.Std Result
open Basalt.Sequence

namespace Basalt

/-- Every finite timed wallet-request list returns a projected final state with nondecreasing nonce
and conserved funds, preserving rent safety and positive vault balance whenever each holds
initially. -/
theorem wallet_trace (c : Context n) (initial : State n) (inputs : List (U64 × Request n)) :
    ∃ final, trace c initial inputs = ok final ∧
      initial.vault.nonce.val ≤ final.vault.nonce.val ∧ total final = total initial ∧
      (RentSafe c initial → RentSafe c final) ∧
      (0 < initial.vault.lamports.val → 0 < final.vault.lamports.val) := by
  obtain ⟨final, run⟩ := runs_exist c initial inputs
  exact ⟨final, runs_trace run, runs_nonce run, runs_total run, runs_rent run, runs_positive run⟩

end Basalt
