/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.Sequence
import Basalt.Fixtures.WalletWitness

/-! # Wallet trace and recipient isolation examples

Instantiates finite wallet traces on concrete inputs and checks that payment to one recipient
preserves other represented balances.
-/

open Aeneas Aeneas.Std Result
open Basalt.Sequence

namespace Basalt

/-- The concrete two-withdrawal trace followed by a refused replay ends at nonce two, conserves
projected funds, and satisfies its supplied rent requirement. -/
theorem wallet_trace_witness :
    trace witnessContext witnessInitial [(1#u64, witnessRequest 0#u64),
      (2#u64, witnessRequest 1#u64), (3#u64, witnessRequest 0#u64)] = ok witnessFinal ∧
    witnessFinal.vault.nonce.val = 2 ∧ total witnessFinal = total witnessInitial ∧
    RentSafe witnessContext witnessFinal :=
  ⟨runs_trace witness_trace, rfl, witness_conservation, witness_rent⟩

/-- In the two-recipient fixture, withdrawal to recipient zero succeeds, leaves recipient one's
balance at 25, and preserves the total vault-plus-recipient balance. -/
theorem wallet_other_recipient_witness :
    let s : State 2 := ⟨walletFixture, fun i => if i = 0 then 40#u64 else 25#u64⟩
    ∃ p, basalt_core.withdraw s.vault walletPayment 90#u64 90#u64 true = ok (.Ok p) ∧
      (paidState s 0 p).balances 1 = 25#u64 ∧ total (paidState s 0 p) = total s := by
  intro s
  obtain ⟨p, paid, _⟩ := wallet_withdraw_witness
  refine ⟨p, paid, other_recipient s 0 1 p (by decide), paid_total s 0 p ?_⟩
  exact wallet_withdraw_conservation _ _ _ _ _ _ paid

end Basalt
