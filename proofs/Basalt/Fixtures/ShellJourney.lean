/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellNomInit
import Basalt.Fixtures.ShellNomReceipt
import Basalt.Fixtures.ShellNomPay

/-! # Complete receipt-backed withdrawal journey

Composes initialization, receipt begin and advances, withdrawal and receipt closure into a
successful account-model journey and carries reachability across its stages. The journey uses
the nominal fixture's test cryptographic interface.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

private theorem next_reachable {l out : Ledger 6} {refs : List (Ref 6)} {data : Bytes}
    (entry : Reachable (world withdrawBytes) unchangedCallee l)
    (step : dispatch (world withdrawBytes) unchangedCallee unusedOracle l 90#u64 refs data = .ok out) :
    Reachable (world withdrawBytes) unchangedCallee out := by
  simpa only [step, commit] using Reachable.dispatch entry unusedOracle 90#u64 refs data

/-- The six-instruction fixture has sound conforming receipts and reaches a ledger with balances
1007, 97, 43, and zero at positions zero, one, three, and four, a cleared System-owned receipt, and
decoded vault nonce one. -/
theorem nominal_complete :
    ReceiptSound (world withdrawBytes).crypto ∧ ReceiptLayout (world withdrawBytes).crypto ∧
    ∃ (final : Ledger 6) (record : Record),
      nominalJourney = .ok final ∧ Reachable (world withdrawBytes) unchangedCallee final ∧
      (final 0).lamports = 1007#u64 ∧ (final 1).lamports = 97#u64 ∧
      (final 3).lamports = 43#u64 ∧ (final 4).lamports = 0#u64 ∧
      (final 4).owner = systemId ∧ (final 4).data.length = 0 ∧
      decode (final 1).data = .ok (some record) ∧ record.nonce = 1#u64 := by
  obtain ⟨paid, bytes, withdrew, accounts, record, read, nonce⟩ := nominal_withdraw
  have sponsor : paid 0 = initial 0 := by
    simp +decide [accounts, verifiedLedger, initializedLedger, put, Function.update]
  have receipt : paid 4 = {initial 4 with data := verified} := by
    simp +decide [accounts, verifiedLedger, initializedLedger, put, Function.update]
  let final := put (put paid 0 {initial 0 with lamports := 1007#u64}) 4 (closedReceipt (paid 4))
  have closed := nominal_close paid sponsor receipt
  have instructions : nominalJourney = .ok final := by
    simp only [nominalJourney, nominal_initialize, Bind.bind, Except.bind, nominal_begin,
      nominal_five, nominal_two, withdrew, closed, final]
  have reachable := next_reachable (next_reachable (next_reachable (next_reachable
    (next_reachable (next_reachable initial_reachable nominal_initialize) nominal_begin)
    nominal_five) nominal_two) withdrew) closed
  refine ⟨nominal_sound, layout _, final, record, instructions, reachable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nonce⟩
  all_goals simp +decide [final, accounts, put, Function.update, closedReceipt, emptyReceiptData,
    Slice.length, read]

end Basalt.Shell.Fixture
