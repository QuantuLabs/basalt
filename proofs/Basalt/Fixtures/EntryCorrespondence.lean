/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryCorrespondence
import Basalt.Fixtures.ShellCases

/-! # Raw entry correspondence examples

Instantiates complete entry correspondence with a successful signed invocation and a malformed
instruction refusal in a concrete account ledger.
-/

open Aeneas Aeneas.Std Result WP Basalt.Shell basalt

namespace Basalt.EntryLedger


private theorem execute_fits : (4#u8 :: Cases.executeFields).length ≤ Usize.max := by
  simp [Cases.executeFields, Basalt.leBytes, BitVec.toLEBytes_length]
  scalar_tac

/-- The production execute fixture passes the vault as writable and signing to the callee. -/
theorem raw_execute_witness :
    ∃ x : Executed Cases.world Cases.identityCallee Cases.planned 90#u64
        Cases.vaultRef Cases.receiptRef Cases.targetRef Cases.sponsorRef [] Cases.executeFields,
      raw Cases.world Cases.identityOracle Cases.planned 90#u64
        (Slice.from [Cases.vaultRef, Cases.receiptRef, Cases.targetRef, Cases.sponsorRef]
          (by change 4 ≤ Usize.max; scalar_tac))
        (Slice.from (4#u8 :: Cases.executeFields) execute_fits) = .ok x.ledger ∧
      x.callMetas.entries = [⟨Cases.vaultRef, true, true⟩] := by
  rw [raw_eq_dispatch]
  simpa only [Slice.from_val] using Cases.execute_dispatch

/-- The same production opcode with an empty body refuses the instruction. -/
theorem raw_malformed_witness :
    raw Cases.world Cases.identityOracle Cases.planned 90#u64
      (Slice.from [Cases.vaultRef, Cases.receiptRef, Cases.targetRef, Cases.sponsorRef]
          (by change 4 ≤ Usize.max; scalar_tac))
      (Slice.from [4#u8] (by change 1 ≤ Usize.max; scalar_tac)) = .error .instruction := by
  rw [raw_eq_dispatch]
  exact Cases.malformed_dispatch _ _

end Basalt.EntryLedger
