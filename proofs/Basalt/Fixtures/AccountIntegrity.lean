/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellIntegrity

/-! # Receipt allocation and reallocation examples

Provides concrete reachability witnesses for System allocation of a blank receipt and for
closing and reallocating a receipt account.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell


/-- A one-cell empty System ledger admits the explicit 93-byte allocation. -/
theorem system_allocate93_witness (w : World 1) :
    let l : Ledger 1 := fun _ => ⟨systemId, 7#u64, emptyReceiptData, false⟩
    ∃ a : SystemAllocation w l ⟨0, by decide⟩,
      (a.ledger ⟨0, by decide⟩).owner = w.program ∧
      (a.ledger ⟨0, by decide⟩).data = blank := by
  dsimp
  apply system_allocate_receipt
  simp [emptyReceiptData, Slice.length]

/-- The concrete close transformer clears a seven-lamport receipt before reallocation. -/
theorem close_reallocate93_witness (w : World 1) :
    let l : Ledger 1 := fun _ => closedReceipt ⟨w.program, 7#u64, blank, false⟩
    (l ⟨0, by decide⟩).lamports = 0#u64 ∧
    ∃ a : SystemAllocation w l ⟨0, by decide⟩,
      (a.ledger ⟨0, by decide⟩).owner = w.program ∧
      (a.ledger ⟨0, by decide⟩).data = blank := by
  dsimp
  constructor
  · rfl
  · apply system_allocate_receipt
    simp [closedReceipt, emptyReceiptData, Slice.length]

end Basalt.Shell
