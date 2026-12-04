/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellReceipt
import Basalt.Fixtures.Helpers

/-! # Receipt seed and refund examples

Checks concrete sponsored receipt seed and close-refund values in the account model.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell


/-- Concrete full refund and overflow cases use the extracted Rust decision. -/
theorem receipt_refund_values :
    basalt_core.refund 5#u64 7#u64 = .ok (.Ok 12#u64) ∧
    basalt_core.refund 18446744073709551615#u64 1#u64 = .ok (.Err .Overflow) := by
  exact Basalt.balances_witness.2.2

/-- A 16-byte all-zero seed is accepted by the exact array parser. -/
theorem receipt_seed_value : ∃ seed : ReceiptSeed,
    fixed 16#usize (List.replicate 16 0#u8) = .ok seed ∧ seed.val = List.replicate 16 0#u8 := by
  exact ⟨Aeneas.Std.Array.from (List.replicate 16 0#u8) (by scalar_tac), rfl, rfl⟩

end Basalt.Shell
