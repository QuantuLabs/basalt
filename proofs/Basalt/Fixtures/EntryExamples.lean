/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryInit
import Basalt.EntryClaim
import Basalt.EntryExecute
import Basalt.EntryReceipt

/-! # Entry parser and account-reader examples

Checks fixed-array conversion, initial byte writes, withdrawal and execute fields, account-count
limits and duplicate-reference admission on concrete inputs.
-/

open Aeneas Aeneas.Std Result WP Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false
variable {n : Nat}

/-- A zero-length slice cannot parse as a one-byte array. -/
theorem array_length_negative :
    basalt.entry.array 1#usize (Aeneas.Std.Array.empty U8).to_slice =
      .ok (.Err basalt.solana_program_error.ProgramError.InvalidInstructionData) := by
  rw [array_result]
  simp only [Array.val_to_slice, Array.property]
  rfl

/-- The byte block accepts the zero-filled System allocation and returns the model bytes. -/
theorem initial_write_zero_result :
    initialWrite (Array.repeat 81#usize 0#u8).to_slice systemId systemId 0#u8 =
      .ok (initialData systemId systemId 0#u8) :=
  initial_write_result _ _ _ _ (by decide)

/-- The byte block refuses a short buffer at its first extracted slice operation. -/
theorem initial_write_short_refusal :
    initialWrite (Aeneas.Std.Array.empty U8).to_slice systemId systemId 0#u8 =
      Result.fail .panic := by
  simp [initialWrite, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]

/-- Three zero words provide a concrete accepted withdrawal field layout. -/
theorem withdraw_fields_witness :
    withdrawFields (List.replicate 24 0#u8) = .ok (0#u64, 0#u64, 0#u64) := by
  decide

/-- A zero-count header provides an accepted execute field layout. -/
theorem execute_fields_witness :
    ∃ req, Shell.readExecute (List.replicate 17 0#u8) = .ok req := by
  refine ⟨⟨0#u64, 0#u64, 0#u8, Slice.from [] (by scalar_tac), [], by decide,
    by decide⟩, ?_⟩
  rfl

/-- The count check accepts the upper endpoint. -/
theorem account_count_positive : basalt.entry.account_count 64#usize = ok (.Ok ()) := by
  rw [account_count_eq]
  rfl

/-- The count check refuses the first count beyond the upper endpoint. -/
theorem account_count_negative : basalt.entry.account_count 65#usize =
    ok (.Err basalt.solana_program_error.ProgramError.InvalidArgument) := by
  rw [account_count_eq]
  rfl

/-- A single current account is accepted. -/
theorem read_accounts_positive :
    basalt.entry.read_accounts
      (accountReader ([⟨⟨0, by decide⟩, false, false⟩] : List (Shell.Ref 1)))
      1#usize () = ok (.Ok (), ()) := by
  rw [read_accounts_eq _ _ (by rfl)]
  rfl

/-- Reusing the first identity is refused even when the reference flags differ. -/
theorem read_accounts_negative :
    basalt.entry.read_accounts
      (accountReader ([⟨⟨0, by decide⟩, false, false⟩,
        ⟨⟨0, by decide⟩, true, true⟩] : List (Shell.Ref 1)))
      2#usize () =
      ok (.Err basalt.solana_program_error.ProgramError.InvalidArgument, ()) := by
  rw [read_accounts_eq _ _ (by rfl)]
  rfl

end Basalt.EntryLedger
