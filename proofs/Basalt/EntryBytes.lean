/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Entry
import Basalt.Shell

/-! # Extracted instruction byte primitives

Exact results for `program/src/entry.rs` array conversion and shared array comparison.
These lemmas concern byte parsing and comparison, independently of runtime account operations.
The instruction source is pinned at SHA-256 prefix 17235294f2dd.
-/
open Aeneas Aeneas.Std

namespace Basalt.EntryLedger

set_option autoImplicit false

open basalt.entry.array.closure.Insts in
/-- `entry::array` retains every byte at the required length and rejects other lengths. -/
theorem array_result (n : Usize) (s : Slice U8) :
    basalt.entry.array n s =
      if h : s.val.length = n.val then
        .ok (.Ok (Array.from s.val h))
      else .ok (.Err basalt.solana_program_error.ProgramError.InvalidInstructionData) := by
  unfold basalt.entry.array core.array.TryFromSharedArraySlice.try_from
  by_cases h : s.len = n
  · have hn : s.val.length = n.val := by simpa using congrArg UScalar.val h
    simp [h, hn, core.result.Result.map_err]
  · have hn : s.val.length ≠ n.val := by
      intro hn
      apply h
      apply UScalar.eq_of_val_eq
      simpa using hn
    simp [h, hn, core.result.Result.map_err,
      CoreOpsFunctionFnOnceTupleTryFromSliceErrorProgramError.call_once]

/-- Shared fixed-byte array comparison computes the decidable inequality Boolean. -/
theorem array_ne_result (n : Usize) (a b : Array U8 n) :
    core.cmp.impls.PartialEqShared.ne
      (basalt.Array.Insts.CoreCmpPartialEqArray n core.cmp.PartialEqU8) a b =
      .ok (decide (a ≠ b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 a.to_slice b.to_slice (by
      intro x y
      simp [core.cmp.impls.PartialEqU8.ne])
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      ⦃ r => r ↔ a = b ⦄ := by
    simpa [core.slice.cmp.PartialEqSlice.eq, core.array.equality.PartialEqArray.eq,
      Array.length_to_slice, Array.length, Slice.eq_iff, Array.eq_iff] using hs
  cases hr : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b with
  | ret r =>
    rw [hr, WP.spec_ok] at he
    simp only [core.cmp.impls.PartialEqShared.ne,
      core.array.equality.PartialEqArray.ne, hr]
    cases r <;> simp_all
  | vis e k => simp [hr] at he
  | div => simp [hr] at he

/-- A matching slice is returned as the exact fixed-size array. -/
theorem array_result_of_length (n : Usize) (s : Slice U8)
    (h : s.val.length = n.val) :
    basalt.entry.array n s = .ok (.Ok (Array.from s.val h)) := by
  rw [array_result, dite_eq_left h]

/-- `entry::word` decodes all eight bytes in little-endian order. -/
theorem word_result (s : Slice U8) (h : s.val.length = 8) :
    basalt.entry.word s =
      .ok (.Ok (core.num.U64.from_le_bytes (Array.from s.val h))) := by
  unfold basalt.entry.word
  rw [array_result_of_length 8#usize s h]
  simp [core.result.Result.Insts.CoreOpsTry.branch, lift]

/-- A fixed array survives conversion to a slice and back. -/
theorem array_to_slice_result (n : Usize) (a : Array U8 n) :
    basalt.entry.array n a.to_slice = .ok (.Ok a) := by
  rw [array_result_of_length n a.to_slice (by simp)]
  simp

/-- A concrete eight-byte input satisfies the decoding length requirement. -/
theorem word_length_witness :
    (Array.make 8#usize
      [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]).to_slice.val.length = 8 := by
  decide

/-- A zero-length slice cannot parse as a one-byte array. -/
theorem array_length_negative :
    basalt.entry.array 1#usize (Aeneas.Std.Array.empty U8).to_slice =
      .ok (.Err basalt.solana_program_error.ProgramError.InvalidInstructionData) := by
  rw [array_result]
  simp only [Array.val_to_slice, Array.property]
  rfl

end Basalt.EntryLedger
