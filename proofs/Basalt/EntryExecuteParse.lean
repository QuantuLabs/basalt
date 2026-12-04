/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryParse
import Basalt.EntryRoute

/-! # Execute instruction fields

The field reads of `program/src/entry.rs::execute` at source 0752b2c23156 agree with
`Shell.readExecute`. Malformed fields return before runtime operations.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem execute_word (bs : Bytes) (h : 8 ≤ bs.length) :
    Shell.word bs = .ok
      (core.num.U64.from_le_bytes (Array.from (bs.take 8) (by
        change (bs.take 8).length = 8
        simp only [List.length_take]; omega)), bs.drop 8) := by
  simp [Shell.word, chunk, fixed, List.length_take, Nat.min_eq_left h]

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem execute_shell_short (bs : Bytes) (h : bs.length < 17) :
    Shell.readExecute bs = .error .instruction := by
  by_cases h0 : 8 ≤ bs.length
  · by_cases h1 : 8 ≤ bs.length - 8
    · have h8 : 8 ≤ (bs.drop 8).length := by simpa using h1
      have empty : bs.drop 16 = [] := by apply List.drop_eq_nil_iff.mpr; omega
      simp [Shell.readExecute, execute_word bs h0, execute_word _ h8, empty,
        Bind.bind, Except.bind]
    · simp [Shell.readExecute, Shell.word, chunk, fixed, List.length_take, h0, h1,
        Bind.bind, Except.bind, pure, Except.pure]
  · simp [Shell.readExecute, Shell.word, chunk, fixed, List.length_take, h0,
      Bind.bind, Except.bind, pure, Except.pure]

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- Successful execute parsing provides the exact production reads and checked split. -/
theorem execute_fields_reads (fields : Slice U8) (req : ExecuteFields)
    (parsed : Shell.readExecute fields.val = .ok req) :
    17 ≤ fields.length ∧ req.count.val ≤ 61 ∧
    (core.convert.num.FromUsizeU8.from req.count).val = req.count.val ∧
    req.count.val ≤ fields.length - 17 ∧
    ∃ first second rest data : Slice U8,
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) fields ⟨8#usize⟩ = .ok first ∧
      entry.word first = .ok (.Ok req.nonce) ∧
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) fields ⟨8#usize, 16#usize⟩ =
          .ok second ∧
      entry.word second = .ok (.Ok req.expiry) ∧
      Slice.index_usize fields 16#usize = .ok req.count ∧
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) fields ⟨17#usize⟩ = .ok rest ∧
      rest.val = fields.val.drop 17 ∧
      core.slice.Slice.split_at rest (core.convert.num.FromUsizeU8.from req.count) =
        .ok (req.metas, data) ∧ data.val = req.data := by
  have h : 17 ≤ fields.val.length := by
    by_contra hn
    rw [execute_shell_short _ (by omega)] at parsed
    cases parsed
  have h0 : 8 ≤ fields.val.length := by omega
  have h1 : 8 ≤ (fields.val.drop 8).length := by simp only [List.length_drop]; omega
  have hd := List.drop_eq_getElem_cons (l := fields.val) (i := 16) (by omega :
    16 < fields.val.length)
  rw [Shell.readExecute, execute_word _ h0] at parsed
  simp only [Bind.bind, Except.bind] at parsed
  rw [execute_word _ h1] at parsed
  simp only [Bind.bind, Except.bind, List.drop_drop] at parsed
  rw [hd] at parsed
  by_cases hb : fields.val[16].val ≤ maxCpiAccounts
  · by_cases he : fields.val[16].val ≤ (fields.val.drop 17).length
    · simp only [check, hb, he, ↓reduceDIte, Except.bind, pure, Except.pure,
        Except.ok.injEq] at parsed
      subst req
      dsimp only
      let first := Slice.from (fields.val.take 8) (by scalar_tac)
      let second := Slice.from ((fields.val.drop 8).take 8) (by scalar_tac)
      let rest := fields.drop 17#usize
      let data := Slice.from ((fields.val.drop 17).drop fields.val[16].val) (by scalar_tac)
      have hc : (core.convert.num.FromUsizeU8.from fields.val[16]).val = fields.val[16].val :=
        core.convert.num.FromUsizeU8.from_val_eq _
      refine ⟨h, hb, hc, ?_, first, second, rest, data, ?_, ?_, ?_, ?_, ?_, ?_, by simp [rest],
        ?_, by simp [data]⟩
      · simpa only [List.length_drop] using he
      · simp [first, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, List.slice,
          show 8 ≤ fields.val.length by omega]
      · simpa only [first, Slice.from_val] using
          word_result first (by simp [first, List.length_take]; omega)
      · simp [second, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, List.slice,
          show 16 ≤ fields.val.length by omega]
      · simpa only [second, Slice.from_val] using
          word_result second (by simp [second, List.length_take, List.length_drop]; omega)
      · simp [Slice.index_usize, show 16 < fields.val.length by omega]
      · simp [rest, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeFromUsizeSlice,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, h]
      · have enough : fields.val[16].val ≤ fields.val.length - 17 := by
          simpa only [List.length_drop] using he
        simp [core.slice.Slice.split_at, rest, data, hc, enough, Slice.length,
          List.splitAt_eq]
    · have hn : ¬ fields.val[16].val ≤ fields.val.length - 17 := by
        simpa only [List.length_drop] using he
      simp [check, hb, hn, Bind.bind, Except.bind] at parsed
  · simp [check, hb, Bind.bind, Except.bind] at parsed

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- Every refused field layout returns the instruction error and leaves state untouched. -/
theorem execute_parse_refusal {H A C T R W : Type}
    (rt : entry.Runtime H A C T R W) (l : H) (v receipt target : A)
    (refs : Slice A) (fields : Slice U8) (e : Err)
    (refused : Shell.readExecute fields.val = .error e) :
    e = .instruction ∧ entry.execute rt l v receipt target refs fields =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, l) := by
  by_cases short : fields.length < 17
  · have err := execute_shell_short fields.val short
    rw [err] at refused
    exact ⟨(Except.error.inj refused).symm,
      execute_short rt l v receipt target refs fields short⟩
  · have h : 17 ≤ fields.val.length := by change ¬ fields.val.length < 17 at short; omega
    have h0 : 8 ≤ fields.val.length := by omega
    have h1 : 8 ≤ (fields.val.drop 8).length := by simp only [List.length_drop]; omega
    have hd := List.drop_eq_getElem_cons (l := fields.val) (i := 16) (by omega :
      16 < fields.val.length)
    rw [Shell.readExecute, execute_word _ h0] at refused
    simp only [Bind.bind, Except.bind] at refused
    rw [execute_word _ h1] at refused
    simp only [Bind.bind, Except.bind, List.drop_drop] at refused
    rw [hd] at refused
    have hc : (core.convert.num.FromUsizeU8.from fields.val[16]).val =
        fields.val[16].val := core.convert.num.FromUsizeU8.from_val_eq _
    have long : ¬ fields.len < 17#usize := by simpa using short
    have first_length : (fields.val.take 8).length = 8 := by
      simp only [List.length_take]; omega
    have second_length : ((fields.val.drop 8).take 8).length = 8 := by
      simp only [List.length_take, List.length_drop]; omega
    by_cases hb : fields.val[16].val ≤ maxCpiAccounts
    · by_cases he : fields.val[16].val ≤ fields.val.length - 17
      · simp [check, hb, he, Bind.bind, Except.bind, pure, Except.pure] at refused
      · have err : e = .instruction := by
          simpa [check, hb, he, Bind.bind, Except.bind] using refused.symm
        have too_many : core.convert.num.FromUsizeU8.from fields.val[16] ≤
            basalt_core.MAX_CPI_ACCOUNTS := by
          change (core.convert.num.FromUsizeU8.from fields.val[16]).val ≤ _
          simpa [hc, basalt_core.MAX_CPI_ACCOUNTS] using hb
        have too_short : (fields.drop 17#usize).len <
            core.convert.num.FromUsizeU8.from fields.val[16] := by
          change _ < (core.convert.num.FromUsizeU8.from fields.val[16]).val
          simp only [Slice.len_val, Slice.length, Slice.drop, List.length_drop, hc]
          simpa using he
        refine ⟨err, ?_⟩
        simp [entry.execute, long, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index,
          core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index,
          core.slice.index.SliceIndexRangeFromUsizeSlice,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index,
          Slice.length, List.slice, h0, show 16 ≤ fields.val.length by omega, h,
          entry.word, array_result, first_length, second_length,
          core.result.Result.Insts.CoreOpsTry.branch, Slice.index_usize,
          show 16 < fields.val.length by omega, lift, hc, hb, he, too_many, too_short,
          basalt_core.MAX_CPI_ACCOUNTS,
          entry.execute.MALFORMED]
    · have err : e = .instruction := by
        simpa [check, hb, Bind.bind, Except.bind] using refused.symm
      have too_many : basalt_core.MAX_CPI_ACCOUNTS <
          core.convert.num.FromUsizeU8.from fields.val[16] := by
        change _ < (core.convert.num.FromUsizeU8.from fields.val[16]).val
        simp only [hc]
        simpa [basalt_core.MAX_CPI_ACCOUNTS] using hb
      refine ⟨err, ?_⟩
      simp [entry.execute, long, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeToUsizeSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index,
        core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        Slice.length, List.slice, h0, show 16 ≤ fields.val.length by omega, h,
        entry.word, array_result, first_length, second_length,
        core.result.Result.Insts.CoreOpsTry.branch, Slice.index_usize,
        show 16 < fields.val.length by omega, lift, hc, hb, too_many,
        basalt_core.MAX_CPI_ACCOUNTS, entry.execute.MALFORMED]

/-- A zero-count header provides an accepted execute field layout. -/
theorem execute_fields_witness :
    ∃ req, Shell.readExecute (List.replicate 17 0#u8) = .ok req := by
  refine ⟨⟨0#u64, 0#u64, 0#u8, Slice.from [] (by scalar_tac), [], by decide,
    by decide⟩, ?_⟩
  rfl

/-- The empty header is a concrete refused layout. -/
theorem execute_fields_empty_refused :
    Shell.readExecute [] = .error .instruction :=
  execute_shell_short [] (by decide)

end Basalt.EntryLedger
