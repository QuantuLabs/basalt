/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger

/-! # Withdrawal and plan field parsing

Proves that translated instruction field reads return the model's exact words and address or
matching refusal, independently of wallet state transitions.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false in
private theorem shell_word_result (bs : Bytes) (h : 8 ≤ bs.length) :
    Shell.word bs = .ok
      (core.num.U64.from_le_bytes
        (Array.from (bs.take 8) (by
          change (bs.take 8).length = 8
          simp only [List.length_take]
          omega)), bs.drop 8) := by
  simp [Shell.word, chunk, fixed, List.length_take, Nat.min_eq_left h]

set_option autoImplicit false in
-- The parser cases share reductions for the slices and Rust result constructors.
set_option linter.unusedSimpArgs false in
private theorem shell_plan_refusal (bs : Bytes) (h : bs.length ≠ 48) :
    Shell.planFields bs = .error .instruction := by
  by_cases h0 : 8 ≤ bs.length
  · by_cases h1 : 16 ≤ bs.length
    · have h8 : 8 ≤ (bs.drop 8).length := by simp only [List.length_drop]; omega
      have hn : bs.length - 16 ≠ 32 := by omega
      simp [Shell.planFields, shell_word_result bs h0,
        shell_word_result (bs.drop 8) h8, fixed, hn, Bind.bind, Except.bind, pure, Except.pure]
    · have hn : ¬ 8 ≤ bs.length - 8 := by omega
      simp [Shell.planFields, Shell.word, chunk, fixed, List.length_take,
        Nat.min_eq_left h0, h0, hn, Bind.bind, Except.bind, pure, Except.pure]
  · simp [Shell.planFields, Shell.word, chunk, fixed, List.length_take,
      h0, Bind.bind, Except.bind, pure, Except.pure]

set_option autoImplicit false in
-- The parser cases share reductions for the slices and Rust result constructors.
set_option linter.unusedSimpArgs false in
/-- The generated plan parser equals the shell parser on every instruction slice. -/
theorem plan_fields_result (s : Slice U8) :
    entry.plan_fields s = .ok (match Shell.planFields s.val with
      | .ok fields => .Ok fields
      | .error _ => .Err solana_program_error.ProgramError.InvalidInstructionData) := by
  by_cases h : s.val.length = 48
  · have hlen : s.len = 48#usize := by
      apply UScalar.eq_of_val_eq
      simpa using h
    have h0 : 8 ≤ s.val.length := by omega
    have h1 : 8 ≤ (s.val.drop 8).length := by simp [h]
    simp [entry.plan_fields, hlen, core.slice.Slice.split_at, Slice.length,
      List.splitAt_eq, List.length_drop, List.length_take, h, word_result, array_result,
      Shell.planFields, shell_word_result s.val h0,
      shell_word_result (s.val.drop 8) h1,
      fixed, Bind.bind, Except.bind, pure, Except.pure,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
  · have hlen : s.len ≠ 48#usize := by
      intro he
      apply h
      simpa using congrArg UScalar.val he
    rw [shell_plan_refusal s.val h]
    simp [entry.plan_fields, hlen]

set_option autoImplicit false in
-- The parser cases share reductions for the slices and Rust result constructors.
set_option linter.unusedSimpArgs false in
private theorem shell_withdraw_length (bs : Bytes) (a n e : U64)
    (parsed : withdrawFields bs = .ok (a, n, e)) : bs.length = 24 := by
  by_cases h0 : 8 ≤ bs.length
  · by_cases h1 : 8 ≤ bs.length - 8
    · by_cases h2 : 8 ≤ bs.length - 16
      · have h8 : 8 ≤ (bs.drop 8).length := by simpa using h1
        have h16 : 8 ≤ ((bs.drop 8).drop 8).length := by
          simp only [List.length_drop]
          omega
        rw [withdrawFields, shell_word_result bs h0] at parsed
        simp only [Bind.bind, Except.bind] at parsed
        rw [shell_word_result (bs.drop 8) h8] at parsed
        simp only [Bind.bind, Except.bind] at parsed
        rw [shell_word_result ((bs.drop 8).drop 8) h16] at parsed
        simp only [Bind.bind, Except.bind, List.drop_drop] at parsed
        by_cases empty : bs.drop 24 = []
        · have hd := congrArg List.length empty
          simp only [List.length_drop, List.length_nil] at hd
          omega
        · simp [check, empty] at parsed
      · simp [withdrawFields, Shell.word, chunk, fixed, List.length_take,
          h0, h1, h2, Bind.bind, Except.bind, pure, Except.pure] at parsed
    · simp [withdrawFields, Shell.word, chunk, fixed, List.length_take,
        h0, h1, Bind.bind, Except.bind, pure, Except.pure] at parsed
  · simp [withdrawFields, Shell.word, chunk, fixed, List.length_take,
      h0, Bind.bind, Except.bind, pure, Except.pure] at parsed

set_option autoImplicit false in
-- The parser cases share reductions for the slices and Rust result constructors.
set_option linter.unusedSimpArgs false in
/-- Withdrawal parsing supplies exactly the three range reads used by the generated handler. -/
theorem withdraw_fields_reads (s : Slice U8) (amount nonce expiry : U64)
    (parsed : withdrawFields s.val = .ok (amount, nonce, expiry)) :
    s.len = 24#usize ∧ ∃ first second third : Slice U8,
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
        { «end» := 8#usize } = .ok first ∧
      entry.word first = .ok (.Ok amount) ∧
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := 8#usize, «end» := 16#usize } = .ok second ∧
      entry.word second = .ok (.Ok nonce) ∧
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
        { start := 16#usize } = .ok third ∧
      entry.word third = .ok (.Ok expiry) := by
  have h := shell_withdraw_length s.val amount nonce expiry parsed
  have hlen : s.len = 24#usize := by
    apply UScalar.eq_of_val_eq
    simpa using h
  let first := Slice.from (s.val.take 8) (by scalar_tac)
  let second := Slice.from ((s.val.drop 8).take 8) (by scalar_tac)
  let third := s.drop 16#usize
  have hf : first.val.length = 8 := by simp [first, h]
  have hs : second.val.length = 8 := by simp [second, h]
  have ht : third.val.length = 8 := by simp [third, h]
  have tail_eq : (s.val.drop 16).take 8 = s.val.drop 16 := by
    apply List.take_of_length_le
    simp [h]
  have fields :
      (core.num.U64.from_le_bytes (Array.from first.val hf),
        core.num.U64.from_le_bytes (Array.from second.val hs),
        core.num.U64.from_le_bytes (Array.from third.val ht)) = (amount, nonce, expiry) := by
    simpa [withdrawFields, Shell.word, chunk, fixed, List.length_take,
      h, check, Bind.bind, Except.bind, pure, Except.pure,
      first, second, third, tail_eq] using parsed
  have ha := congrArg Prod.fst fields
  have hn := congrArg (fun x : U64 × U64 × U64 => x.2.1) fields
  have he := congrArg (fun x : U64 × U64 × U64 => x.2.2) fields
  dsimp only at ha hn he
  refine ⟨hlen, first, second, third, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, h, first,
      List.slice]
  · rw [word_result first hf, ha]
  · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, h, second,
      List.slice]
  · rw [word_result second hs, hn]
  · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, h, third]
  · rw [word_result third ht, he]

set_option autoImplicit false in
-- The parser cases share reductions for the slices and Rust result constructors.
set_option linter.unusedSimpArgs false in
/-- The shell refuses withdrawal fields of every length other than 24. -/
theorem withdraw_fields_length_refusal (bs : Bytes) (length : bs.length ≠ 24) :
    withdrawFields bs = .error .instruction := by
  by_cases h0 : 8 ≤ bs.length
  · by_cases h1 : 8 ≤ bs.length - 8
    · by_cases h2 : 8 ≤ bs.length - 16
      · have h8 : 8 ≤ (bs.drop 8).length := by simpa using h1
        have h16 : 8 ≤ ((bs.drop 8).drop 8).length := by
          simp only [List.length_drop]
          omega
        have empty : bs.drop 24 ≠ [] := by
          intro he
          have hd := congrArg List.length he
          simp only [List.length_drop, List.length_nil] at hd
          omega
        rw [withdrawFields, shell_word_result bs h0]
        simp only [Bind.bind, Except.bind]
        rw [shell_word_result (bs.drop 8) h8]
        simp only [Bind.bind, Except.bind]
        rw [shell_word_result ((bs.drop 8).drop 8) h16]
        simp [check, empty, Bind.bind, Except.bind]
      · simp [withdrawFields, Shell.word, chunk, fixed, List.length_take,
          h0, h1, h2, Bind.bind, Except.bind, pure, Except.pure]
    · simp [withdrawFields, Shell.word, chunk, fixed, List.length_take,
        h0, h1, Bind.bind, Except.bind, pure, Except.pure]
  · simp [withdrawFields, Shell.word, chunk, fixed, List.length_take,
      h0, Bind.bind, Except.bind, pure, Except.pure]

set_option autoImplicit false in
/-- A non-24-byte withdrawal is refused before runtime account operations. -/
theorem withdraw_length_refusal {H Account Call Rent ReadGuard WriteGuard : Type}
    (rt : entry.Runtime H Account Call Rent ReadGuard WriteGuard)
    (state : H) (vault recipient receipt sponsor : Account) (s : Slice U8)
    (length : s.val.length ≠ 24) :
    entry.withdraw rt state vault recipient receipt sponsor s =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, state) := by
  have hn : s.len ≠ 24#usize := by
    intro he
    apply length
    simpa using congrArg UScalar.val he
  simp [entry.withdraw, hn]

set_option autoImplicit false in
/-- The generated successful tuple is precisely the shell's successful tuple. -/
theorem plan_fields_ok_iff (s : Slice U8) (nonce expiry : U64) (head : Addr) :
    entry.plan_fields s = .ok (.Ok (nonce, expiry, head)) ↔
      Shell.planFields s.val = .ok (nonce, expiry, head) := by
  rw [plan_fields_result]
  cases Shell.planFields s.val <;> simp

set_option autoImplicit false in
/-- Every length other than 48 is malformed plan instruction data. -/
theorem plan_fields_length_refusal (s : Slice U8) (length : s.val.length ≠ 48) :
    entry.plan_fields s =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  rw [plan_fields_result, shell_plan_refusal s.val length]

/-- An empty instruction slice is refused by the production plan parser. -/
theorem plan_fields_empty_refused :
    entry.plan_fields (Aeneas.Std.Array.empty U8).to_slice =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  apply plan_fields_length_refusal
  decide

/-- Every failed payment-plan field parse has the instruction-data refusal class. -/
theorem shell_plan_error (bs : Bytes) (e : Err) (refused : Shell.planFields bs = .error e) :
    e = .instruction := by
  by_cases len : bs.length = 48
  · have h₁ : 8 ≤ bs.length := by omega
    have h₂ : 8 ≤ (bs.drop 8).length := by simp [len]
    simp [Shell.planFields, shell_word_result bs h₁, shell_word_result _ h₂, fixed, len,
      Bind.bind, Except.bind, pure, Except.pure] at refused
  · rw [shell_plan_refusal bs len] at refused
    exact (Except.error.inj refused).symm

/-- Every field parser refusal retains its code at the generated plan parser. -/
theorem plan_fields_code (s : Slice U8) :
    entry.plan_fields s = .ok (match Shell.planFields s.val with
      | .ok f => .Ok f | .error e => .Err (code e)) := by
  rw [plan_fields_result]
  cases h : Shell.planFields s.val with
  | ok f => rfl
  | error e => rw [shell_plan_error _ _ h]; rfl

/-- The 24-byte withdrawal layout admits exactly three little-endian words. -/
theorem withdraw_fields_exist (bs : Bytes) (h : bs.length = 24) :
    ∃ a n e, withdrawFields bs = .ok (a, n, e) := by
  have h₁ : 8 ≤ bs.length := by omega
  have h₂ : 8 ≤ (bs.drop 8).length := by simp [h]
  have h₃ : 8 ≤ (bs.drop 16).length := by simp [h]
  have last : bs.drop 24 = [] := by simp [h]
  simp [withdrawFields, shell_word_result bs h₁, shell_word_result _ h₂,
    shell_word_result _ h₃, last, check, Bind.bind, Except.bind, pure, Except.pure]

end Basalt.EntryLedger
