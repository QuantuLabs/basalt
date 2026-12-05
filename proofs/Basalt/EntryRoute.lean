/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger
import Basalt.EntryPrelude

/-! # Instruction opcode dispatch

Identifies the handler, fields and account views selected by translated dispatch after cursor
validation, including empty input, unknown opcodes and refusal rollback.
-/

open Aeneas Aeneas.Std Result Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {H A C T R W : Type} (rt : entry.Runtime H A C T R W) (h : H)

/-- A loader instruction containing one tag and its remaining bytes. -/
def instruction (tag : U8) (fields : Slice U8) (fits : fields.length < Usize.max) : Slice U8 :=
  Slice.from (tag :: fields.val) (by change fields.val.length < _ at fits; simpa using fits)

private theorem instruction_fields (tag : U8) (f : Slice U8) (fits : f.length < Usize.max) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (instruction tag f fits) ⟨1#usize⟩ = .ok f := by
  have enough : (1#usize).val ≤ (instruction tag f fits).length := by simp [instruction]
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, ite_eq_left enough]
  congr 1
  apply Slice.ext
  simp [Slice.drop, instruction]

private theorem instruction_tag (tag : U8) (f : Slice U8) (fits : f.length < Usize.max) :
    Slice.index_usize (instruction tag f fits) 0#usize = .ok tag := by
  simp [Slice.index_usize, instruction]

private theorem instruction_nonempty (tag : U8) (f : Slice U8) (fits : f.length < Usize.max) :
    core.slice.Slice.is_empty (instruction tag f fits) = .ok false := by
  simp [core.slice.Slice.is_empty, instruction]

/-- Empty instruction data is refused before any runtime operation. -/
theorem dispatch_empty (accounts : Slice A) :
    entry.dispatch rt h accounts (Slice.from [] (by scalar_tac)) =
      .ok (.Err .InvalidInstructionData, h) := by
  simp [entry.dispatch, core.slice.Slice.is_empty]

/-- Opcode 0 passes its account views and field slice to `entry::initialize`. -/
theorem dispatch_initialize (p v s : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [p, v, s] (by scalar_tac)) (instruction 0#u8 f fits) =
      entry.initialize rt h p v s f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Four-account withdrawal retains its explicit sponsor. -/
theorem dispatch_withdraw (v r t s : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [v, r, t, s] (by scalar_tac)) (instruction 1#u8 f fits) =
      entry.withdraw rt h v r t s f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Three-account withdrawal uses its recipient as sponsor. -/
theorem dispatch_withdraw_self (v r t : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [v, r, t] (by scalar_tac)) (instruction 1#u8 f fits) =
      entry.withdraw rt h v r t r f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Opcode 2 retains its explicit sponsor. -/
theorem dispatch_authorize (v t s : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [v, t, s] (by scalar_tac)) (instruction 2#u8 f fits) =
      entry.authorize rt h v t s f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Opcode 3 passes its account views and field slice to `entry::claim`. -/
theorem dispatch_claim (v r : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [v, r] (by scalar_tac)) (instruction 3#u8 f fits) =
      entry.claim rt h v r f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Opcode 5 passes its account views and field slice to `entry::begin`. -/
theorem dispatch_begin (s r : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [s, r] (by scalar_tac)) (instruction 5#u8 f fits) =
      entry.begin rt h s r f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Opcode 6 passes its account views and field slice to `entry::advance`. -/
theorem dispatch_advance (s r : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [s, r] (by scalar_tac)) (instruction 6#u8 f fits) =
      entry.advance rt h s r f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Opcode 7 passes its account views and field slice to `entry::close`. -/
theorem dispatch_close (s r : A) (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from [s, r] (by scalar_tac)) (instruction 7#u8 f fits) =
      entry.close rt h s r f := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [Slice.index_usize]
  rfl

/-- Execute receives the entire account slice, including every extra account in order. -/
theorem dispatch_execute (v r t s : A) (xs : List A) (bound : (v :: r :: t :: s :: xs).length ≤ Usize.max)
    (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h (Slice.from (v :: r :: t :: s :: xs) bound) (instruction 4#u8 f fits) =
      entry.execute rt h v r t s (Slice.from (v :: r :: t :: s :: xs) bound) f := by
  have enough : 4#usize ≤ Slice.len (Slice.from (v :: r :: t :: s :: xs) bound) := by
    change (4#usize).val ≤ (Slice.len _).val
    simp
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [enough, Slice.index_usize]
  rfl

/-- Short execute fields always return the instruction-data error before account access. -/
theorem execute_short (v r t s : A) (accounts : Slice A) (f : Slice U8) (short : f.length < 17) :
    entry.execute rt h v r t s accounts f = .ok (.Err .InvalidInstructionData, h) := by
  have lt : Slice.len f < 17#usize := by simpa using short
  simp only [entry.execute, lt, ↓reduceIte, entry.execute.MALFORMED]

/-- Unknown tags take the instruction-data error independently of account count. -/
theorem dispatch_unknown (accounts : Slice A) (tag : U8) (unknown : 7 < tag.val)
    (f : Slice U8) (fits : f.length < Usize.max) :
    entry.dispatch rt h accounts (instruction tag f fits) =
      .ok (.Err .InvalidInstructionData, h) := by
  simp only [entry.dispatch, instruction_nonempty, instruction_fields, instruction_tag,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  split <;> first | (exfalso; revert unknown; decide) | simp_all

/-- The production account-count, cursor and dispatch calls on the loader's input slices. -/
def raw {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c) (l : Ledger n) (slot : U64)
    (accounts : Slice (Ref n)) (data : Slice U8) : Res (Ledger n) :=
  outcome (data.val.head? == some 0#u8) (do
    let checked ← entry.account_count accounts.len
    match checked with
    | .Err e => .ok (.Err e, l)
    | .Ok () =>
      let (seen, _) ← entry.read_accounts (accountReader accounts.val) accounts.len ()
      match seen with
      | .Err e => .ok (.Err e, l)
      | .Ok () =>
        entry.dispatch (runtime w o slot (accounts.val.head?.map Ref.idx)) l accounts data)

/-- Account-count and duplicate refusals precede every opcode and instruction-data read. -/
theorem raw_checks {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c) (l : Ledger n)
    (slot : U64) (accounts : Slice (Ref n)) (data : Slice U8) :
    raw w o l slot accounts data =
      if 0 < accounts.length ∧ accounts.length ≤ 64 then
        if (accounts.val.map Ref.idx).Nodup then dispatch w o l slot accounts data
        else .error .argument
      else .error .argument := by
  unfold raw
  rw [account_count_eq, read_accounts_eq accounts.val accounts.len (Slice.len_val accounts)]
  simp only [Slice.len_val]
  by_cases count : 0 < accounts.length ∧ accounts.length ≤ 64
  · by_cases fresh : (accounts.val.map Ref.idx).Nodup
    · simp only [count, true_and, fresh, ↓reduceIte, bind_ok, dispatch]
      rfl
    · simp only [count, true_and, fresh, ↓reduceIte, bind_ok]
      rfl
  · simp only [count, ↓reduceIte, bind_ok, outcome_err, errorClass]

/-- The entry ledger is the committed result of any refusal from the parsed production entry. -/
theorem refusal_unchanged {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (l : Ledger n) (slot : U64) (refs : Slice (Ref n)) (data : Slice U8) (e : Err)
    (refused : raw w o l slot refs data = .error e) :
    commit l (raw w o l slot refs data) = l := by
  rw [refused]
  rfl

end Basalt.EntryLedger
