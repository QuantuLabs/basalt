/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger
import Basalt.EntryBytes

/-! # Receipt sponsorship and lifecycle correspondence

Relates translated sponsorship, close and advance to the account-ledger receipt model and proves
begin refusal on truncated fixed prefixes. Runtime account access uses the ledger interpretation
and receipt operations use the world's cryptographic interface.
-/

open Aeneas Aeneas.Std Result Basalt.Shell

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat}

/-- The sponsorship result depends on the bytes of its seed slice. -/
private theorem sponsored_bytes_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : Slice U8) (bytes : Bytes) (same : seed.val = bytes) :
    basalt.entry.sponsored (runtime w o slot v) l sponsor receipt seed =
      .ok (match sponsoredReceipt w l sponsor receipt bytes with
        | .ok _ => (.Ok (), l)
        | .error e => (.Err (code e), l)) := by
  subst bytes
  unfold basalt.entry.sponsored sponsoredReceipt
  simp only [runtime, bind_ok, lift, array_ne_result]
  by_cases hs : sponsor.signer = true <;> by_cases hw : receipt.writable = true <;>
    by_cases ho : (l receipt.idx).owner = w.program <;>
    by_cases hd : w.addr receipt.idx =
      w.crypto.sha256 ((w.addr sponsor.idx).val ++ (seed.val ++ w.program.val)) <;>
    simp [hs, hw, ho, hd, check, code, Bind.bind, Except.bind,
      pure, Except.pure,
      Array.to_slice, List.flatMap_cons, List.flatMap_nil,
      List.append_assoc]

/-- Sponsored checks agree, including every refusal, without account mutation. -/
theorem sponsored_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : Slice U8) :
    basalt.entry.sponsored (runtime w o slot v) l sponsor receipt seed =
      .ok (match sponsoredReceipt w l sponsor receipt seed.val with
        | .ok _ => (.Ok (), l)
        | .error e => (.Err (code e), l)) := by
  have result := sponsored_bytes_result w o slot v l sponsor receipt seed seed.val rfl
  cases h : sponsoredReceipt w l sponsor receipt seed.val <;> simpa only [h] using result

/-- Begin and advance pass all sixteen bytes of their parsed seed to the shared check. -/
theorem sponsored_array_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : ReceiptSeed) :
    basalt.entry.sponsored (runtime w o slot v) l sponsor receipt seed.to_slice =
      .ok (match sponsoredReceipt w l sponsor receipt seed.val with
        | .ok _ => (.Ok (), l)
        | .error e => (.Err (code e), l)) := by
  have result := sponsored_bytes_result w o slot v l sponsor receipt seed.to_slice seed.val
    (Array.val_to_slice seed)
  cases h : sponsoredReceipt w l sponsor receipt seed.val <;> simpa only [h] using result

private theorem receipt_outcome_ok (initializing : Bool)
    (r : core.result.Result Unit Code) (l : Ledger n) :
    outcome initializing (.ok (r, l)) =
      match r with
      | .Ok () => .ok l
      | .Err e => .error (errorClass initializing e) := by
  unfold outcome Result.cases Result.ok
  exact Aeneas.Data.Coinductive.ITree.cases.ret
    (E := RustEffect) (R := core.result.Result Unit Code × Ledger n)
    (motive := fun _ => Res (Ledger n))
    (r := fun x => match x with
      | (v, ledger) => match v with
        | .Ok () => .ok ledger
        | .Err e => .error (errorClass initializing e))
    (d := .error .runtime) (v := fun _ _ => .error .runtime) (x := (r, l))

/-- Equal-length slices use the standard shared-array equality operation. -/
private theorem slice_array_eq_result (width : Usize) (s : Slice U8)
    (a : Array U8 width) (len : s.val.length = width.val) :
    basalt.Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a =
      .ok (decide (s.val = a.val)) := by
  have slen : s.len = width := UScalar.eq_of_val_eq len
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 s a.to_slice (by
      intro x y
      simp [core.cmp.impls.PartialEqU8.ne])
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.from s.val len) a ⦃ r => r ↔ s.val = a.val ⦄ := by
    simpa [core.slice.cmp.PartialEqSlice.eq, core.array.equality.PartialEqArray.eq,
      Array.length_to_slice, Array.length, Slice.eq_iff, Array.eq_iff, len] using hs
  unfold basalt.Slice.Insts.CoreCmpPartialEqArray.eq
  simp only [core.array.TryFromSharedArraySlice.try_from, slen, ↓reduceDIte, bind_ok]
  cases hr : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.from s.val len) a with
  | ret r =>
    rw [hr, WP.spec_ok] at he
    cases r <;> simp_all
  | vis e k => simp [hr] at he
  | div => simp [hr] at he

set_option backward.isDefEq.respectTransparency false in
/-- The close discriminator reads the first eight bytes exactly for wallet-sized data. -/
private theorem close_record_result (data : Slice U8) :
    (do
      let sized ← (match data.len.val with
        | 81 => .ok true
        | 121 => .ok true
        | _ => .ok false : Result Bool)
      if sized then
        let firstEight ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) data ⟨8#usize⟩
        basalt.Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 firstEight
          basalt_core.MAGIC
      else .ok false) =
      .ok (decide ((data.length = 81 ∨ data.length = 121) ∧
        data.val.take 8 = basalt_core.MAGIC.val)) := by
  have eight : (8#usize).val = 8 := rfl
  have firstEightResult (enough : (8#usize).val ≤ data.length) :
      (do
        let s ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) data ⟨8#usize⟩
        basalt.Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s
          basalt_core.MAGIC) =
        .ok (decide (data.val.take 8 = basalt_core.MAGIC.val)) := by
    obtain ⟨firstEight, indexed, bytes, len⟩ := Basalt.returns_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ⟨8#usize⟩ data enough)
    have firstEightValue : firstEight.val = data.val.take 8 := by
      simpa only [List.slice, List.drop_zero, eight, Nat.sub_zero] using bytes
    simp only [core.slice.index.Slice.index]
    rw [indexed, bind_tc_ok]
    rw [slice_array_eq_result 8#usize firstEight basalt_core.MAGIC len,
      firstEightValue]
  change (do
    let sized ← (match data.length with
      | 81 => .ok true | 121 => .ok true | _ => .ok false : Result Bool)
    if sized then _ else .ok false) = _
  split
  · rw [firstEightResult (by omega)]
    simp_all
  · rw [firstEightResult (by omega)]
    simp_all
  · simp_all

/-- The close handler agrees for arbitrary representable fields and distinct accounts. -/
theorem close_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (s : Slice U8) (distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.close (runtime w o slot v) l sponsor receipt s) =
      Except.map ReceiptChange.ledger (closeReceipt w l sponsor receipt s.val) := by
  unfold basalt.entry.close closeReceipt
  by_cases over : 32 < s.val.length
  · have hn : s.len > 32#usize := by simpa using over
    simp [hn, check, Nat.not_le.mpr over, receipt_outcome_ok, errorClass,
      Bind.bind, Except.bind, Except.map]
  · have bounded : s.val.length ≤ 32 := by omega
    have hn : ¬ s.len > 32#usize := by simpa using over
    simp only [hn, ↓reduceIte, check, dite_eq_left bounded, Bind.bind, Except.bind]
    rw [sponsored_result]
    cases hq : sponsoredReceipt w l sponsor receipt s.val with
    | error e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        receipt_outcome_ok, Except.map]
    | ok q =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      by_cases hw : sponsor.writable = true
      · simp +autoUnfold only [runtime, hw, ↓reduceIte, bind_ok]
        rw [← Aeneas.Std.bind_assoc]
        conv_lhs =>
          arg 2
          arg 1
          equals (ok (decide ((((l receipt.idx).data.length = 81 ∨
              (l receipt.idx).data.length = 121) ∧
              (l receipt.idx).data.val.take 8 = basalt_core.MAGIC.val)))) =>
            exact close_record_result (l receipt.idx).data
        by_cases wallet : ((l receipt.idx).data.length = 81 ∨
            (l receipt.idx).data.length = 121) ∧
            (l receipt.idx).data.val.take 8 = basalt_core.MAGIC.val
        · simp [wallet, receipt_outcome_ok, errorClass, Except.map]
        · rcases Basalt.refund_result (l sponsor.idx).lamports (l receipt.idx).lamports with
            ⟨credited, hr, _⟩ | ⟨hr, _⟩
          · simp [wallet, hr, Shell.decision_ok hr, ReceiptChange.ledger,
              Ne.symm distinct, receipt_outcome_ok, core.result.Result.map_err,
              Except.map, pure, Except.pure]
          · simp [wallet, hr, Shell.decision_error hr, refuse,
              receipt_outcome_ok, errorClass, core.result.Result.map_err,
              basalt.P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
              basalt.entry.refuse,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              Except.map]
      · simp [runtime, hw, check, receipt_outcome_ok, errorClass, Except.map]

/-- The advance handler agrees for arbitrary representable fields and distinct accounts. -/
theorem advance_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (s : Slice U8) (_distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.advance (runtime w o slot v) l sponsor receipt s) =
      Except.map ReceiptChange.ledger (advanceReceipt w l sponsor receipt s.val) := by
  unfold basalt.entry.advance
  by_cases hn : s.len < 16#usize
  · have hsmall : s.val.length < 16 := by simpa using hn
    have hf : chunk 16#usize s.val = .error .instruction := by
      unfold chunk fixed
      have ht : (s.val.take (16#usize).val).length ≠ (16#usize).val := by
        simp only [List.length_take]
        have h16 : (16#usize).val = 16 := by rfl
        rw [h16, Nat.min_eq_right (Nat.le_of_lt hsmall)]
        omega
      simp only [dite_eq_right ht, Bind.bind, Except.bind]
    unfold advanceReceipt
    rw [Shell.observe_error hf]
    simp [hn, Bind.bind, Except.bind, receipt_outcome_ok, errorClass, Except.map]
  · have enough : (16#usize).val ≤ s.length := by
      have hn' : ¬ s.val.length < (16#usize).val := by simpa using hn
      exact Nat.le_of_not_gt hn'
    obtain ⟨⟨seed, layers⟩, hsplit, hlen, _, hseed, hlayers⟩ :=
      Basalt.returns_of_spec (core.slice.Slice.split_at.spec s 16#usize enough)
    have hf : chunk 16#usize s.val =
        .ok (Array.from seed.val hlen, layers.val) := by
      unfold chunk fixed
      simp only [← hseed, ← hlayers, hlen, ↓reduceDIte, Bind.bind, Except.bind,
        pure, Except.pure]
    simp only [hn, ↓reduceIte]
    rw [hsplit]
    simp +autoUnfold only [bind_ok, array_result_of_length 16#usize seed hlen,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
    rw [sponsored_array_result]
    unfold advanceReceipt
    rw [Basalt.Shell.observe_of_ok hf]
    simp only [Bind.bind, Except.bind]
    cases hq : sponsoredReceipt w l sponsor receipt (Array.from seed.val hlen).val with
    | error e =>
      simp +autoUnfold [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        receipt_outcome_ok, Except.map]
    | ok q =>
      obtain ⟨step, hs⟩ : ∃ step, w.crypto.step (l receipt.idx).data layers.val = step :=
        ⟨_, rfl⟩
      cases step with
      | error e =>
        rw [Shell.observe_error hs]
        simp +autoUnfold [hs, runtime, writeResult, receipt_outcome_ok, Except.map,
          core.result.Result.Insts.CoreOpsTry.branch]
      | ok out =>
        rw [Basalt.Shell.observe_of_ok hs]
        simp +autoUnfold [hs, runtime, writeResult, receipt_outcome_ok, Except.map,
          ReceiptChange.ledger, core.result.Result.Insts.CoreOpsTry.branch,
          pure, Except.pure]

private theorem receipt_parse_short (fields : Bytes) (short : fields.length < 2977) :
    parseReceiptBegin fields = .error .instruction := by
  have h16 : (16#usize).val = 16 := by rfl
  have h32 : (32#usize).val = 32 := by rfl
  have h2928 : (2928#usize).val = 2928 := by rfl
  unfold parseReceiptBegin chunk fixed
  simp only [h16, h32, h2928, List.length_take]
  by_cases a : 16 ≤ fields.length
  · by_cases b : 32 ≤ (fields.drop 16).length
    · by_cases c : 2928 ≤ ((fields.drop 16).drop 32).length
      · have tail : fields.drop 2976 = [] := by
          apply List.drop_eq_nil_of_le
          omega
        simp only [List.drop_drop, List.length_drop] at b c
        simp [a, b, c, tail, Bind.bind, Except.bind, pure, Except.pure]
      · simp only [List.drop_drop, List.length_drop] at b c
        simp [a, b, c, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [List.length_drop] at b
      simp [a, b, Bind.bind, Except.bind, pure, Except.pure]
  · simp [a, Bind.bind, Except.bind]

private theorem receipt_begin_add_head :
    48#usize + basalt_slh.HEAD_LEN = ok 2976#usize := by
  have hs : 48#usize + basalt_slh.HEAD_LEN ⦃ r => r = 2976#usize ⦄ := by
    apply Aeneas.Std.WP.spec_mono (UScalar.add_spec (by
      simp only [basalt_slh.HEAD_LEN]
      scalar_tac))
    intro r hr
    apply UScalar.eq_of_val_eq
    simpa [basalt_slh.HEAD_LEN] using hr
  cases he : 48#usize + basalt_slh.HEAD_LEN <;> simp_all

private theorem receipt_begin_add_count : 2976#usize + 1#usize = ok 2977#usize := by
  have hs : 2976#usize + 1#usize ⦃ r => r = 2977#usize ⦄ := by
    apply Aeneas.Std.WP.spec_mono (UScalar.add_spec (by scalar_tac))
    intro r hr
    apply UScalar.eq_of_val_eq
    simpa using hr
  cases he : 2976#usize + 1#usize <;> simp_all

/-- The begin parser and extracted handler agree on every truncated fixed prefix. -/
theorem begin_short_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (s : Slice U8) (short : s.val.length < 2977) :
    outcome false (basalt.entry.begin (runtime w o slot v) l sponsor receipt s) =
      Except.map ReceiptChange.ledger (beginReceipt w l sponsor receipt s.val) := by
  have hp := receipt_parse_short s.val short
  simp [basalt.entry.begin, receipt_begin_add_head, receipt_begin_add_count,
    short, basalt.entry.begin.MALFORMED, receipt_outcome_ok, errorClass,
    beginReceipt, Shell.observe_error hp, Bind.bind, Except.bind, Except.map]

/-- The extracted begin handler refuses an empty fixed prefix. -/
theorem begin_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n) :
    outcome false (basalt.entry.begin (runtime w o slot v) l sponsor receipt
      emptyReceiptData) = .error .instruction := by
  rw [begin_short_result w o slot v l sponsor receipt emptyReceiptData (by decide)]
  simp [emptyReceiptData, beginReceipt_empty, Except.map]

/-- The extracted close handler refuses seeds longer than 32 bytes before reading accounts. -/
theorem close_overlength (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (s : Slice U8) (over : 32 < s.val.length)
    (distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.close (runtime w o slot v) l sponsor receipt s) =
      .error .instruction := by
  rw [close_result w o slot v l sponsor receipt s distinct]
  simp [closeReceipt_overlength s.val over, Except.map]

/-- The extracted advance handler refuses an empty seed before reading accounts. -/
theorem advance_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.advance (runtime w o slot v) l sponsor receipt
      emptyReceiptData) = .error .instruction := by
  rw [advance_result w o slot v l sponsor receipt emptyReceiptData distinct]
  simp [emptyReceiptData, advanceReceipt_empty, Except.map]

end Basalt.EntryLedger
