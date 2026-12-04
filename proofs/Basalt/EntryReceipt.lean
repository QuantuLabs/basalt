/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger
import Basalt.EntryBytes
import Basalt.ShellWitness

/-! # Extracted receipt handlers on the account ledger

Correspondence for `program/src/entry.rs` at source digest 17235294f2dd: sponsorship and
receipt close and advance, and begin on truncated fixed prefixes. Runtime account access
follows `EntryLedger.runtime`; receipt operations use the world's cryptographic functions.
-/
open Aeneas Aeneas.Std Result Basalt.Shell

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat}

/-- Sponsored checks agree, including every refusal, without account mutation. -/
theorem sponsored_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : ReceiptSeed) :
    basalt.entry.sponsored (runtime w o slot v) l sponsor receipt seed =
      .ok (match sponsoredReceipt w l sponsor receipt seed with
        | .ok _ => (.Ok (), l)
        | .error e => (.Err (code e), l)) := by
  unfold basalt.entry.sponsored sponsoredReceipt
  simp only [runtime, bind_ok, lift, array_ne_result]
  by_cases hs : sponsor.signer = true <;> by_cases hw : receipt.writable = true <;>
    by_cases ho : (l receipt.idx).owner = w.program <;>
    by_cases hl : (l receipt.idx).data.length = 93 <;>
    by_cases he : (l receipt.idx).executable = false <;>
    by_cases hd : w.addr receipt.idx =
      w.crypto.sha256 ((w.addr sponsor.idx).val ++ (seed.val ++ w.program.val)) <;>
    simp [hs, hw, ho, hl, he, hd, check, code, Bind.bind, Except.bind,
      pure, Except.pure, basalt_slh.receipt.RECEIPT_LEN, Slice.len,
      Array.to_slice, List.flatMap_cons, List.flatMap_nil,
      List.append_assoc]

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

private theorem receipt_observe_error {α : Type} {m : Res α} {e : Err}
    (h : m = .error e) : observe m = .error e := by cases h; rfl

private theorem receipt_decision_ok {a : U64}
    {m : Result (core.result.Result U64 basalt_core.Refusal)} (h : m = .ok (.Ok a)) :
    decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem receipt_decision_error
    {m : Result (core.result.Result U64 basalt_core.Refusal)}
    (h : m = .ok (.Err .Overflow)) : decision m = .error .overflow := by
  cases h
  rfl

/-- The close handler agrees for arbitrary representable fields and distinct accounts. -/
theorem close_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (s : Slice U8) (distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.close (runtime w o slot v) l sponsor receipt s) =
      Except.map ReceiptChange.ledger (closeReceipt w l sponsor receipt s.val) := by
  unfold basalt.entry.close
  rw [array_result]
  by_cases hn : s.val.length = (16#usize).val
  · have hf : fixed 16#usize s.val = .ok (Array.from s.val hn) := by
      exact dite_eq_left hn
    simp only [dite_eq_left hn, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [sponsored_result]
    unfold closeReceipt
    rw [Fixture.observe_of_ok hf]
    simp only [Bind.bind, Except.bind]
    cases hq : sponsoredReceipt w l sponsor receipt (Array.from s.val hn) with
    | error e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        receipt_outcome_ok, Except.map]
    | ok q =>
      simp only [bind_ok]
      by_cases hw : sponsor.writable = true
      · rcases Basalt.refund_result (l sponsor.idx).lamports (l receipt.idx).lamports with
          ⟨credited, hr, _⟩ | ⟨hr, _⟩
        · simp [runtime, hw, check, hr, receipt_decision_ok hr, ReceiptChange.ledger,
            Ne.symm distinct, receipt_outcome_ok, core.result.Result.map_err,
            Except.map, pure, Except.pure]
        · simp [runtime, hw, check, hr, receipt_decision_error hr, receipt_outcome_ok,
            errorClass, core.result.Result.map_err,
            basalt.P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
            basalt.entry.refuse,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            Except.map]
      · simp [runtime, hw, check, receipt_outcome_ok, errorClass, Except.map]
  · have hf : fixed 16#usize s.val = .error .instruction := dite_eq_right hn
    unfold closeReceipt
    rw [receipt_observe_error hf]
    have hn' : s.val.length ≠ 16 := by simpa using hn
    simp [hn', Bind.bind, Except.bind,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      receipt_outcome_ok, errorClass, Except.map]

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
    rw [receipt_observe_error hf]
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
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [sponsored_result]
    unfold advanceReceipt
    rw [Fixture.observe_of_ok hf]
    simp only [Bind.bind, Except.bind]
    cases hq : sponsoredReceipt w l sponsor receipt (Array.from seed.val hlen) with
    | error e =>
      simp +autoUnfold [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        receipt_outcome_ok, Except.map]
    | ok q =>
      obtain ⟨step, hs⟩ : ∃ step, w.crypto.step (l receipt.idx).data layers.val = step :=
        ⟨_, rfl⟩
      cases step with
      | error e =>
        rw [receipt_observe_error hs]
        simp +autoUnfold [hs, runtime, writeResult, receipt_outcome_ok, Except.map,
          core.result.Result.Insts.CoreOpsTry.branch]
      | ok out =>
        rw [Fixture.observe_of_ok hs]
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
    beginReceipt, receipt_observe_error hp, Bind.bind, Except.bind, Except.map]

/-- Empty receipt fields satisfy the truncated-prefix hypothesis. -/
theorem begin_short_witness : emptyReceiptData.val.length < 2977 := by
  decide

/-- The extracted begin handler refuses an empty fixed prefix. -/
theorem begin_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n) :
    outcome false (basalt.entry.begin (runtime w o slot v) l sponsor receipt
      emptyReceiptData) = .error .instruction := by
  rw [begin_short_result w o slot v l sponsor receipt emptyReceiptData begin_short_witness]
  simp [emptyReceiptData, beginReceipt_empty, Except.map]

/-- The receipt fixture supplies distinct handler positions. -/
theorem receipt_distinct_witness : Fixture.sponsorRef.idx ≠ Fixture.receiptRef.idx := by
  decide

/-- The extracted close handler refuses an empty seed before reading accounts. -/
theorem close_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.close (runtime w o slot v) l sponsor receipt
      emptyReceiptData) = .error .instruction := by
  rw [close_result w o slot v l sponsor receipt emptyReceiptData distinct]
  simp [emptyReceiptData, closeReceipt_empty, Except.map]

/-- The extracted advance handler refuses an empty seed before reading accounts. -/
theorem advance_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.advance (runtime w o slot v) l sponsor receipt
      emptyReceiptData) = .error .instruction := by
  rw [advance_result w o slot v l sponsor receipt emptyReceiptData distinct]
  simp [emptyReceiptData, advanceReceipt_empty, Except.map]

end Basalt.EntryLedger
