/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryReceipt

/-! # Receipt begin correspondence

The production `program/src/entry.rs::begin` at source 17235294f2dd agrees with
`Shell.beginReceipt` on all representable fields and runtime receipt results.
-/

open Aeneas Aeneas.Std Result Basalt.Shell

namespace Basalt.EntryLedger

set_option autoImplicit false in
private theorem begin_add_head : 48#usize + basalt_slh.HEAD_LEN = ok 2976#usize := by
  have hs : 48#usize + basalt_slh.HEAD_LEN ⦃ r => r = 2976#usize ⦄ := by
    apply Aeneas.Std.WP.spec_mono (UScalar.add_spec (by
      simp only [basalt_slh.HEAD_LEN]
      scalar_tac))
    intro r hr
    apply UScalar.eq_of_val_eq
    simpa [basalt_slh.HEAD_LEN] using hr
  cases he : 48#usize + basalt_slh.HEAD_LEN <;> simp_all

set_option autoImplicit false in
private theorem begin_add_count : 2976#usize + 1#usize = ok 2977#usize := by
  have hs : 2976#usize + 1#usize ⦃ r => r = 2977#usize ⦄ := by
    apply Aeneas.Std.WP.spec_mono (UScalar.add_spec (by scalar_tac))
    intro r hr
    apply UScalar.eq_of_val_eq
    simpa using hr
  cases he : 2976#usize + 1#usize <;> simp_all

set_option autoImplicit false in
private theorem begin_observe_error {α : Type} {m : Res α} {e : Err}
    (h : m = .error e) : observe m = .error e := by cases h; rfl

set_option autoImplicit false in
private theorem begin_chunk (s first rest : Slice U8) (width : Usize)
    (hlen : first.val.length = width.val)
    (hf : first.val = s.val.take width.val) (hr : rest.val = s.val.drop width.val) :
    chunk width s.val = .ok (Array.from first.val hlen, rest.val) := by
  unfold chunk fixed
  simp only [← hf, ← hr, hlen, ↓reduceDIte, Bind.bind, Except.bind,
    pure, Except.pure]

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Begin agrees for every field layout, sponsorship refusal and delegated start result. -/
theorem begin_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Slice U8) (_distinct : sponsor.idx ≠ receipt.idx) :
    outcome false (basalt.entry.begin (runtime w o slot v) l sponsor receipt fields) =
      Except.map ReceiptChange.ledger (beginReceipt w l sponsor receipt fields.val) := by
  by_cases short : fields.val.length < 2977
  · exact begin_short_result w o slot v l sponsor receipt fields short
  · have enough : (16#usize).val ≤ fields.length := by change 16 ≤ fields.val.length; omega
    obtain ⟨⟨seed, rest⟩, hseed, seedlen, _, seedval, restval⟩ :=
      Basalt.returns_of_spec (core.slice.Slice.split_at.spec fields 16#usize enough)
    have enough_key : (32#usize).val ≤ rest.length := by
      simp only [Slice.length, restval, List.length_drop]
      change 32 ≤ fields.val.length - 16
      omega
    obtain ⟨⟨key, rest1⟩, hkey, keylen, _, keyval, rest1val⟩ :=
      Basalt.returns_of_spec (core.slice.Slice.split_at.spec rest 32#usize enough_key)
    have enough_head : basalt_slh.HEAD_LEN.val ≤ rest1.length := by
      simp only [Slice.length, rest1val, restval, List.length_drop, basalt_slh.HEAD_LEN]
      change 2928 ≤ fields.val.length - 16 - 32
      omega
    obtain ⟨⟨head, rest2⟩, hhead, headlen, _, headval, rest2val⟩ :=
      Basalt.returns_of_spec
        (core.slice.Slice.split_at.spec rest1 basalt_slh.HEAD_LEN enough_head)
    simp only [basalt_slh.HEAD_LEN] at hhead headlen headval rest2val
    have count_exists : 0 < rest2.val.length := by
      simp only [rest2val, rest1val, restval, List.length_drop, basalt_slh.HEAD_LEN]
      change 0 < fields.val.length - 16 - 32 - 2928
      omega
    let count := rest2.val[0]
    let tail := rest2.drop 1#usize
    have cons : rest2.val = count :: tail.val := by
      simpa [count, tail] using
        (List.drop_eq_getElem_cons (l := rest2.val) (i := 0) count_exists)
    have index_count : Slice.index_usize rest2 0#usize = .ok count := by
      simp [Slice.index_usize, count_exists, count]
    have index_tail : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rest2 ⟨1#usize⟩ =
          .ok tail := by
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, tail, Slice.length,
        show 1 ≤ rest2.val.length by omega]
    have cast_count : (core.convert.num.FromUsizeU8.from count).val = count.val :=
      core.convert.num.FromUsizeU8.from_val_eq _
    have parse_seed := begin_chunk fields seed rest 16#usize seedlen seedval restval
    have parse_key := begin_chunk rest key rest1 32#usize keylen keyval rest1val
    have parse_head := begin_chunk rest1 head rest2 2928#usize
      headlen headval rest2val
    have long : ¬ fields.len < 2977#usize := by simpa using short
    unfold basalt.entry.begin
    simp +autoUnfold only [begin_add_head, begin_add_count, bind_ok, long, ↓reduceIte]
    simp only [basalt_slh.HEAD_LEN]
    rw [hseed]
    simp +autoUnfold only [bind_ok, array_result_of_length 16#usize seed seedlen,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [hkey]
    simp +autoUnfold only [bind_ok, array_result_of_length 32#usize key keylen,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [hhead]
    simp +autoUnfold only [bind_ok, index_count, lift, index_tail]
    by_cases fits : count.val ≤ tail.val.length
    · have bounded : (core.convert.num.FromUsizeU8.from count).val ≤ tail.length := by
        simpa [cast_count] using fits
      obtain ⟨⟨context, message⟩, hsplit, _, _, contextval, messageval⟩ :=
        Basalt.returns_of_spec (core.slice.Slice.split_at.spec tail
          (core.convert.num.FromUsizeU8.from count) bounded)
      have parsed : parseReceiptBegin fields.val = .ok
          ⟨Array.from seed.val seedlen, Array.from key.val keylen,
            Array.from head.val headlen, context.val, message.val⟩ := by
        unfold parseReceiptBegin
        rw [parse_seed]
        simp only [Bind.bind, Except.bind]
        rw [parse_key]
        simp only [Bind.bind, Except.bind]
        rw [parse_head]
        simp only [Bind.bind, Except.bind]
        rw [cons]
        simp [check, fits, contextval, messageval, cast_count,
          Bind.bind, Except.bind, pure, Except.pure]
      have notlong : ¬ core.convert.num.FromUsizeU8.from count > tail.len := by
        change ¬ tail.val.length < (core.convert.num.FromUsizeU8.from count).val
        rw [cast_count]
        omega
      simp +autoUnfold only [notlong, ↓reduceIte, hsplit, bind_ok]
      rw [sponsored_result]
      unfold beginReceipt
      rw [Fixture.observe_of_ok parsed]
      simp only [Bind.bind, Except.bind]
      cases hq : sponsoredReceipt w l sponsor receipt (Array.from seed.val seedlen) with
      | error e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Except.map]
      | ok q =>
        simp +autoUnfold only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨started, hs⟩ : ∃ started,
            w.crypto.start (l receipt.idx).data (Array.from key.val keylen)
              context.val message.val head.val = started := ⟨_, rfl⟩
        cases started with
        | error e =>
          have hm : w.crypto.start (l receipt.idx).data (Array.from key.val keylen)
              context.val message.val (Array.from head.val headlen).val = .error e := by
            simpa only [Array.from_val] using hs
          rw [begin_observe_error hm]
          simp +autoUnfold [hs, runtime, writeResult, Except.map,
            core.result.Result.Insts.CoreOpsTry.branch]
        | ok out =>
          have hm : w.crypto.start (l receipt.idx).data (Array.from key.val keylen)
              context.val message.val (Array.from head.val headlen).val = .ok out := by
            simpa only [Array.from_val] using hs
          rw [Fixture.observe_of_ok hm]
          simp +autoUnfold [hs, runtime, writeResult, Except.map, ReceiptChange.ledger,
            core.result.Result.Insts.CoreOpsTry.branch, pure, Except.pure]
    · have over : core.convert.num.FromUsizeU8.from count > tail.len := by
        change tail.val.length < (core.convert.num.FromUsizeU8.from count).val
        rw [cast_count]
        omega
      have refused : parseReceiptBegin fields.val = .error .instruction := by
        unfold parseReceiptBegin
        rw [parse_seed]
        simp only [Bind.bind, Except.bind]
        rw [parse_key]
        simp only [Bind.bind, Except.bind]
        rw [parse_head]
        simp only [Bind.bind, Except.bind]
        rw [cons]
        simp [check, fits, Bind.bind, Except.bind]
      simp [over, beginReceipt, begin_observe_error refused,
        basalt.entry.begin.MALFORMED, errorClass, Bind.bind, Except.bind, Except.map]

end Basalt.EntryLedger
