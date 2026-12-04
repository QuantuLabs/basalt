/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryMetas
import Basalt.EntryAccess

/-! # Complete signed metadata buffer correspondence

The translated `program/src/entry.rs` at source digest 0752b2c23156 constructs the exact
header, resolved metadata suffix, and data consumed by the existing receipt check.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat}

/-- Borrowed addresses alternate with the first metadata pass's one-byte flags. -/
def signedMetaParts (w : World n) {accounts : List (Ref n)} {count : Usize} {bs : Bytes}
    (flags : FlagReads count bs) (rs : MetaReads accounts count bs) : List (Slice U8) :=
  match flags, rs with
  | .nil, .nil => []
  | .cons f fs, .cons r rest =>
    (w.addr r.outer.idx).to_slice :: Slice.from [f.flag] (by scalar_tac) ::
      signedMetaParts w fs rest

/-- The two borrowed slices per metadata byte fit the fixed hash buffer. -/
theorem signed_meta_parts_length (w : World n) {accounts : List (Ref n)} {count : Usize}
    {bs : Bytes} (flags : FlagReads count bs) (rs : MetaReads accounts count bs) :
    (signedMetaParts w flags rs).length = 2 * bs.length := by
  induction rs with
  | nil => cases flags; rfl
  | cons r rs ih =>
    cases flags with
    | cons f fs =>
      simp only [signedMetaParts, List.length_cons, ih]
      omega

/-- Flattening the borrowed metadata slices gives exactly the shell suffix. -/
theorem signed_meta_parts_flatten (w : World n) {accounts : List (Ref n)} {count : Usize}
    {bs : Bytes} (flags : FlagReads count bs) (rs : MetaReads accounts count bs) :
    (signedMetaParts w flags rs).flatMap Slice.val = executeSuffix w flags rs := by
  induction rs with
  | nil => cases flags; rfl
  | cons r rs ih =>
    cases flags with
    | cons f fs => simp [signedMetaParts, executeSuffix, ih, List.append_assoc]

/-- Every next pair retains its actual parsed index, selected account, and flags byte. -/
theorem signed_meta_parts_step (w : World n) {accounts : List (Ref n)} {count : Usize}
    {bs : Bytes} (flags : FlagReads count bs) (rs : MetaReads accounts count bs)
    (i : Nat) (hi : i < bs.length) :
    ∃ (m : basalt_core.Meta) (a : Ref n) (f : U8),
      basalt_core.meta bs[i] count = .ok (.Ok m) ∧
      accounts[m.index.val]? = some a ∧
      (flagReadsBytes flags)[i]? = some f ∧
      (signedMetaParts w flags rs).take (2 * (i + 1)) =
        (signedMetaParts w flags rs).take (2 * i) ++
          [(w.addr a.idx).to_slice, Slice.from [f] (by scalar_tac)] := by
  induction rs generalizing i with
  | nil => simp at hi
  | @cons b bs r rs ih =>
    cases flags with
    | cons f fs =>
      cases i with
      | zero => exact ⟨r.value, r.outer, f.flag, r.parsed, r.selected, rfl, rfl⟩
      | succ i =>
        obtain ⟨m, a, flag, hm, ha, hf, hp⟩ := ih fs i (by simpa using hi)
        refine ⟨m, a, flag, hm, ha, hf, ?_⟩
        simpa [signedMetaParts, Nat.mul_add, List.take_succ_cons] using
          congrArg (fun xs => (w.addr r.outer.idx).to_slice ::
            Slice.from [f.flag] (by scalar_tac) :: xs) hp

private theorem take_set_succ {α : Type} (xs : List α) (i : Nat) (a : α)
    (hi : i < xs.length) :
    (xs.set i a).take (i + 1) = xs.take i ++ [a] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi),
    List.take_set_of_le (by omega), List.getElem_set_self]

/-- The actual 124-slot buffer has exactly the header and verified interleaved prefix. -/
theorem fill_parts_loop_resolved (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (l : Ledger n) (accounts : Slice (Ref n))
    (metas : Slice U8) (flags : Array U8 61#usize)
    (parts : Array (Slice U8) 124#usize) (header : Slice U8)
    (hbound : metas.length ≤ 61)
    (fs : FlagReads accounts.len metas.val) (rs : MetaReads accounts.val accounts.len metas.val)
    (hflags : ∀ k, k < metas.length → flags.val[k]? = (flagReadsBytes fs)[k]?)
    (hheader : parts.val.take 1 = [header]) :
    entry.fill_parts (runtime w o slot vault)
      ArraySharedPSliceU8124.Insts.BasaltEntryHashParts l parts accounts flags metas
      ⦃ r => ∃ used, r.1 = .Ok used ∧ used.val = 1 + 2 * metas.length ∧
        r.2.val.take used.val = header :: signedMetaParts w fs rs ⦄ := by
  unfold entry.fill_parts entry.fill_parts_loop
  apply loop.spec_decr_nat (fun x => metas.length - x.2.1.val)
    (fun x => x.2.1.val ≤ metas.length ∧ x.2.2.val = 1 + 2 * x.2.1.val ∧
      x.1.val.take x.2.2.val = header :: (signedMetaParts w fs rs).take (2 * x.2.1.val))
  · intro ⟨current, i, used⟩ inv
    dsimp only at inv ⊢
    by_cases hi : i.val < metas.length
    · obtain ⟨m, a, f, hm, ha, hf, hp⟩ := signed_meta_parts_step w fs rs i.val hi
      have hcap : i.val < 61 := by omega
      have hused : used.val + 1 < 124 := by omega
      apply spec_mono (fill_parts_body_resolved w o slot vault l accounts metas flags
        current i used hi hcap hused m a hm ha)
      intro r hr
      obtain ⟨j, u1, u2, flagPart, rfl, hj, hu1, hu2, hpart⟩ := hr
      dsimp only
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      have hflag : flags.val[i.val]'(by simpa using hcap) = f := by
        have he := (hflags i.val hi).trans hf
        have hidx : i.val < flags.val.length := by simpa using hcap
        rw [List.getElem?_eq_getElem hidx] at he
        exact Option.some.inj he
      have hslice : flagPart = Slice.from [f] (by scalar_tac) := by
        rw [Slice.eq_iff]
        simpa [hflag] using hpart
      rw [hslice, Array.set_val_eq, Array.set_val_eq]
      have hlen : current.val.length = 124 := current.property
      rw [show u2.val = u1.val + 1 by omega,
        take_set_succ _ _ _ (by simpa using (by omega : u1.val < current.val.length))]
      rw [hu1, take_set_succ _ _ _ (by omega)]
      rw [inv.2.2, hj, hp]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
    · have hlt : ¬ i < metas.len := by simpa using hi
      have heq : i.val = metas.length := by omega
      simp only [entry.fill_parts_loop.body, hlt, ↓reduceIte, spec_ok]
      refine ⟨used, rfl, by omega, ?_⟩
      have htake : (signedMetaParts w fs rs).take (2 * metas.length) =
          signedMetaParts w fs rs := by
        rw [← signed_meta_parts_length w fs rs]
        exact List.take_length
      simpa only [heq, htake] using inv.2.2
  · simpa using And.intro (by omega : (0 : Nat) ≤ metas.length)
      (And.intro (by simp : (1#usize).val = 1 + 2 * (0#usize).val) hheader)

/-- The production signed-message construction uses every resolved address and actual flags byte. -/
theorem execute_signed_resolved (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (receipt : Ref n)
    (key : Addr) (header : Slice U8) (accounts : Slice (Ref n)) (metas data : Slice U8)
    (hbound : metas.length ≤ 61)
    (fs : FlagReads accounts.len metas.val) (rs : MetaReads accounts.val accounts.len metas.val)
    (_hfs : readFlags accounts.len metas.val = .ok fs)
    (_hrs : resolveMetas accounts.val accounts.len metas.val = .ok rs) :
    entry.execute_signed (runtime w o slot first) l receipt key header accounts metas data =
      .ok ((match Shell.signed w (l receipt.idx) key
        (header.val ++ executeSuffix w fs rs ++ data.val) with
        | .ok valid => .Ok valid
        | .error e => .Err (code e)), l) := by
  obtain ⟨⟨fr, flags⟩, hread, hrok, hflags, _⟩ := Basalt.returns_of_spec
    (read_flags_loop_resolved metas accounts.len (Array.repeat 61#usize 0#u8) hbound fs)
  change fr = .Ok () at hrok
  subst fr
  change entry.read_flags (Array.repeat 61#usize 0#u8) metas accounts.len =
    .ok (.Ok (), flags) at hread
  let base := Array.repeat 124#usize (Std.Array.empty U8).to_slice
  obtain ⟨p1, hp1, he1⟩ := Basalt.returns_of_spec
    (Array.update_spec base 0#usize header (by simp))
  subst p1
  have hheader : (base.set 0#usize header).val.take 1 = [header] := by
    simp [base, Array.set_val_eq, Array.repeat_val]
  obtain ⟨⟨pr, parts⟩, hfill, used, hpr, hu, hprefix⟩ := Basalt.returns_of_spec
    (fill_parts_loop_resolved w o slot first l accounts metas flags
      (base.set 0#usize header) header hbound fs rs hflags hheader)
  change pr = .Ok used at hpr
  subst pr
  obtain ⟨p2, hp2, he2⟩ := Basalt.returns_of_spec
    (Array.update_spec parts used data (by scalar_tac))
  subst p2
  obtain ⟨last, hadd, hlast⟩ := Basalt.returns_of_spec
    (UScalar.add_spec (x := used) (y := 1#usize) (by scalar_tac))
  have hlast' : last.val = used.val + 1 := by simpa using hlast
  have hfinal : (parts.set used data).val.take last.val =
      header :: (signedMetaParts w fs rs ++ [data]) := by
    rw [Array.set_val_eq, hlast', take_set_succ _ _ _ (by scalar_tac), hprefix]
    rfl
  let output := Slice.from (header :: (signedMetaParts w fs rs ++ [data]))
    (by rw [List.length_cons, List.length_append, signed_meta_parts_length]; scalar_tac)
  have hlastbound : last.val ≤ 124 := by omega
  have hget : core.slice.Slice.get
      (core.slice.index.SliceIndexRangeToUsizeSlice (Slice U8))
      (parts.set used data).to_slice { «end» := last } = .ok (some output) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      Slice.eq_iff, List.slice, output, hlastbound]
    simpa only [Array.set_val_eq] using hfinal
  unfold entry.execute_signed
  simp only [lift, bind_ok]
  rw [hread]
  simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [hp1]
  simp only [bind_ok]
  rw [hfill]
  simp only [bind_ok, uncurry]
  rw [hp2]
  simp only [bind_ok]
  rw [hadd]
  simp only [bind_ok]
  rw [hget]
  simp only [bind_ok, core.option.Option.ok_or]
  rw [signed_result]
  simp only [output, Slice.from_val, List.flatMap_cons, List.flatMap_append,
    List.flatMap_nil, List.append_nil, signed_meta_parts_flatten, List.append_assoc]
  rfl

private theorem hash_decision_ok {α : Type}
    {m : Result (core.result.Result α basalt_core.Refusal)} {a : α}
    (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem hash_decision_error {α : Type}
    {m : Result (core.result.Result α basalt_core.Refusal)} {e : basalt_core.Refusal}
    (h : m = .ok (.Err e)) : decision m = .error (Shell.refuse e) := by cases h; rfl

private theorem hash_extracted_ok {α : Type} {m : Result α} {a : α}
    (h : m = .ok a) : extracted m = .ok ⟨a, h⟩ := by cases h; rfl

/-- The shell flags pass retains actual core results or refuses an invalid account index. -/
theorem signed_flags_classification (count : Usize) (bs : Bytes) :
    (∃ fs, readFlags count bs = .ok fs ∧ ∀ b ∈ bs, b.val % 64 < count.val) ∨
    (readFlags count bs = .error .argument ∧ ¬ ∀ b ∈ bs, b.val % 64 < count.val) := by
  induction bs with
  | nil => exact Or.inl ⟨.nil, rfl, by simp⟩
  | cons b bs ih =>
    by_cases hv : b.val % 64 < count.val
    · have hmex : ∃ m, basalt_core.meta b count = .ok (.Ok m) := by
        rw [Basalt.meta_result]
        simp only [ite_eq_left hv]
        exact ⟨_, rfl⟩
      obtain ⟨m, hm⟩ := hmex
      let f : MetaFlag count b := ⟨m, hm, _, Basalt.meta_flags_result m⟩
      rcases ih with ⟨fs, hfs, hvalid⟩ | ⟨hfs, hbad⟩
      · refine Or.inl ⟨.cons f fs, ?_, ?_⟩
        · simp only [readFlags, hash_decision_ok hm, Bind.bind, Except.bind,
            hash_extracted_ok (Basalt.meta_flags_result m), hfs, pure, Except.pure]
          rfl
        · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hv hvalid
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [readFlags, hash_decision_ok hm, Bind.bind, Except.bind,
            hash_extracted_ok (Basalt.meta_flags_result m), hfs]
        · intro hall
          exact hbad (fun x hx => hall x (List.mem_cons_of_mem b hx))
    · have hm : basalt_core.meta b count = .ok (.Err .Meta) := by
        rw [Basalt.meta_result]
        simp only [ite_eq_right hv]
      refine Or.inr ⟨?_, ?_⟩
      · simp only [readFlags, hash_decision_error hm, Shell.refuse, Bind.bind, Except.bind]
      · intro hall
        exact hv (hall b (by simp))

/-- Every bounded metadata input reaches the same receipt result and unchanged ledger. -/
theorem execute_signed_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (receipt : Ref n)
    (key : Addr) (header : Slice U8) (accounts : Slice (Ref n)) (metas data : Slice U8)
    (hbound : metas.length ≤ 61) :
    entry.execute_signed (runtime w o slot first) l receipt key header accounts metas data =
      .ok ((match (do
        let fs ← readFlags accounts.len metas.val
        let rs ← resolveMetas accounts.val accounts.len metas.val
        Shell.signed w (l receipt.idx) key
          (header.val ++ executeSuffix w fs rs ++ data.val) : Res Bool) with
        | .ok valid => .Ok valid
        | .error e => .Err (code e)), l) := by
  rcases signed_flags_classification accounts.len metas.val with
    ⟨fs, hfs, hvalid⟩ | ⟨hfs, hbad⟩
  · rcases resolve_metas_classification accounts metas.val with
      ⟨rs, hrs, _⟩ | ⟨_, hbad⟩
    · rw [execute_signed_resolved w o slot first l receipt key header accounts metas data
        hbound fs rs hfs hrs]
      simp only [hfs, hrs, Bind.bind, Except.bind]
    · exact False.elim (hbad hvalid)
  · have hbad' : ¬ ∀ k (hk : k < metas.length),
        metas.val[k].val % 64 < accounts.len.val := by
      intro hall
      apply hbad
      intro b hb
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hb
      simpa only [he] using hall i hi
    rw [execute_signed_invalid_meta w o slot first l receipt key header accounts metas data
      hbound hbad']
    simp only [hfs, Bind.bind, Except.bind, code]


end Basalt.EntryLedger
