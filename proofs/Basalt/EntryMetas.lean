/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger
import Basalt.Uniform

/-! # Ordered invocation accounts

The bounded loops in `program/src/entry.rs` (source 17235294f2dd) resolve each instruction
index, preserve order and pass the requested signer and writable flags to the invocation.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat}

/-- The account resolver retains one ordered call entry per input byte. -/
theorem meta_reads_entries_length {accounts : List (Ref n)} {count : Usize}
    {bs : Bytes} (rs : MetaReads accounts count bs) : rs.entries.length = bs.length := by
  induction rs with
  | nil => rfl
  | cons h t ih => simpa [MetaReads.entries] using congrArg Nat.succ ih

/-- Each resolved position retains the actual parser result and selected outer account. -/
theorem meta_reads_entry_at {accounts : List (Ref n)} {count : Usize}
    {bs : Bytes} (rs : MetaReads accounts count bs) (i : Nat) (hi : i < bs.length) :
    ∃ (m : basalt_core.Meta) (a : Ref n),
      basalt_core.meta bs[i] count = .ok (.Ok m) ∧
      accounts[m.index.val]? = some a ∧
      rs.entries[i]? = some ⟨a, m.writable, m.signer⟩ := by
  induction rs generalizing i with
  | nil => simp at hi
  | @cons b bs h t ih =>
    cases i with
    | zero => exact ⟨h.value, h.outer, h.parsed, h.selected, rfl⟩
    | succ i => simpa [MetaReads.entries] using ih i (by simpa using hi)

/-- One production CPI loop step writes the resolved outer account and requested flags. -/
theorem fill_call_body_resolved (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (accounts : Slice (Ref n))
    (metas : Slice U8) (call : List (CallEntry n)) (i : Usize)
    (hi : i.val < metas.length) (hcap : i.val < 61)
    (m : basalt_core.Meta) (a : Ref n)
    (hm : basalt_core.meta metas.val[i.val] accounts.len = .ok (.Ok m))
    (ha : accounts.val[m.index.val]? = some a) :
    entry.fill_call_loop.body (runtime w o slot vault) accounts metas call i
      ⦃ r => ∃ j, r = .cont (call.set i.val ⟨a, m.writable, m.signer⟩, j) ∧
        j.val = i.val + 1 ⦄ := by
  have hlt : i < metas.len := by simpa using hi
  have hmax : i < basalt_core.MAX_CPI_ACCOUNTS := by simpa [basalt_core.MAX_CPI_ACCOUNTS] using hcap
  unfold entry.fill_call_loop.body
  simp only [hlt, hmax, ↓reduceIte]
  apply spec_bind (Slice.index_usize_spec metas i hi)
  intro byte hb
  subst byte
  simp [hm, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.get,
    core.slice.index.Usize.get, ha, core.option.Option.ok_or, runtime]
  apply spec_bind (UScalar.add_spec (by scalar_tac))
  intro j hj
  simp only [spec_ok]
  exact ⟨j, rfl, by simpa using hj⟩

/-- The bounded production CPI loop preserves ordered resolved entries and its unused tail. -/
theorem fill_call_loop_resolved (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (accounts : Slice (Ref n))
    (metas : Slice U8) (call : List (CallEntry n))
    (hbound : metas.length ≤ 61) (hlen : call.length = 61)
    (rs : MetaReads accounts.val accounts.len metas.val) :
    entry.fill_call_loop (runtime w o slot vault) call accounts metas 0#usize
      ⦃ r => r.1 = .Ok () ∧ r.2.length = 61 ∧
        (∀ k, k < metas.length → r.2[k]? = rs.entries[k]?) ∧
        (∀ k, metas.length ≤ k → r.2[k]? = call[k]?) ⦄ := by
  unfold entry.fill_call_loop
  apply loop.spec_decr_nat (fun x => metas.length - x.2.val)
    (fun x => x.2.val ≤ metas.length ∧ x.1.length = 61 ∧
      (∀ k, k < x.2.val → x.1[k]? = rs.entries[k]?) ∧
      (∀ k, x.2.val ≤ k → x.1[k]? = call[k]?))
  · intro ⟨current, i⟩ inv
    dsimp only at inv ⊢
    by_cases hi : i.val < metas.length
    · obtain ⟨m, a, hm, ha, he⟩ := meta_reads_entry_at rs i.val hi
      apply spec_mono (fill_call_body_resolved w o slot vault accounts metas current i
        hi (by omega) m a hm ha)
      intro r hr
      obtain ⟨j, rfl, hj⟩ := hr
      dsimp only
      refine ⟨⟨by omega, by simpa using inv.2.1, ?_, ?_⟩, by omega⟩
      · intro k hk
        by_cases heq : i.val = k
        · subst k
          simpa [List.getElem?_set_self (by omega : i.val < current.length)] using he.symm
        · rw [List.getElem?_set_ne heq]
          exact inv.2.2.1 k (by omega)
      · intro k hk
        rw [List.getElem?_set_ne (by omega)]
        exact inv.2.2.2 k (by omega)
    · have hlt : ¬ i < metas.len := by simpa using hi
      have heq : i.val = metas.length := by omega
      simp only [entry.fill_call_loop.body, hlt, ↓reduceIte, spec_ok]
      exact ⟨True.intro, inv.2.1, by simpa [heq] using inv.2.2.1,
        by simpa [heq] using inv.2.2.2⟩
  · exact ⟨by simp, hlen, by simp, by simp⟩

/-- A successful resolver is the exact used prefix of the production CPI metadata array. -/
theorem fill_call_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (accounts : Slice (Ref n))
    (metas : Slice U8) (target : Ref n) (hbound : metas.length ≤ 61)
    (rs : MetaReads accounts.val accounts.len metas.val) :
    entry.fill_call (runtime w o slot vault)
      (List.replicate maxCpiAccounts ⟨target, false, false⟩) accounts metas =
      .ok (.Ok (), rs.entries ++
        (List.replicate maxCpiAccounts ⟨target, false, false⟩).drop metas.length) := by
  obtain ⟨⟨r, out⟩, hout, hr, hlen, hp, ht⟩ := Basalt.returns_of_spec
    (fill_call_loop_resolved w o slot vault accounts metas
      (List.replicate maxCpiAccounts ⟨target, false, false⟩) hbound (by simp) rs)
  have he : out = rs.entries ++
      (List.replicate maxCpiAccounts ⟨target, false, false⟩).drop metas.length := by
    apply List.ext_getElem?
    intro k
    have hl : rs.entries.length = metas.length := meta_reads_entries_length rs
    by_cases hk : k < metas.length
    · rw [List.getElem?_append_left (by omega)]
      exact hp k hk
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      simpa [hl, Nat.add_sub_of_le (by omega : metas.length ≤ k)] using ht k (by omega)
  change r = .Ok () at hr
  subst r
  simpa only [entry.fill_call, he] using hout

/-- An invalid metadata index is refused before any write to the current call array. -/
theorem fill_call_body_refused (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (accounts : Slice (Ref n))
    (metas : Slice U8) (call : List (CallEntry n)) (i : Usize)
    (hi : i.val < metas.length) (hcap : i.val < 61)
    (hm : basalt_core.meta metas.val[i.val] accounts.len = .ok (.Err .Meta)) :
    entry.fill_call_loop.body (runtime w o slot vault) accounts metas call i =
      .ok (.done (.Err .InvalidArgument, call)) := by
  have hlt : i < metas.len := by simpa using hi
  have hmax : i < basalt_core.MAX_CPI_ACCOUNTS := by simpa [basalt_core.MAX_CPI_ACCOUNTS] using hcap
  obtain ⟨byte, hb, hv⟩ := Basalt.returns_of_spec (Slice.index_usize_spec metas i hi)
  subst byte
  simp [entry.fill_call_loop.body, hlt, hmax, hb, hm, core.result.Result.map_err,
    entry.refuse, P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The production loop terminates, and its only metadata refusal is an invalid account index. -/
theorem fill_call_loop_status (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (accounts : Slice (Ref n))
    (metas : Slice U8) (call : List (CallEntry n))
    (hbound : metas.length ≤ 61) (hlen : call.length = 61) :
    entry.fill_call_loop (runtime w o slot vault) call accounts metas 0#usize
      ⦃ r => r.2.length = 61 ∧
        ((r.1 = .Ok () ∧ ∀ k (hk : k < metas.length),
          metas.val[k].val % 64 < accounts.length) ∨
        (r.1 = .Err .InvalidArgument ∧ ¬ ∀ k (hk : k < metas.length),
          metas.val[k].val % 64 < accounts.length)) ⦄ := by
  unfold entry.fill_call_loop
  apply loop.spec_decr_nat (fun x => metas.length - x.2.val)
    (fun x => x.2.val ≤ metas.length ∧ x.1.length = 61 ∧
      ∀ k (hk : k < metas.length), k < x.2.val →
        metas.val[k].val % 64 < accounts.length)
  · intro ⟨current, i⟩ inv
    dsimp only at inv ⊢
    by_cases hi : i.val < metas.length
    · by_cases hv : metas.val[i.val].val % 64 < accounts.length
      · have hmex : ∃ m, basalt_core.meta metas.val[i.val] accounts.len = .ok (.Ok m) := by
          rw [Basalt.meta_result]
          have hv' : metas.val[i.val].val % 64 < accounts.val.length := hv
          simp [hv']
        obtain ⟨m, hm⟩ := hmex
        have hmprops := Basalt.meta_ok hm
        have hidx : m.index.val < accounts.val.length := by simpa using hmprops.2.1
        let a := accounts.val[m.index.val]
        have ha : accounts.val[m.index.val]? = some a := List.getElem?_eq_getElem hidx
        apply spec_mono (fill_call_body_resolved w o slot vault accounts metas current i
          hi (by omega) m a hm ha)
        intro r hr
        obtain ⟨j, rfl, hj⟩ := hr
        dsimp only
        refine ⟨⟨by omega, by simpa using inv.2.1, ?_⟩, by omega⟩
        intro k hk hkj
        by_cases hki : k < i.val
        · exact inv.2.2 k hk hki
        · have : k = i.val := by omega
          subst k
          exact hv
      · have hm : basalt_core.meta metas.val[i.val] accounts.len = .ok (.Err .Meta) := by
          rw [Basalt.meta_result]
          have hv' : ¬ metas.val[i.val].val % 64 < accounts.val.length := hv
          simp [hv']
        rw [fill_call_body_refused w o slot vault accounts metas current i hi (by omega) hm]
        simp only [spec_ok]
        exact ⟨inv.2.1, Or.inr ⟨True.intro, fun hall => hv (hall i.val hi)⟩⟩
    · have hlt : ¬ i < metas.len := by simpa using hi
      have heq : i.val = metas.length := by omega
      simp only [entry.fill_call_loop.body, hlt, ↓reduceIte, spec_ok]
      exact ⟨inv.2.1, Or.inl ⟨True.intro, fun k hk => inv.2.2 k hk (by omega)⟩⟩
  · exact ⟨by simp, hlen, by simp⟩

/-- The first signed-metadata pass emits the flags returned by the extracted core. -/
def flagReadsBytes {count : Usize} {bs : Bytes} : FlagReads count bs → List U8
  | .nil => []
  | .cons h t => h.flag :: flagReadsBytes t

theorem flag_reads_bytes_length {count : Usize} {bs : Bytes} (rs : FlagReads count bs) :
    (flagReadsBytes rs).length = bs.length := by
  induction rs with
  | nil => rfl
  | cons h t ih => simpa [flagReadsBytes] using congrArg Nat.succ ih

theorem flag_reads_at {count : Usize} {bs : Bytes} (rs : FlagReads count bs)
    (i : Nat) (hi : i < bs.length) :
    ∃ (m : basalt_core.Meta) (f : U8),
      basalt_core.meta bs[i] count = .ok (.Ok m) ∧
      basalt_core.meta_flags m = .ok f ∧
      (flagReadsBytes rs)[i]? = some f := by
  induction rs generalizing i with
  | nil => simp at hi
  | @cons b bs h t ih =>
    cases i with
    | zero => exact ⟨h.value, h.flag, h.parsed, h.flagged, rfl⟩
    | succ i => simpa [flagReadsBytes] using ih i (by simpa using hi)

/-- One production signed-flags step retains the core parser and flags result. -/
theorem read_flags_body_resolved (metas : Slice U8) (count : Usize)
    (flags : Array U8 61#usize) (i : Usize)
    (hi : i.val < metas.length) (hcap : i.val < 61)
    (m : basalt_core.Meta) (f : U8)
    (hm : basalt_core.meta metas.val[i.val] count = .ok (.Ok m))
    (hf : basalt_core.meta_flags m = .ok f) :
    entry.read_flags_loop.body metas count flags i
      ⦃ r => ∃ j, r = .cont (flags.set i f, j) ∧ j.val = i.val + 1 ⦄ := by
  have hlt : i < metas.len := by simpa using hi
  have hmax : i < basalt_core.MAX_CPI_ACCOUNTS := by simpa [basalt_core.MAX_CPI_ACCOUNTS] using hcap
  unfold entry.read_flags_loop.body
  simp only [hlt, hmax, ↓reduceIte]
  apply spec_bind (Slice.index_usize_spec metas i hi)
  intro byte hb
  subst byte
  simp only [hm, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    hf, bind_ok]
  apply spec_bind (Array.update_spec flags i f (by simpa using hcap))
  intro updated hu
  subst updated
  apply spec_bind (UScalar.add_spec (by scalar_tac))
  intro j hj
  simp only [spec_ok]
  exact ⟨j, rfl, by simpa using hj⟩

/-- The production signed-flags loop keeps order and preserves every unused array slot. -/
theorem read_flags_loop_resolved (metas : Slice U8) (count : Usize)
    (flags : Array U8 61#usize) (hbound : metas.length ≤ 61)
    (rs : FlagReads count metas.val) :
    entry.read_flags_loop flags metas count 0#usize
      ⦃ r => r.1 = .Ok () ∧
        (∀ k, k < metas.length → r.2.val[k]? = (flagReadsBytes rs)[k]?) ∧
        (∀ k, metas.length ≤ k → r.2.val[k]? = flags.val[k]?) ⦄ := by
  unfold entry.read_flags_loop
  apply loop.spec_decr_nat (fun x => metas.length - x.2.val)
    (fun x => x.2.val ≤ metas.length ∧
      (∀ k, k < x.2.val → x.1.val[k]? = (flagReadsBytes rs)[k]?) ∧
      (∀ k, x.2.val ≤ k → x.1.val[k]? = flags.val[k]?))
  · intro ⟨current, i⟩ inv
    dsimp only at inv ⊢
    by_cases hi : i.val < metas.length
    · obtain ⟨m, f, hm, hf, he⟩ := flag_reads_at rs i.val hi
      apply spec_mono (read_flags_body_resolved metas count current i hi (by omega) m f hm hf)
      intro r hr
      obtain ⟨j, rfl, hj⟩ := hr
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro k hk
        rw [Array.set_val_eq]
        by_cases heq : i.val = k
        · subst k
          have hlen : current.val.length = 61 := current.property
          simpa [List.getElem?_set_self (by omega : i.val < current.val.length)] using he.symm
        · rw [List.getElem?_set_ne heq]
          exact inv.2.1 k (by omega)
      · intro k hk
        rw [Array.set_val_eq]
        rw [List.getElem?_set_ne (by omega)]
        exact inv.2.2 k (by omega)
    · have hlt : ¬ i < metas.len := by simpa using hi
      have heq : i.val = metas.length := by omega
      simp only [entry.read_flags_loop.body, hlt, ↓reduceIte, spec_ok]
      exact ⟨True.intro, by simpa [heq] using inv.2.1, by simpa [heq] using inv.2.2⟩
  · exact ⟨by simp, by simp, by simp⟩

private theorem decision_return {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {a : α} (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem decision_refusal {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {e : basalt_core.Refusal} (h : m = .ok (.Err e)) :
    decision m = .error (Shell.refuse e) := by cases h; rfl

/-- Account resolution returns all ordered entries or the argument refusal. -/
theorem resolve_metas_classification (accounts : Slice (Ref n)) (bs : Bytes) :
    (∃ rs, resolveMetas accounts.val accounts.len bs = .ok rs ∧
      ∀ b ∈ bs, b.val % 64 < accounts.length) ∨
    (resolveMetas accounts.val accounts.len bs = .error .argument ∧
      ¬ ∀ b ∈ bs, b.val % 64 < accounts.length) := by
  induction bs with
  | nil => exact Or.inl ⟨.nil, rfl, by simp⟩
  | cons b bs ih =>
    by_cases hv : b.val % 64 < accounts.length
    · have hmex : ∃ m, basalt_core.meta b accounts.len = .ok (.Ok m) := by
        rw [Basalt.meta_result]
        have hv' : b.val % 64 < accounts.val.length := hv
        simp [hv']
      obtain ⟨m, hm⟩ := hmex
      have hmprops := Basalt.meta_ok hm
      have hidx : m.index.val < accounts.val.length := by simpa using hmprops.2.1
      let a := accounts.val[m.index.val]
      have ha : accounts.val[m.index.val]? = some a := List.getElem?_eq_getElem hidx
      rcases ih with ⟨rs, hrs, hvalid⟩ | ⟨hrs, hbad⟩
      · refine Or.inl ⟨.cons ⟨m, hm, a, ha⟩ rs, ?_, ?_⟩
        · simp only [resolveMetas, decision_return hm, Bind.bind, Except.bind, hrs]
          split
          · rename_i hs
            rw [ha] at hs
            contradiction
          · rename_i outer hs
            have he : outer = a := Option.some.inj (hs.symm.trans ha)
            subst outer
            rfl
        · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hv hvalid
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [resolveMetas, decision_return hm, Bind.bind, Except.bind, hrs]
          split <;> rfl
        · intro hall
          exact hbad (fun x hx => hall x (List.mem_cons_of_mem b hx))
    · have hm : basalt_core.meta b accounts.len = .ok (.Err .Meta) := by
        rw [Basalt.meta_result]
        have hv' : ¬ b.val % 64 < accounts.val.length := hv
        simp [hv']
      refine Or.inr ⟨?_, ?_⟩
      · simp only [resolveMetas, decision_refusal hm, Shell.refuse, Bind.bind, Except.bind]
      · intro hall
        exact hv (hall b (by simp))

/-- Complete metadata correspondence, including refusal class and exact ordered flags. -/
theorem fill_call_correspondence (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (accounts : Slice (Ref n))
    (metas : Slice U8) (target : Ref n) (hbound : metas.length ≤ 61) :
    entry.fill_call (runtime w o slot vault)
      (List.replicate maxCpiAccounts ⟨target, false, false⟩) accounts metas
      ⦃ r => match resolveMetas accounts.val accounts.len metas.val with
        | .ok rs => r = (.Ok (), rs.entries ++
            (List.replicate maxCpiAccounts ⟨target, false, false⟩).drop metas.length)
        | .error e => r.1 = .Err (code e) ⦄ := by
  rcases resolve_metas_classification accounts metas.val with ⟨rs, hrs, _⟩ | ⟨hrs, hbad⟩
  · rw [fill_call_result w o slot vault accounts metas target hbound rs]
    simp [hrs]
  · apply spec_mono (fill_call_loop_status w o slot vault accounts metas
      (List.replicate maxCpiAccounts ⟨target, false, false⟩) hbound (by simp))
    intro r hr
    rw [hrs]
    rcases hr.2 with ⟨_, hvalid⟩ | ⟨herr, _⟩
    · apply False.elim
      apply hbad
      intro b hb
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hb
      simpa only [he] using hvalid i hi
    · exact herr

/-- The production call passes precisely the resolved entries to the ledger invocation. -/
theorem call_resolved (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (l : Ledger n) (accounts : Slice (Ref n))
    (metas data : Slice U8) (target : Ref n) (seeds : Array (Slice U8) 4#usize)
    (hbound : metas.length ≤ 61) (rs : MetaReads accounts.val accounts.len metas.val) :
    entry.call (runtime w o slot vault) l target accounts metas data seeds =
      (runtime w o slot vault).invoke l target rs.entries metas.len data seeds := by
  unfold entry.call
  have hinit : (runtime w o slot vault).call_accounts target =
      .ok (List.replicate maxCpiAccounts ⟨target, false, false⟩) := rfl
  rw [hinit]
  simp only [bind_ok]
  rw [fill_call_result w o slot vault accounts metas target hbound rs]
  simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  have hl : rs.entries.length = metas.len.val := by simpa using meta_reads_entries_length rs
  have ht : (rs.entries ++
      (List.replicate maxCpiAccounts (⟨target, false, false⟩ : CallEntry n)).drop metas.length).take
          metas.len.val =
      rs.entries.take metas.len.val := by
    rw [← hl]
    simp
  simp only [runtime]
  rw [ht]

/-- A production signed-message step appends the selected address followed by its one-byte flag. -/
theorem fill_parts_body_resolved (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (l : Ledger n) (accounts : Slice (Ref n))
    (metas : Slice U8) (flags : Array U8 61#usize)
    (parts : Array (Slice U8) 124#usize) (i used : Usize)
    (hi : i.val < metas.length) (hcap : i.val < 61) (hu : used.val + 1 < 124)
    (m : basalt_core.Meta) (a : Ref n)
    (hm : basalt_core.meta metas.val[i.val] accounts.len = .ok (.Ok m))
    (ha : accounts.val[m.index.val]? = some a) :
    entry.fill_parts_loop.body (runtime w o slot vault)
      ArraySharedPSliceU8124.Insts.BasaltEntryHashParts l accounts flags metas parts i used
      ⦃ r => ∃ (j u1 u2 : Usize) (flagPart : Slice U8),
        r = .cont (((parts.set used (w.addr a.idx).to_slice).set u1 flagPart), j, u2) ∧
        j.val = i.val + 1 ∧ u1.val = used.val + 1 ∧ u2.val = used.val + 2 ∧
        flagPart.val = [flags.val[i.val]'(by simpa using hcap)] ⦄ := by
  have hlt : i < metas.len := by simpa using hi
  have hmax : i < basalt_core.MAX_CPI_ACCOUNTS := by simpa [basalt_core.MAX_CPI_ACCOUNTS] using hcap
  unfold entry.fill_parts_loop.body
  simp only [hlt, hmax, ↓reduceIte]
  apply spec_bind (Slice.index_usize_spec metas i hi)
  intro byte hb
  subst byte
  simp [hm, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.get, core.slice.index.Usize.get, ha, core.option.Option.ok_or,
    runtime, lift, ArraySharedPSliceU8124.Insts.BasaltEntryHashParts.put]
  apply spec_bind (Array.update_spec parts used (w.addr a.idx).to_slice (by scalar_tac))
  intro p1 hp1
  subst p1
  apply spec_bind (UScalar.add_spec (by scalar_tac))
  intro u1 hu1
  apply spec_bind (UScalar.add_spec (by scalar_tac))
  intro j hj
  apply spec_bind (Array.index_SliceIndexRangeUsizeSlice.step flags
    { start := i, «end» := j } (by scalar_tac) (by scalar_tac))
  intro flagPart hf
  apply spec_bind (Array.update_spec _ u1 flagPart (by scalar_tac))
  intro p2 hp2
  subst p2
  apply spec_bind (UScalar.add_spec (by scalar_tac))
  intro u2 hu2
  simp only [spec_ok]
  refine ⟨j, u1, u2, flagPart, rfl, by simpa using hj, by simpa using hu1,
    by simpa using hu2, ?_⟩
  rw [hf.1]
  have hj' : j.val = i.val + 1 := by simpa using hj
  have hidx : i.val < flags.val.length := by simpa using hcap
  simp only [List.slice]
  rw [hj', Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hidx]
  rfl

/-- Empty production flags input returns the unchanged array. -/
theorem read_flags_empty (metas : Slice U8) (count : Usize)
    (flags : Array U8 61#usize) (hmetas : metas.val = []) :
    entry.read_flags flags metas count = .ok (.Ok (), flags) := by
  have hm : metas.len = 0#usize := UScalar.eq_imp _ _ (by simp [hmetas])
  unfold entry.read_flags entry.read_flags_loop
  unfold loop
  simp [entry.read_flags_loop.body, hm]

/-- Empty production metadata contributes no signed-message suffix parts. -/
theorem fill_parts_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (l : Ledger n) (accounts : Slice (Ref n))
    (metas : Slice U8) (flags : Array U8 61#usize)
    (parts : Array (Slice U8) 124#usize) (hmetas : metas.val = []) :
    entry.fill_parts (runtime w o slot vault)
      ArraySharedPSliceU8124.Insts.BasaltEntryHashParts l parts accounts flags metas =
      .ok (.Ok 1#usize, parts) := by
  have hm : metas.len = 0#usize := UScalar.eq_imp _ _ (by simp [hmetas])
  unfold entry.fill_parts entry.fill_parts_loop
  unfold loop
  simp [entry.fill_parts_loop.body, hm]

/-- The production execute handler refuses a truncated header without changing the ledger. -/
theorem execute_short_fields (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vaultIndex : Option (Fin n)) (l : Ledger n)
    (vault receipt target : Ref n) (accounts : Slice (Ref n)) (fields : Slice U8)
    (hlen : fields.length < 17) :
    entry.execute (runtime w o slot vaultIndex) l vault receipt target accounts fields =
      .ok (.Err .InvalidInstructionData, l) := by
  have hlt : fields.len < 17#usize := by simpa using hlen
  simp [entry.execute, hlt, entry.execute.MALFORMED]

/-- Invalid account indices stop the production signed-flags pass before its current write. -/
theorem read_flags_body_refused (metas : Slice U8) (count : Usize)
    (flags : Array U8 61#usize) (i : Usize)
    (hi : i.val < metas.length) (hcap : i.val < 61)
    (hm : basalt_core.meta metas.val[i.val] count = .ok (.Err .Meta)) :
    entry.read_flags_loop.body metas count flags i =
      .ok (.done (.Err .InvalidArgument, flags)) := by
  have hlt : i < metas.len := by simpa using hi
  have hmax : i < basalt_core.MAX_CPI_ACCOUNTS := by simpa [basalt_core.MAX_CPI_ACCOUNTS] using hcap
  obtain ⟨byte, hb, hv⟩ := Basalt.returns_of_spec (Slice.index_usize_spec metas i hi)
  subst byte
  simp [entry.read_flags_loop.body, hlt, hmax, hb, hm, core.result.Result.map_err,
    entry.refuse, P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The production signed-flags pass terminates and classifies every bounded metadata refusal. -/
theorem read_flags_status (metas : Slice U8) (count : Usize)
    (flags : Array U8 61#usize) (hbound : metas.length ≤ 61) :
    entry.read_flags flags metas count
      ⦃ r => (r.1 = .Ok () ∧ ∀ k (hk : k < metas.length),
          metas.val[k].val % 64 < count.val) ∨
        (r.1 = .Err .InvalidArgument ∧ ¬ ∀ k (hk : k < metas.length),
          metas.val[k].val % 64 < count.val) ⦄ := by
  unfold entry.read_flags entry.read_flags_loop
  apply loop.spec_decr_nat (fun x => metas.length - x.2.val)
    (fun x => x.2.val ≤ metas.length ∧
      ∀ k (hk : k < metas.length), k < x.2.val → metas.val[k].val % 64 < count.val)
  · intro ⟨current, i⟩ inv
    dsimp only at inv ⊢
    by_cases hi : i.val < metas.length
    · by_cases hv : metas.val[i.val].val % 64 < count.val
      · have hmex : ∃ m, basalt_core.meta metas.val[i.val] count = .ok (.Ok m) := by
          rw [Basalt.meta_result]
          simp only [ite_eq_left hv]
          exact ⟨_, rfl⟩
        obtain ⟨m, hm⟩ := hmex
        apply spec_mono (read_flags_body_resolved metas count current i hi (by omega)
          m _ hm (Basalt.meta_flags_result m))
        intro r hr
        obtain ⟨j, rfl, hj⟩ := hr
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk hkj
        by_cases hki : k < i.val
        · exact inv.2 k hk hki
        · have : k = i.val := by omega
          subst k
          exact hv
      · have hm : basalt_core.meta metas.val[i.val] count = .ok (.Err .Meta) := by
          rw [Basalt.meta_result]
          simp only [ite_eq_right hv]
        rw [read_flags_body_refused metas count current i hi (by omega) hm]
        simp only [spec_ok]
        exact Or.inr ⟨True.intro, fun hall => hv (hall i.val hi)⟩
    · have hlt : ¬ i < metas.len := by simpa using hi
      have heq : i.val = metas.length := by omega
      simp only [entry.read_flags_loop.body, hlt, ↓reduceIte, spec_ok]
      exact Or.inl ⟨True.intro, fun k hk => inv.2 k hk (by omega)⟩
  · exact ⟨by simp, by simp⟩

/-- Invalid metadata is refused by execute_signed before signed-message construction or signing. -/
theorem execute_signed_invalid_meta (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (l : Ledger n) (receipt : Ref n)
    (key : Addr) (header : Slice U8) (accounts : Slice (Ref n)) (metas data : Slice U8)
    (hbound : metas.length ≤ 61)
    (hbad : ¬ ∀ k (hk : k < metas.length), metas.val[k].val % 64 < accounts.len.val) :
    entry.execute_signed (runtime w o slot vault) l receipt key header accounts metas data =
      .ok (.Err .InvalidArgument, l) := by
  obtain ⟨⟨r, flags⟩, hflags, hs⟩ := Basalt.returns_of_spec
    (read_flags_status metas accounts.len (Array.repeat 61#usize 0#u8) hbound)
  have herr : r = .Err .InvalidArgument := by
    rcases hs with ⟨_, hvalid⟩ | ⟨hr, _⟩
    · exact False.elim (hbad hvalid)
    · exact hr
  subst r
  unfold entry.execute_signed
  simp only [lift, bind_ok]
  rw [hflags]
  simp only [bind_ok, uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp

/-- With no metadata, execute_signed supplies exactly header then data to the existing signer. -/
theorem execute_signed_empty (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (vault : Option (Fin n)) (l : Ledger n) (receipt : Ref n)
    (key : Addr) (header : Slice U8) (accounts : Slice (Ref n)) (metas data : Slice U8)
    (hmetas : metas.val = []) :
    entry.execute_signed (runtime w o slot vault) l receipt key header accounts metas data =
      entry.signed (runtime w o slot vault) l receipt key
        (Slice.from [header, data] (by scalar_tac)) := by
  have hadd : ((1#usize + 1#usize) : Result Usize) = Result.ok (2#usize) := by
    obtain ⟨j, hj, hv⟩ := Basalt.returns_of_spec
      (UScalar.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    have he : j = 2#usize := UScalar.eq_imp _ _ (by simpa using hv)
    simpa only [he] using hj
  let base := Array.repeat 124#usize (Std.Array.empty U8).to_slice
  obtain ⟨p1, hp1, he1⟩ := Basalt.returns_of_spec
    (Array.update_spec base 0#usize header (by simp))
  subst p1
  obtain ⟨p2, hp2, he2⟩ := Basalt.returns_of_spec
    (Array.update_spec (base.set 0#usize header) 1#usize data (by simp))
  subst p2
  unfold entry.execute_signed
  simp only [lift, bind_ok]
  rw [read_flags_empty metas accounts.len _ hmetas]
  simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [hp1]
  simp only [bind_ok]
  rw [fill_parts_empty w o slot vault l accounts metas _ _ hmetas]
  simp only [bind_ok, uncurry]
  rw [hp2]
  simp only [bind_ok, hadd]
  have hprefix : ((base.set 0#usize header).set 1#usize data).val.take 2 = [header, data] := by
    simp [base, Array.set_val_eq, Array.repeat_val]
  simp only [Array.set_val_eq] at hprefix
  change ((base.val.set 0 header).set 1 data).take 2 = [header, data] at hprefix
  have hget : core.slice.Slice.get
      (core.slice.index.SliceIndexRangeToUsizeSlice (Slice U8))
      ((base.set 0#usize header).set 1#usize data).to_slice { «end» := 2#usize } =
      .ok (some (Slice.from [header, data] (by scalar_tac))) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      Slice.eq_iff, List.slice]
    exact hprefix
  rw [hget]
  simp only [bind_ok, core.option.Option.ok_or]

end Basalt.EntryLedger

