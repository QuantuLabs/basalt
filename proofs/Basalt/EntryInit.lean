/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryInitOps
import Basalt.EntryBytes
import Basalt.EntryAccess

/-! # Production initializer correspondence

The initialization handler translated from `program/src/entry.rs` at 17235294f2dd is
related to the account-ledger initialization model, including refusal outcomes.
This result concerns the ledger runtime; SBF execution is separate.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

attribute [local implicit_reducible] UScalar.cMax UScalar.rMax
  U8.rMax U32.rMax U64.rMax

set_option autoImplicit false in
private theorem observed_ok {α : Type} {m : Res α} {a : α} (h : m = .ok a) :
    observe m = .ok ⟨a, h⟩ := by cases h; rfl

set_option autoImplicit false in
private theorem observed_error {α : Type} {m : Res α} {e : Err} (h : m = .error e) :
    observe m = .error e := by cases h; rfl

set_option autoImplicit false in
private theorem array_eq_result (a b : Addr) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a = b)) := by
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
    cases r <;> simp_all
  | vis e k => simp [hr] at he
  | div => simp [hr] at he

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem init_fields_bad (fields : Slice U8) (size : fields.length ≠ 64) :
    initFields fields.val = .error .instruction := by
  have hs : fields.val.length ≠ 64 := size
  by_cases h : 32 ≤ fields.val.length
  · have ht : min 32 fields.val.length = 32 := Nat.min_eq_left h
    have hk : fields.val.length - 32 ≠ 32 := by omega
    simp [initFields, chunk, fixed, List.length_take, List.length_drop, ht, hk,
      Bind.bind, Except.bind, pure, Except.pure]
  · have ht : min 32 fields.val.length ≠ 32 := by omega
    simp [initFields, chunk, fixed, List.length_take, ht, Bind.bind, Except.bind]

set_option autoImplicit false in
private theorem res_cases {α : Type} (r : Res α) :
    (∃ e, r = .error e) ∨ ∃ a, r = .ok a := by
  cases r with
  | error e => exact .inl ⟨e, rfl⟩
  | ok a => exact .inr ⟨a, rfl⟩

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem allocate_error {n : Nat} (w : World n) (address domain key : Addr)
    (bump : U8) (v : Cell) (e : Err)
    (h : initAllocate w address domain key bump v = .error e) : e = .runtime := by
  by_cases hs : w.derivePda w.program domain key bump = some address
  · by_cases hv : v.owner = systemId ∧ v.data.length = 0 ∧ v.executable = false
    · simp [initAllocate, check, hs, hv, Bind.bind, Except.bind, pure, Except.pure] at h
    · simpa only [initAllocate, check, hs, hv, ↓reduceDIte, Bind.bind, Except.bind,
        Except.error.injEq] using h.symm
  · simpa only [initAllocate, check, hs, ↓reduceDIte, Bind.bind, Except.bind,
      Except.error.injEq] using h.symm

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem assign_error {n : Nat} (w : World n) (address domain key : Addr)
    (bump : U8) (v : Cell) (e : Err)
    (h : initAssign w address domain key bump v = .error e) : e = .runtime := by
  by_cases hs : w.derivePda w.program domain key bump = some address
  · by_cases hv : v.owner = systemId
    · simp [initAssign, check, hs, hv, Bind.bind, Except.bind, pure, Except.pure] at h
    · simpa [initAssign, check, hs, hv, Bind.bind, Except.bind] using h.symm
  · simpa [initAssign, check, hs, Bind.bind, Except.bind] using h.symm

set_option autoImplicit false in
private theorem bind_let_pair {α β γ δ : Type} (p : α × β)
    (f : α → β → Result γ) (g : γ → Result δ) :
    Std.bind (let (a, b) := p; f a b) g =
      (let (a, b) := p; Std.bind (f a b) g) := by cases p; rfl

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem initial_write_bind {α : Type} (state : Slice U8) (domain key : Addr)
    (bump : U8) (next : Slice U8 → Result α) (size : state.length = 81) :
    (do
      let (s0, back0) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) state { «end» := 8#usize }
      let s0 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0
        basalt_core.MAGIC.to_slice
      let (s1, back1) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) (back0 s0)
        { start := 8#usize, «end» := 40#usize }
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 domain.to_slice
      let (s2, back2) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) (back1 s1)
        { start := 40#usize, «end» := 72#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 key.to_slice
      let (s3, back3) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) (back2 s2)
        { start := 72#usize, «end» := 80#usize }
      let s3 ← core.slice.Slice.fill core.clone.CloneU8 s3 0#u8
      let b ← Array.index_usize (Array.make 1#usize [bump]) 0#usize
      let state' ← Slice.update (back3 s3) 80#usize b
      next state') = next (initialData domain key bump) := by
  have h := congrArg (fun r : Result (Slice U8) => Std.bind r next)
    (initial_write_result state domain key bump size)
  simp +zetaHave only [initialWrite, lift, bind_ok, Bind.bind,
    Std.bind_assoc, bind_let_pair, uncurry, uncurry_apply_pair] at h ⊢
  exact h

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem outcome_follow {n : Nat}
    (m : Result (core.result.Result Unit Code × Ledger n))
    (next : Ledger n → Result (core.result.Result Unit Code × Ledger n)) :
    outcome true (do
      let (r, l) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => next l
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame Code) residual
        .ok (r, l)) =
      (do let l ← outcome true m; outcome true (next l)) := by
  cases m with
  | ret pair =>
    rcases pair with ⟨r, l⟩
    cases r with
    | Ok value =>
      cases value
      simp only [uncurry_apply_pair, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        outcome_ok, Bind.bind, Except.bind]
    | Err e =>
      simp only [uncurry_apply_pair, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, outcome_err, Bind.bind, Except.bind]
  | vis e k => simp only [bind_vis]; rfl
  | div => simp only [bind_div]; rfl

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
private theorem transfer_step {n : Nat} (w : World n) {c : Callee n}
    (o : Oracle w c) (slot : U64) (i : Option (Fin n)) (l : Ledger n)
    (p v : Ref n) (amount : U64)
    (next : Ledger n → Result (core.result.Result Unit Code × Ledger n))
    (distinct : p.idx ≠ v.idx) :
    outcome true (if amount > 0#u64 then do
      let (r, l') ← writeResult l (transfer l p v amount)
        (fun e => if e = .funds then .Custom 1#u32 else code e)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => next l'
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame Code) residual
        .ok (r, l')
    else next l) =
      (do let l' ← transfer l p v amount; outcome true (next l')) := by
  have mapped : outcome true (writeResult l (transfer l p v amount)
      (fun e => if e = .funds then .Custom 1#u32 else code e)) = transfer l p v amount :=
    runtime_transfer_outcome w o slot i l p v amount
  by_cases positive : amount > 0#u64
  · simp only [positive, ↓reduceIte, outcome_follow, mapped]
  · have zero : amount.val = 0 := by
      change ¬ (0 : Nat) < amount.val at positive
      omega
    simp only [positive, ↓reduceIte, transfer_zero l p v amount distinct zero,
      Bind.bind, Except.bind]

set_option autoImplicit false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The production initializer and ledger initialization have the same complete outcome. -/
theorem initialize_result {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (i : Option (Fin n)) (l : Ledger n) (p v s : Ref n)
    (fields : Slice U8) (hpv : p.idx ≠ v.idx) (_hps : p.idx ≠ s.idx)
    (_hvs : v.idx ≠ s.idx) :
    outcome true (entry.initialize (runtime w o slot i) l p v s fields) =
      Except.map Shell.Initialized.ledger (Shell.initialize w l p v s fields.val) := by
  by_cases size : fields.length = 64
  · obtain ⟨domain, key, split_eq, domain_eq, key_eq, parsed⟩ :=
      initialize_fields_split fields size
    unfold entry.initialize
    have size_eq : Slice.len fields = 64#usize := by
      apply UScalar.eq_of_val_eq
      exact size
    simp +zetaHave only [size_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [split_eq]
    simp +zetaHave only [uncurry_apply_pair, bind_ok]
    rw [domain_eq]
    simp +zetaHave only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [key_eq]
    simp +zetaHave only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp +zetaHave only [Shell.initialize, observed_ok parsed, Bind.bind, Except.bind]
    simp +zetaHave only [runtime, array_ne_result, array_eq_result, lift, Array.val_to_slice,
      Array.make_val, bind_ok, uncurry_apply_pair]
    by_cases signer : p.signer = true
    · simp +zetaHave only [signer, ↓reduceIte, check, ↓reduceDIte, Bind.bind, Except.bind]
      by_cases flags : p.writable = true ∧ v.writable = true ∧ s.writable = false
      · simp +zetaHave only [flags, ↓reduceDIte, Bind.bind, Except.bind]
        have pf := flags.1
        have vf := flags.2.1
        have sf := flags.2.2
        simp +zetaHave only [pf, vf, sf, Bool.false_eq_true, ↓reduceIte]
        by_cases sys : w.addr s.idx = systemId ∧ (l s.idx).executable = true
        · simp +zetaHave only [sys, ↓reduceDIte, Bind.bind, Except.bind,
            sys.1, sys.2, ne_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases empty : (l v.idx).owner = systemId ∧ (l v.idx).data.length = 0 ∧
              (l v.idx).executable = false
          · have length_zero : (l v.idx).data.len = 0#usize := by
              apply UScalar.eq_of_val_eq
              exact empty.2.1
            simp +zetaHave only [empty, ↓reduceDIte, Bind.bind, Except.bind, empty.1, decide_true,
              length_zero, bne_self_eq_false, empty.2.2, Bool.false_eq_true, ↓reduceIte]
            by_cases nonzero : domain ≠ systemId ∧ key ≠ systemId
            · simp +zetaHave only [nonzero.1, nonzero.2, not_false_eq_true, true_and, and_true,
                ↓reduceDIte, Bind.bind, Except.bind]
              have zero_array : Array.repeat 32#usize 0#u8 = systemId := rfl
              simp +zetaHave only [zero_array, nonzero.1, nonzero.2, decide_false,
                Bool.false_eq_true, ↓reduceIte, search_seeds, Option.bind_some]
              by_cases absent : w.findPda w.program domain key = none
              · have no_model : fromOption (w.findPda w.program domain key) .seeds =
                    .error .seeds := by simp +zetaHave [absent, fromOption]
                simp +zetaHave [observed_error no_model, absent, nonzero.1, nonzero.2,
                  core.option.Option.ok_or,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  bind_ok, Except.map, outcome_err, errorClass]
              · obtain ⟨pair, found⟩ := Option.ne_none_iff_exists'.mp absent
                rcases pair with ⟨address, bump⟩
                have found_model : fromOption (w.findPda w.program domain key) .seeds =
                    .ok (address, bump) := by simp +zetaHave [found, fromOption]
                simp +zetaHave only [observed_ok found_model, found, core.option.Option.ok_or,
                  core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                  Bind.bind, Except.bind, uncurry_apply_pair]
                by_cases canonical : w.addr v.idx = address
                · simp +zetaHave only [canonical, ne_self_iff_false, decide_false,
                    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Bind.bind, Except.bind]
                  simp +zetaHave only [nonzero, nonzero.1, nonzero.2,
                    not_false_eq_true, true_and, and_true, ↓reduceDIte, Bind.bind, Except.bind,
                    core.num.U64.saturating_sub]
                  have vault_len : basalt_core.VAULT_LEN = 81#usize := by
                    simp +zetaHave only [basalt_core.VAULT_LEN]
                  simp +zetaHave only [vault_len, initialize_rent_floor]
                  erw [transfer_step w o slot i l p v _ _ hpv]
                  simp +zetaHave only [signer_seeds, fromOption, Option.bind_some,
                    Bind.bind, Except.bind]
                  have cast_len : UScalar.cast .U64 81#usize = 81#u64 := by
                    apply UScalar.eq_of_val_eq
                    simp [UScalar.cast_val_eq]
                  have len_val : (81#usize).val = 81 := by scalar_tac
                  simp +zetaHave only [cast_len, check, ↓reduceDIte,
                    pure, Except.pure, Bind.bind, Except.bind, transfer, Option.elim, len_val]
                  erw [len_val]
                  let topup := UScalar.saturating_sub (max 1#u64 (w.rent 81)) (l v.idx).lamports
                  obtain ⟨e, moved_eq⟩ | ⟨moved, moved_eq⟩ :=
                    res_cases (initTransfer (l p.idx) (l v.idx) topup)
                  · dsimp only [topup] at moved_eq
                    simp +zetaHave only [moved_eq, observed_error moved_eq,
                      Bind.bind, Except.bind, Except.map]
                    simp +zetaHave [nonzero, nonzero.1, nonzero.2, check]
                  · dsimp only [topup] at moved_eq
                    simp +zetaHave only [moved_eq, observed_ok moved_eq,
                      Bind.bind, Except.bind, put_here, put_other, Ne.symm hpv]
                    simp +zetaHave only [writeResult, put_here, put_other, Ne.symm hpv]
                    obtain ⟨e, allocated_eq⟩ | ⟨allocated, allocated_eq⟩ := res_cases
                      (initAllocate w (w.addr v.idx) domain key bump
                        {l v.idx with lamports := moved.credit})
                    · have he := allocate_error w (w.addr v.idx) domain key bump
                        {l v.idx with lamports := moved.credit} e allocated_eq
                      subst e
                      simp +zetaHave [← canonical, allocated_eq, observed_error allocated_eq,
                        writeResult, core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from, bind_ok, uncurry_apply_pair,
                        Bind.bind, Except.bind, Except.map, outcome_err, code, errorClass,
                        put_here, put_other, Ne.symm hpv, nonzero.1, nonzero.2]
                    · simp +zetaHave only [← canonical, allocated_eq, observed_ok allocated_eq,
                        writeResult, core.result.Result.Insts.CoreOpsTry.branch,
                        bind_ok, uncurry_apply_pair, Bind.bind, Except.bind, pure, Except.pure,
                        put_here, put_other, Ne.symm hpv, nonzero.1, nonzero.2,
                        not_false_eq_true, true_and, and_true, ↓reduceDIte]
                      have payer_frame := put_other l p.idx v.idx
                        {l p.idx with lamports := moved.debit} (Ne.symm hpv)
                      conv_lhs =>
                        rw [payer_frame]
                        erw [allocated_eq]
                      simp +zetaHave +autoUnfold only [bind_ok, uncurry_apply_pair,
                        core.result.Result.Insts.CoreOpsTry.branch, put_here,
                        Bind.bind, Except.bind, pure, Except.pure]
                      obtain ⟨e, assigned_eq⟩ | ⟨assigned, assigned_eq⟩ :=
                        res_cases (initAssign w (w.addr v.idx) domain key bump allocated)
                      · have he := assign_error w (w.addr v.idx) domain key bump
                          allocated e assigned_eq
                        subst e
                        simp +zetaHave [assigned_eq, observed_error assigned_eq,
                          writeResult, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from, bind_ok, uncurry_apply_pair,
                          Bind.bind, Except.bind, Except.map, outcome_err, code, errorClass,
                        put_here, put_other, Ne.symm hpv, nonzero.1, nonzero.2]
                      · simp +zetaHave only [assigned_eq, observed_ok assigned_eq, writeResult,
                          core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair,
                          Bind.bind, Except.bind, pure, Except.pure, put_here,
                          nonzero.1, nonzero.2, not_false_eq_true, true_and, and_true,
                          ↓reduceDIte]
                        conv_rhs => erw [dite_eq_left nonzero]
                        simp +zetaHave only [Bind.bind, Except.bind]
                        by_cases post : assigned.owner = w.program ∧
                            assigned.data.length = 81 ∧
                            (max 1#u64 (w.rent 81)).val ≤ assigned.lamports.val
                        · conv_rhs => erw [dite_eq_left post]
                          have length_eq : assigned.data.len = 81#usize := by
                            apply UScalar.eq_of_val_eq
                            exact post.2.1
                          have rent_ok : ¬ assigned.lamports < max 1#u64 (w.rent 81) := by
                            change ¬ assigned.lamports.val < (max 1#u64 (w.rent 81)).val
                            omega
                          simp +zetaHave only [post, post.1, decide_true, length_eq,
                            bne_self_eq_false, Bool.false_eq_true, rent_ok, ↓reduceIte,
                            ↓reduceDIte, Bind.bind, Except.bind]
                          erw [initial_write_bind assigned.data domain key bump _ post.2.1]
                          simp +zetaHave only [outcome_ok, Except.map, Initialized.ledger,
                            Initialized.payerCell, Initialized.vaultCell, post.1,
                            true_and, and_true, ↓reduceDIte, Bind.bind, Except.bind]
                          apply congrArg Except.ok
                          funext j
                          by_cases hj : j = v.idx
                          · subst j
                            simp
                          · simp [hj]
                        · conv_rhs => erw [dite_eq_right post]
                          simp +zetaHave only [post, ↓reduceDIte,
                            Bind.bind, Except.bind, Except.map]
                          by_cases owner : assigned.owner = w.program
                          · by_cases length : assigned.data.length = 81
                            · have length_eq : assigned.data.len = 81#usize := by
                                apply UScalar.eq_of_val_eq
                                exact length
                              have rent_bad : assigned.lamports < max 1#u64 (w.rent 81) := by
                                change assigned.lamports.val < (max 1#u64 (w.rent 81)).val
                                by_contra h
                                exact post ⟨owner, length, by omega⟩
                              simp [owner, length_eq, rent_bad, outcome_err, errorClass]
                            · have length_ne : assigned.data.len ≠ 81#usize := by
                                intro h
                                apply length
                                have h' := congrArg UScalar.val h
                                simpa using h'
                              simp [owner, length_ne, outcome_err, errorClass]
                          · simp [owner, outcome_err, errorClass]
                · simp +zetaHave [canonical, nonzero.1, nonzero.2, check,
                    outcome_err, errorClass, Except.map]
            · have zero_array : Array.repeat 32#usize 0#u8 = systemId := rfl
              by_cases hd : domain = systemId
              · simp +zetaHave [zero_array, hd, nonzero, check, outcome_err, errorClass, Except.map]
              · have hk : key = systemId := by tauto
                simp +zetaHave [zero_array, hd, hk, nonzero, check,
                  outcome_err, errorClass, Except.map]
          · simp +zetaHave only [empty, ↓reduceDIte, Bind.bind, Except.bind, Except.map]
            by_cases owner : (l v.idx).owner = systemId
            · by_cases length : (l v.idx).data.len = 0#usize
              · have ex : (l v.idx).executable = true := by
                  have hz : (l v.idx).data.length = 0 := congrArg UScalar.val length
                  cases hx : (l v.idx).executable <;> simp_all
                simp +zetaHave [owner, length, ex, empty, check,
                  outcome_err, errorClass, Except.map]
              · simp +zetaHave [owner, length, empty, check, outcome_err, errorClass, Except.map]
            · simp +zetaHave [owner, empty, check, outcome_err, errorClass, Except.map]
        · by_cases address : w.addr s.idx = systemId
          · have ex : (l s.idx).executable = false := by
              cases hx : (l s.idx).executable <;> simp_all
            simp +zetaHave [address, ex, sys, check, outcome_err, errorClass, Except.map]
          · simp +zetaHave [address, sys, check, outcome_err, errorClass, Except.map]
      · simp +zetaHave only [flags, ↓reduceDIte, Bind.bind, Except.bind, Except.map]
        by_cases hp : p.writable = true
        · by_cases hv : v.writable = true
          · have hs : s.writable = true := by cases h : s.writable <;> simp_all
            simp +zetaHave [hp, hv, hs, outcome_err, errorClass]
          · simp +zetaHave [hp, hv, outcome_err, errorClass]
        · simp +zetaHave [hp, outcome_err, errorClass]
    · simp +zetaHave [signer, check, outcome_err, errorClass, Except.map]
  · have bad := init_fields_bad fields size
    have size_ne : Slice.len fields ≠ 64#usize := by
      intro h
      apply size
      exact congrArg UScalar.val h
    simp +zetaHave [entry.initialize, size_ne, Shell.initialize, observed_error bad,
      Bind.bind, Except.bind, Except.map, outcome_err, errorClass]

set_option autoImplicit false in
/-- Three account positions satisfy the initializer's account-separation premises. -/
theorem initialize_distinct_witness :
    (⟨0, true, true⟩ : Ref 3).idx ≠ (⟨1, true, false⟩ : Ref 3).idx ∧
    (⟨0, true, true⟩ : Ref 3).idx ≠ (⟨2, false, false⟩ : Ref 3).idx ∧
    (⟨1, true, false⟩ : Ref 3).idx ≠ (⟨2, false, false⟩ : Ref 3).idx := by decide

set_option autoImplicit false in
set_option linter.unusedSimpArgs false in
/-- Empty initialization fields are refused before any account state is observed. -/
theorem initialize_empty_refused {n : Nat} (w : World n) {c : Callee n}
    (o : Oracle w c) (slot : U64) (i : Option (Fin n)) (l : Ledger n) (p v s : Ref n) :
    outcome true (entry.initialize (runtime w o slot i) l p v s
      (Aeneas.Std.Array.empty U8).to_slice) = .error .instruction := by
  have h : Slice.len (Aeneas.Std.Array.empty U8).to_slice = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  simp only [entry.initialize, h,
    show (0#usize != 64#usize) = true from by decide,
    ↓reduceIte, outcome_err]
  rfl


end Basalt.EntryLedger
