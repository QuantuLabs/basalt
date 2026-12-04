/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger

/-! # Initialization byte and System operations

The byte writes of `program/src/entry.rs::initialize` (source 17235294f2dd) use the extracted
slice primitives. Canonical seed tuples, System callbacks, ledger transfers and refusal classes
are related to `Basalt.Shell`. The handler's preceding checks and their composition are separate.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat}

/-- The extracted rent floor equals the enrollment minimum used by the ledger. -/
theorem initialize_rent_floor (r : U64) : core.cmp.impls.OrdU64.max r 1#u64 = max 1#u64 r := by
  apply UScalar.eq_of_val_eq
  rw [core.cmp.impls.OrdU64.max_val, max_def_lt 1#u64 r]
  split <;> scalar_tac

/-- A fixed address is retained by runtime seed parsing. -/
theorem address_seed_array (a : Addr) : addressSeed a.to_slice = some a := by
  simp [addressSeed]

/-- The canonical search tuple decodes to the two identity fields. -/
theorem search_seeds_canonical (domain key : Addr) :
    searchSeeds [entry.SEED, domain.to_slice, key.to_slice] = some (domain, key) := by
  simp [searchSeeds]

/-- The canonical signed tuple retains the identity fields and bump byte. -/
theorem signer_seeds_canonical (domain key : Addr) (bump : U8) :
    signerSeeds [entry.SEED, domain.to_slice, key.to_slice,
      (Array.make 1#usize [bump]).to_slice] = some (domain, key, bump) := by
  simp [signerSeeds]

/-- Runtime allocation decodes canonical seeds and calls the allocation model. -/
theorem runtime_allocate (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) (l : Ledger n) (v : Ref n) (domain key : Addr) (bump : U8) :
    (runtime w o slot vault).allocate l v 81#u64
      (Array.make 4#usize [entry.SEED, domain.to_slice, key.to_slice,
        (Array.make 1#usize [bump]).to_slice]) =
      writeResult l (do
        let next ← initAllocate w (w.addr v.idx) domain key bump (l v.idx)
        pure (put l v.idx next)) := by
  simp [runtime, fromOption, check, pure, Except.pure, Bind.bind, Except.bind]

/-- Runtime assignment decodes canonical seeds and calls the assignment model. -/
theorem runtime_assign (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) (l : Ledger n) (v : Ref n) (domain key : Addr) (bump : U8) :
    (runtime w o slot vault).assign l v
      (Array.make 4#usize [entry.SEED, domain.to_slice, key.to_slice,
        (Array.make 1#usize [bump]).to_slice]) =
      writeResult l (do
        let next ← initAssign w (w.addr v.idx) domain key bump (l v.idx)
        pure (put l v.idx next)) := by
  simp [runtime, fromOption, pure, Except.pure, Bind.bind, Except.bind]

/-- A successful transfer debits the payer and credits the distinct vault. -/
theorem transfer_success (l : Ledger n) (p v : Ref n) (amount : U64)
    (distinct : p.idx ≠ v.idx)
    (moved : InitTransfer (l p.idx) (l v.idx) amount)
    (h : initTransfer (l p.idx) (l v.idx) amount = .ok moved) :
    transfer l p v amount = .ok
      (put (put l p.idx {l p.idx with lamports := moved.debit})
        v.idx {l v.idx with lamports := moved.credit}) := by
  simp [transfer, h, pure, Except.pure, Bind.bind, Except.bind, put_other, Ne.symm distinct]

/-- A zero transfer leaves the ledger unchanged. -/
theorem transfer_zero (l : Ledger n) (p v : Ref n) (amount : U64)
    (distinct : p.idx ≠ v.idx) (zero : amount.val = 0) : transfer l p v amount = .ok l := by
  obtain ⟨moved, hm, hd, hc⟩ := initTransfer_zero (l p.idx) (l v.idx) amount zero
  rw [transfer_success l p v amount distinct moved hm, hd, hc]
  simp only [put, Function.update_eq_self]

/-- Initialization classifies System custom code one as insufficient funds. -/
theorem initialization_funds_code : errorClass true (.Custom 1#u32) = .funds := by
  rfl

/-- The runtime's returned error is classified only when forming an instruction outcome. -/
theorem outcome_write_result (initializing : Bool) (before : Ledger n)
    (r : Res (Ledger n)) (err : Err → Code) :
    outcome initializing (writeResult before r err) =
      r.mapError (fun e => errorClass initializing (err e)) := by
  cases r <;> rfl

/-- Canonical allocation preserves the exact System-model refusal and ledger update. -/
theorem runtime_allocate_outcome (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) (l : Ledger n) (v : Ref n) (domain key : Addr) (bump : U8) :
    outcome true ((runtime w o slot vault).allocate l v 81#u64
      (Array.make 4#usize [entry.SEED, domain.to_slice, key.to_slice,
        (Array.make 1#usize [bump]).to_slice])) =
      (do
        let next ← initAllocate w (w.addr v.idx) domain key bump (l v.idx)
        pure (put l v.idx next)) := by
  rw [runtime_allocate]
  by_cases hs : w.derivePda w.program domain key bump = some (w.addr v.idx)
  · by_cases hv : (l v.idx).owner = systemId ∧ (l v.idx).data.length = 0 ∧
        (l v.idx).executable = false
    all_goals
      simp only [initAllocate, check, hs, hv, ↓reduceDIte, Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
  · simp only [initAllocate, check, hs, ↓reduceDIte, Bind.bind, Except.bind]
    rfl

/-- Canonical assignment preserves the exact System-model refusal and ledger update. -/
theorem runtime_assign_outcome (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) (l : Ledger n) (v : Ref n) (domain key : Addr) (bump : U8) :
    outcome true ((runtime w o slot vault).assign l v
      (Array.make 4#usize [entry.SEED, domain.to_slice, key.to_slice,
        (Array.make 1#usize [bump]).to_slice])) =
      (do
        let next ← initAssign w (w.addr v.idx) domain key bump (l v.idx)
        pure (put l v.idx next)) := by
  rw [runtime_assign]
  by_cases hs : w.derivePda w.program domain key bump = some (w.addr v.idx)
  · by_cases hv : (l v.idx).owner = systemId
    all_goals
      simp only [initAssign, check, hs, hv, ↓reduceDIte, Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
  · simp only [initAssign, check, hs, ↓reduceDIte, Bind.bind, Except.bind]
    rfl

private theorem observed_option_error {α : Type} (v : Option α) (expected e : Err)
    (h : observe (fromOption v expected) = .error e) : e = expected := by
  cases v <;> simp_all [observe, fromOption]

set_option linter.unusedSimpArgs false in
/-- The transfer model can refuse only source, funding, arithmetic or owner checks. -/
theorem init_transfer_error {payer vault : Cell} {amount : U64} {e : Err}
    (h : initTransfer payer vault amount = .error e) :
    e = .argument ∨ e = .funds ∨ e = .overflow ∨ e = .runtime := by
  by_cases hz : amount.val = 0
  · simp [initTransfer, hz, pure, Except.pure] at h
  · by_cases hp : payer.data.length = 0
    · simp only [initTransfer, hz, hp, check, ↓reduceDIte, Bind.bind, Except.bind] at h
      cases hd : observe (fromOption (U64.checked_sub payer.lamports amount) .funds) with
      | error ed =>
        have he := observed_option_error _ _ _ hd
        subst ed
        simp only [hd, Bind.bind, Except.bind, Except.error.injEq] at h
        subst e
        simp
      | ok debit =>
        simp only [hd, Bind.bind, Except.bind] at h
        cases hc : observe (fromOption (U64.checked_add vault.lamports amount) .overflow) with
        | error ec =>
          have he := observed_option_error _ _ _ hc
          subst ec
          simp only [hc, Bind.bind, Except.bind, Except.error.injEq] at h
          subst e
          simp
        | ok credit =>
          simp only [hc, Bind.bind, Except.bind] at h
          by_cases ho : payer.owner = systemId
          all_goals simp_all [check, pure, Except.pure, Bind.bind, Except.bind]
    · simp [initTransfer, hz, hp, check, Bind.bind, Except.bind] at h
      exact Or.inl h.symm

/-- The actual transfer callback preserves all model results under initialization's error map. -/
theorem runtime_transfer_outcome (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) (l : Ledger n) (p v : Ref n) (amount : U64) :
    outcome true ((runtime w o slot vault).transfer l p v amount) = transfer l p v amount := by
  change outcome true (writeResult l (transfer l p v amount)
    (fun e => if e = .funds then .Custom 1#u32 else code e)) = transfer l p v amount
  unfold transfer
  cases ht : initTransfer (l p.idx) (l v.idx) amount with
  | ok moved => rfl
  | error e =>
    obtain he | he | he | he := init_transfer_error ht
    all_goals subst e; rfl

/-- The byte-write block used by the extracted initialization handler. -/
def initialWrite (state : Slice U8) (domain key : Addr) (bump : U8) : Result (Slice U8) := do
  let (s0, back0) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeToUsizeSlice U8) state { «end» := 8#usize }
  let magic ← lift (Array.to_slice basalt_core.MAGIC)
  let s0 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 magic
  let state := back0 s0
  let (s1, back1) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice U8) state
    { start := 8#usize, «end» := 40#usize }
  let d ← lift (Array.to_slice domain)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 d
  let state := back1 s1
  let (s2, back2) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice U8) state
    { start := 40#usize, «end» := 72#usize }
  let k ← lift (Array.to_slice key)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 k
  let state := back2 s2
  let (s3, back3) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice U8) state
    { start := 72#usize, «end» := 80#usize }
  let s3 ← core.slice.Slice.fill core.clone.CloneU8 s3 0#u8
  let b ← Array.index_usize (Array.make 1#usize [bump]) 0#usize
  Slice.update (back3 s3) 80#usize b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
/-- The writes replace every byte, independently of the original 81-byte contents. -/
theorem initial_write_spec (state : Slice U8) (domain key : Addr) (bump : U8)
    (size : state.length = 81) :
    initialWrite state domain key bump ⦃ out => out = initialData domain key bump ⦄ := by
  have hd : domain.val.length = 32 := by simp
  have hk : key.val.length = 32 := by simp
  have hm : basalt_core.MAGIC.val.length = 8 := by simp
  have ht : (state.val.drop 80).length = 1 := by simp [size]
  obtain ⟨last, hlast⟩ := List.length_eq_one_iff.mp ht
  unfold initialWrite
  repeat' step
  all_goals simp_all [Slice.len, Slice.length, Slice.eq_iff, Array.to_slice,
    Slice.setSlice!, Slice.set, Slice.setAtNat, List.slice, List.setSlice!,
    initialData, List.take_append, List.drop_append, List.append_assoc,
    List.take_of_length_le]

/-- The extracted slice primitives return exactly the initial model bytes. -/
theorem initial_write_result (state : Slice U8) (domain key : Addr) (bump : U8)
    (size : state.length = 81) :
    initialWrite state domain key bump = .ok (initialData domain key bump) := by
  have h := initial_write_spec state domain key bump size
  cases hr : initialWrite state domain key bump <;> simp_all

/-- The all-zero allocation is a concrete input satisfying the write block's length premise. -/
theorem initial_write_length_witness :
    (Array.repeat 81#usize 0#u8).to_slice.length = 81 := by
  decide

/-- The byte block accepts the zero-filled System allocation and returns the model bytes. -/
theorem initial_write_zero_result :
    initialWrite (Array.repeat 81#usize 0#u8).to_slice systemId systemId 0#u8 =
      .ok (initialData systemId systemId 0#u8) :=
  initial_write_result _ _ _ _ initial_write_length_witness

/-- The byte block refuses a short buffer at its first extracted slice operation. -/
theorem initial_write_short_refusal :
    initialWrite (Aeneas.Std.Array.empty U8).to_slice systemId systemId 0#u8 =
      Result.fail .panic := by
  simp [initialWrite, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]

/-- Runtime borrowing and release install the bytes produced by the initialization write block. -/
theorem runtime_initial_write (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) (l : Ledger n) (v : Ref n) (domain key : Addr) (bump : U8)
    (size : (l v.idx).data.length = 81) :
    (do
      let (r, l') ← (runtime w o slot vault).borrow_mut l v
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue guard => do
        let (state, back) ← (runtime w o slot vault).bytes_mut guard
        let state' ← initialWrite state domain key bump
        let l'' ← (runtime w o slot vault).release_mut l' (back state')
        .ok (core.result.Result.Ok (), l'')
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame Code) residual
        .ok (r, l')) =
      .ok (core.result.Result.Ok (),
        put l v.idx {l v.idx with data := initialData domain key bump}) := by
  simp only [runtime, core.result.Result.Insts.CoreOpsTry.branch]
  simp only [bind_tc_ok, initial_write_result _ domain key bump size]

/-- The extracted initialization split and fixed-array parsers agree with the model's fields. -/
theorem initialize_fields_split (fields : Slice U8) (size : fields.length = 64) :
    ∃ domain key : Addr,
      core.slice.Slice.split_at fields 32#usize = .ok (domain.to_slice, key.to_slice) ∧
      entry.array 32#usize domain.to_slice = .ok (.Ok domain) ∧
      entry.array 32#usize key.to_slice = .ok (.Ok key) ∧
      initFields fields.val = .ok (domain, key) := by
  have hd : (fields.val.take 32).length = 32 := by simp [size]
  have hk : (fields.val.drop 32).length = 32 := by simp [size]
  let domain : Addr := Array.from (fields.val.take 32) hd
  let key : Addr := Array.from (fields.val.drop 32) hk
  refine ⟨domain, key, ?_, array_to_slice_result _ _, array_to_slice_result _ _, ?_⟩
  · have size' : fields.val.length = 64 := size
    simp [core.slice.Slice.split_at, size', List.splitAt_eq, domain, key, Array.to_slice]
  · simp [initFields, chunk, fixed, hd, hk, domain, key, Bind.bind, Except.bind,
      pure, Except.pure]

/-- A concrete two-field slice meets initialization's parsing length. -/
theorem initialize_fields_length_witness :
    (Array.repeat 64#usize 0#u8).to_slice.length = 64 := by
  decide

end Basalt.EntryLedger




