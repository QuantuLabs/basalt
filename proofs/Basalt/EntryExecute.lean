/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryMetas
import Basalt.EntryAccess
import Basalt.EntryLoad
import Basalt.EntryExecuteParse
import Basalt.EntryHash
import Basalt.Uniform

/-! # Production execute correspondence

The translated `program/src/entry.rs::execute` at source 0752b2c23156 has the complete
account-ledger outcome of `Shell.walletExecute`, including refusal outcomes.
The post-parser continuation uses the actual runtime helpers and invocation oracle.
This result concerns the linked ledger runtime; SBF execution is separate.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Basalt.Shell basalt
namespace Basalt.EntryLedger
section
set_option autoImplicit false
variable {n : Nat}

private theorem observed_ok {α : Type} {m : Res α} {a : α} (h : m = .ok a) :
    observe m = .ok ⟨a, h⟩ := by cases h; rfl
private theorem observed_error {α : Type} {m : Res α} {e : Err} (h : m = .error e) :
    observe m = .error e := by cases h; rfl
private theorem res_cases {α : Type} (m : Res α) :
    (∃ e, m = .error e) ∨ ∃ a, m = .ok a := by
  cases m with
  | error e => exact .inl ⟨e, rfl⟩
  | ok a => exact .inr ⟨a, rfl⟩
private theorem extracted_ok {α : Type} {m : Result α} {a : α} (h : m = .ok a) :
    extracted m = .ok ⟨a, h⟩ := by cases h; rfl
private theorem decision_ok {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {a : α} (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl
private theorem decision_error {α : Type} {m : Result (core.result.Result α basalt_core.Refusal)}
    {e : basalt_core.Refusal} (h : m = .ok (.Err e)) :
    decision m = .error (Shell.refuse e) := by cases h; rfl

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

private theorem run_writable (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (a : Ref n) :
    (runtime w o slot v).writable l a = .ok a.writable := rfl

private theorem run_executable (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (a : Ref n) :
    (runtime w o slot v).executable l a = .ok (l a.idx).executable := rfl

private theorem run_address (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (a : Ref n) :
    (runtime w o slot v).address l a = .ok (w.addr a.idx) := rfl

private theorem run_program (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) :
    (runtime w o slot v).program_id l = .ok w.program := rfl

private theorem run_clock (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) :
    (runtime w o slot v).clock l = .ok (.Ok slot) := rfl

private theorem run_balance (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (v : Option (Fin n)) (l : Ledger n) (a : Ref n) :
    (runtime w o slot v).lamports l a = .ok (l a.idx).lamports := rfl

/-- The actual invoke projection passes the exact resolved prefix to the genuine oracle. -/
theorem execute_invoke_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v target : Ref n)
    (accounts : Slice (Ref n)) (metas data : Slice U8)
    (rs : MetaReads accounts.val accounts.len metas.val) (domain key : Addr) (bump : U8) :
    (runtime w o slot (some v.idx)).invoke l target rs.entries metas.len data
      (Array.make 4#usize [entry.SEED, domain.to_slice, key.to_slice,
        (Array.make 1#usize [bump]).to_slice]) =
      writeResult l (do
        let invoked ← o ⟨target.idx, v.idx, domain, key, bump, rs.entries, data.val⟩ l
        return invoked.ledger) := by
  have hlen : rs.entries.length = metas.len.val := by
    simpa only [Slice.len_val] using meta_reads_entries_length rs
  have used_entries : rs.entries.take metas.len.val = rs.entries := by
    rw [← hlen]
    exact List.take_length
  simp only [runtime, Array.make_val, signer_seeds, fromOption, Option.elim,
    Bind.bind, Except.bind]
  rw [used_entries]

/-- The exact production execute continuation after the checked field split. -/
def executeParsed (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (h : Ledger n) (vault receipt target : Ref n) (accounts : Slice (Ref n))
    (nonce expiry : U64) (count : U8) (metas data : Slice U8) := do
  let RuntimeInst := runtime w o slot (some vault.idx)
  let b ← basalt_core.uniform metas
  if b
  then
    let b1 ← RuntimeInst.writable h vault
    if b1
    then
      let b2 ← RuntimeInst.executable h target
      if b2
      then
        let a ← RuntimeInst.address h target
        let a1 ← RuntimeInst.program_id h
        let b3 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            a a1
        if b3
        then
          Result.ok (core.result.Result.Err
            solana_program_error.ProgramError.IncorrectProgramId, h)
        else
          let (r2, h1) ← entry.load RuntimeInst h vault
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 ← entry.Loaded.scope RuntimeInst val2 h1 vault
            let a2 ← RuntimeInst.address h1 target
            let header ←
              basalt_core.execute_header s2 nonce expiry a2 count
            let s3 ← lift (Array.to_slice header)
            let (r3, h2) ←
              entry.execute_signed RuntimeInst h1 receipt val2.key s3
                accounts metas data
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r4 ← RuntimeInst.clock h2
              let cf4 ←
                core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r5 ←
                  basalt_core.execute val2.vault nonce expiry val4 val3
                let r6 ←
                  core.result.Result.map_err
                    P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                    r5 (entry.refuse)
                let cf5 ←
                  core.result.Result.Insts.CoreOpsTry.branch r6
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let (r7, h3) ←
                    entry.store RuntimeInst h2 vault val5
                  let cf6 ←
                    core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let before ← RuntimeInst.lamports h3 vault
                    let s4 ← lift (Array.to_slice val2.domain)
                    let s5 ← lift (Array.to_slice val2.key)
                    let s6 ← lift (Array.to_slice val2.bump)
                    let (r8, h4) ←
                      entry.call RuntimeInst h3 target accounts metas
                        data
                        (Array.make 4#usize [
                          entry.SEED, s4, s5, s6
                          ])
                    let cf7 ←
                      core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i5 ← RuntimeInst.lamports h4 vault
                      let r9 ← basalt_core.held before i5
                      let r10 ←
                        core.result.Result.map_err
                          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                          r9 (entry.refuse)
                      Result.ok (r10, h4)
                    | core.ops.control_flow.ControlFlow.Break
                      residual =>
                      let r9 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          Unit (core.convert.FromSame
                          solana_program_error.ProgramError) residual
                      Result.ok (r9, h4)
                  | core.ops.control_flow.ControlFlow.Break residual
                    =>
                    let r8 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame
                        solana_program_error.ProgramError) residual
                    Result.ok (r8, h3)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r7 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      solana_program_error.ProgramError) residual
                  Result.ok (r7, h2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    solana_program_error.ProgramError) residual
                Result.ok (r5, h2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              Result.ok (r4, h2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame
                solana_program_error.ProgramError) residual
            Result.ok (r3, h1)
      else
        Result.ok (core.result.Result.Err
          solana_program_error.ProgramError.IncorrectProgramId, h)
    else
      Result.ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument, h)
  else
    Result.ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidArgument, h)

set_option linter.unusedSimpArgs false in
/-- The actual execute parser reaches its continuation on the exact local slice equations. -/
theorem execute_fields_continue (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v receipt target : Ref n)
    (accounts : Slice (Ref n)) (fields : Slice U8) (req : ExecuteFields)
    (first second rest data : Slice U8)
    (size : 17 ≤ fields.length)
    (cast_eq : (UScalar.cast .Usize req.count).val = req.count.val)
    (enough : req.count.val ≤ rest.length)
    (first_eq : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) fields ⟨8#usize⟩ = .ok first)
    (nonce_eq : entry.word first = .ok (.Ok req.nonce))
    (second_eq : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) fields ⟨8#usize, 16#usize⟩ = .ok second)
    (expiry_eq : entry.word second = .ok (.Ok req.expiry))
    (count_eq : Slice.index_usize fields 16#usize = .ok req.count)
    (rest_eq : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) fields ⟨17#usize⟩ = .ok rest)
    (split_eq : core.slice.Slice.split_at rest (UScalar.cast .Usize req.count) =
      .ok (req.metas, data)) :
    entry.execute (runtime w o slot (some v.idx)) l v receipt target accounts fields =
      executeParsed w o slot l v receipt target accounts
        req.nonce req.expiry req.count req.metas data := by
  have short : ¬ fields.len < 17#usize := by simpa using Nat.not_lt.mpr size
  have cap : ¬ UScalar.cast .Usize req.count > basalt_core.MAX_CPI_ACCOUNTS := by
    simpa [basalt_core.MAX_CPI_ACCOUNTS, cast_eq] using Nat.not_lt.mpr req.bounded
  have available : ¬ UScalar.cast .Usize req.count > rest.len := by
    simpa only [UScalar.lt_equiv, Slice.len_val, cast_eq] using Nat.not_lt.mpr enough
  simp only [entry.execute, short, ↓reduceIte, first_eq, nonce_eq, second_eq, expiry_eq,
    count_eq, rest_eq, Aeneas.Std.bind_ok, Bind.bind, core.result.Result.Insts.CoreOpsTry.branch,
    show core.convert.num.FromUsizeU8.from req.count = UScalar.cast .Usize req.count from rfl,
    lift, cap, available, split_eq,
    uncurry_apply_pair]
  simp only [executeParsed, lift, Aeneas.Std.bind_ok, Bind.bind,
    core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
/-- The production post-parser continuation retains every outcome under its local hash equation. -/
theorem execute_parsed_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v receipt target : Ref n) (extras : List (Ref n))
    (accounts : Slice (Ref n)) (accounts_eq : accounts.val = v :: receipt :: target :: extras)
    (fields : Bytes) (req : ExecuteFields) (parsed : readExecute fields = .ok req)
    (data : Slice U8) (data_eq : data.val = req.data)
    (bound : (v :: receipt :: target :: extras).length ≤ maxAccounts)
    (hash : ∀ (key : Addr) (header : Slice U8)
      (flags : FlagReads accounts.len req.metas.val)
      (rs : MetaReads accounts.val accounts.len req.metas.val),
      readFlags accounts.len req.metas.val = .ok flags →
      resolveMetas accounts.val accounts.len req.metas.val = .ok rs →
      entry.execute_signed (runtime w o slot (some v.idx)) l receipt key header
        accounts req.metas data = .ok
        ((match Shell.signed w (l receipt.idx) key
            (header.val ++ executeSuffix w flags rs ++ req.data) with
          | .ok valid => .Ok valid | .error e => .Err (code e)), l)) :
    outcome false (executeParsed w o slot l v receipt target accounts
      req.nonce req.expiry req.count req.metas data) =
      Except.map Executed.ledger
        (walletExecute w c o l slot v receipt target extras fields bound) := by
  have actual : accounts = Slice.from (v :: receipt :: target :: extras)
      (bound.trans (by change 64 ≤ _; scalar_tac)) := by
    apply (Slice.eq_iff _ _).mpr
    simpa only [Slice.from_val] using accounts_eq
  rw [actual] at hash ⊢
  let accounts := Slice.from (v :: receipt :: target :: extras)
    (bound.trans (by change 64 ≤ _; scalar_tac))
  have accounts_eq : accounts.val = v :: receipt :: target :: extras := by
    simp only [accounts, Slice.from_val]
  rw [Slice.from_val] at hash
  have count_eq : Usize.ofNat (v :: receipt :: target :: extras).length
      (bound.trans (by change 64 ≤ _; scalar_tac)) = accounts.len := by
    apply UScalar.eq_of_val_eq
    change _ = accounts.val.length
    rw [accounts_eq]
    rfl
  obtain ⟨u, hu, _⟩ := Basalt.uniform_total req.metas
  have hux := extracted_ok hu
  have hp := observed_ok parsed
  simp only [walletExecute, hp, hux, Bind.bind, Except.bind]
  simp only [executeParsed, hu, Aeneas.Std.bind_ok, Bind.bind, run_writable,
    run_executable, run_address, run_program,
    array_eq_result, load_result]
  cases u with
  | false => simp [check, Except.map, errorClass]
  | true =>
    simp only [check, _root_.dite_true, ↓reduceIte, Except.bind]
    by_cases hw : v.writable = true
    · simp only [hw, ↓reduceIte, _root_.dite_true, Except.bind]
      by_cases he : (l target.idx).executable = true
      · simp only [he, ↓reduceIte, _root_.dite_true, Except.bind]
        by_cases ho : w.addr target.idx = w.program
        · simp [ho, check, Except.bind, Except.map, errorClass]
        · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte,
            not_false_eq_true, dite_eq_left ho, Except.bind, Aeneas.Std.bind_ok,
            Bind.bind, load_result, ite_eq_right ho]
          cases hl : Shell.load w l v.idx with
          | error err =>
            simp [hl, ho, Except.bind, Except.map,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from]
          | ok loaded =>
            simp only [hl, uncurry_apply_pair, Aeneas.Std.bind_ok, Bind.bind,
              core.result.Result.Insts.CoreOpsTry.branch, Except.bind]
            rw [loaded_scope_result]
            obtain ⟨header, hh⟩ := Basalt.execute_header_total loaded.scope
              req.nonce req.expiry (w.addr target.idx) req.count
            have hbound : req.metas.length ≤ 61 := req.length ▸ req.bounded
            simp only [hh, extracted_ok hh, Aeneas.Std.bind_ok, Bind.bind, lift,
              run_address, loadedRecord, Except.bind, Slice.from_val]
            rw [← count_eq] at hash
            rcases signed_flags_classification
              (Usize.ofNat (v :: receipt :: target :: extras).length
                (bound.trans (by change 64 ≤ _; scalar_tac))) req.metas.val with
              ⟨flags, hflags, hall⟩ | ⟨hflags, hbad⟩
            · rw [hflags]
              simp only [Except.bind]
              obtain ⟨rs, hrs⟩ : ∃ rs : MetaReads (v :: receipt :: target :: extras)
                  (Usize.ofNat (v :: receipt :: target :: extras).length
                    (bound.trans (by change 64 ≤ _; scalar_tac))) req.metas.val,
                  resolveMetas (v :: receipt :: target :: extras)
                    (Usize.ofNat (v :: receipt :: target :: extras).length
                      (bound.trans (by change 64 ≤ _; scalar_tac))) req.metas.val =
                    .ok rs := by
                have resolved := resolve_metas_classification accounts req.metas.val
                rw [accounts_eq, ← count_eq] at resolved
                rcases resolved with ⟨rs, hrs, _⟩ | ⟨_, hbad⟩
                · exact ⟨rs, hrs⟩
                · apply False.elim
                  apply hbad
                  intro b hb
                  simpa only [count_eq, Slice.len_val] using hall b hb
              rw [observed_ok hrs]
              simp only [Except.bind]
              have hsigned := hash loaded.record.key header.to_slice flags rs hflags hrs
              rw [Array.val_to_slice] at hsigned
              simp only [hsigned, hflags, observed_ok hrs, Aeneas.Std.bind_ok,
                Bind.bind, uncurry_apply_pair, Except.bind, Array.val_to_slice]
              rcases res_cases (Shell.signed w (l receipt.idx) loaded.record.key
                  (header.val ++ executeSuffix w flags rs ++ req.data)) with
                ⟨err, hs⟩ | ⟨valid, hs⟩
              · rw [observed_error hs]
                simp only [Except.bind, Except.map]
                rw [hs]
                simp [hs, observed_error hs, Except.bind, Except.map,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.convert.FromSame.from]
              · rw [observed_ok hs]
                obtain ⟨answer, ha⟩ := Basalt.wallet_execute_total loaded.vault
                  req.nonce req.expiry slot valid
                simp only [hs, observed_ok hs, run_clock, Aeneas.Std.bind_ok, Bind.bind,
                  core.result.Result.Insts.CoreOpsTry.branch, Except.bind]
                cases answer with
                | Err reason =>
                  simp [ha, decision_error ha, core.result.Result.map_err, refuse_result,
                    P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.convert.FromSame.from, Except.bind, Except.map]
                | Ok next =>
                  simp only [ha, decision_ok ha, core.result.Result.map_err,
                    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Bind.bind,
                    Except.bind, store_result]
                  rcases res_cases (Shell.store (l v.idx).data next) with
                    ⟨err, stored⟩ | ⟨bytes, stored⟩
                  ·
                    simp [stored, Except.bind, Except.map, writeResult,
                      core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame, core.convert.FromSame.from]
                  ·
                    simp only [stored, writeResult, Except.map, Except.bind,
                      Aeneas.Std.bind_ok, Bind.bind, uncurry_apply_pair,
                      core.result.Result.Insts.CoreOpsTry.branch, run_balance,
                      observed_ok hrs]
                    let before := executeStored l v.idx bytes.val
                    let seeds := Array.make 4#usize [entry.SEED,
                      loaded.record.domain.to_slice, loaded.record.key.to_slice,
                      (Array.make 1#usize [loaded.record.bump]).to_slice]
                    have hcall : ∀ rs : MetaReads accounts.val accounts.len req.metas.val,
                        entry.call (runtime w o slot (some v.idx)) before target accounts
                          req.metas data seeds =
                        (runtime w o slot (some v.idx)).invoke before target rs.entries
                          req.metas.len data seeds := by
                      intro rs
                      exact call_resolved w o slot (some v.idx) before accounts
                        req.metas data target seeds hbound rs
                    rw [accounts_eq, ← count_eq] at hcall
                    dsimp only [before, seeds, accounts, executeStored] at hcall
                    rw [hcall rs]
                    have hinvoke : ∀ rs : MetaReads accounts.val accounts.len req.metas.val,
                        (runtime w o slot (some v.idx)).invoke before target rs.entries
                          req.metas.len data seeds = writeResult before (do
                            let invoked ← o ⟨target.idx, v.idx, loaded.record.domain,
                              loaded.record.key, loaded.record.bump, rs.entries, data.val⟩ before
                            return invoked.ledger) := by
                      intro rs
                      exact execute_invoke_result w o slot before v target accounts
                        req.metas data rs loaded.record.domain loaded.record.key loaded.record.bump
                    rw [accounts_eq, ← count_eq] at hinvoke
                    dsimp only [before, seeds, accounts, executeStored] at hinvoke
                    rw [hinvoke rs, data_eq]
                    rw [show put l v.idx { l v.idx with data := bytes.val } =
                      executeStored l v.idx bytes.val from rfl]
                    rcases res_cases (o ⟨target.idx, v.idx, loaded.record.domain,
                        loaded.record.key, loaded.record.bump, rs.entries, req.data⟩
                        (executeStored l v.idx bytes.val)) with ⟨err, invoked⟩ | ⟨out, invoked⟩
                    · rw [invoked]
                      simp [invoked, writeResult, Bind.bind, Except.bind,
                        Aeneas.Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame, core.convert.FromSame.from]
                    · rw [invoked]
                      simp only [invoked, Bind.bind, Except.bind, pure, Except.pure,
                        writeResult, Aeneas.Std.bind_ok, uncurry_apply_pair,
                        core.result.Result.Insts.CoreOpsTry.branch]
                      obtain ⟨held, hheld⟩ : ∃ held, basalt_core.held
                          (executeStored l v.idx bytes.val v.idx).lamports
                          (out.ledger v.idx).lamports = .ok held :=
                        ⟨_, Basalt.held_result _ _⟩
                      cases held with
                      | Err reason =>
                        rw [decision_error hheld]
                        simp only [Except.bind, Except.map]
                        rw [hheld]
                        simp [hheld, decision_error hheld, Except.bind,
                          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
                          refuse_result]
                      | Ok value =>
                        cases value
                        rw [decision_ok hheld]
                        simp only [Except.bind, Except.map, pure, Except.pure, Executed.ledger]
                        rw [hheld]
                        simp [hheld, decision_ok hheld, Except.bind, pure, Except.pure,
                          Executed.ledger]
            · rw [hflags]
              have invalid : ¬ ∀ k (hk : k < req.metas.length),
                  req.metas.val[k].val % 64 < accounts.len.val := by
                intro valid
                rw [count_eq] at hbad
                apply hbad
                intro b hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
                exact valid i hi
              rw [execute_signed_invalid_meta w o slot (some v.idx) l receipt
                loaded.record.key header.to_slice _ req.metas data hbound invalid]
              simp [hflags, Except.bind, Except.map, Aeneas.Std.bind_ok,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, errorClass]
      · simp [he, check, Except.bind, Except.map, errorClass]
    · simp [hw, check, Except.bind, Except.map, errorClass]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
/-- Production execute has the shell's complete ledger outcome on its full account list. -/
theorem execute_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v receipt target : Ref n) (extras : List (Ref n))
    (fields : Slice U8)
    (_distinct : ((v :: receipt :: target :: extras).map Ref.idx).Nodup)
    (bound : (v :: receipt :: target :: extras).length ≤ maxAccounts) :
    let accounts := Slice.from (v :: receipt :: target :: extras)
      (bound.trans (by change 64 ≤ _; scalar_tac))
    outcome false (entry.execute (runtime w o slot (some v.idx)) l v receipt target
      accounts fields) = Except.map Executed.ledger
        (walletExecute w c o l slot v receipt target extras fields.val bound) := by
  dsimp only
  let accounts := Slice.from (v :: receipt :: target :: extras)
    (bound.trans (by change 64 ≤ _; scalar_tac))
  rcases res_cases (readExecute fields.val) with ⟨e, parsed⟩ | ⟨req, parsed⟩
  · obtain ⟨rfl, refused⟩ := execute_parse_refusal (runtime w o slot (some v.idx))
      l v receipt target accounts fields e parsed
    dsimp only [accounts] at refused
    rw [refused]
    simp [walletExecute, observed_error parsed, Bind.bind, Except.bind,
      Except.map, errorClass]
  · obtain ⟨size, _, cast_eq, enough, first, second, rest, data,
        first_eq, nonce_eq, second_eq, expiry_eq, count_eq, rest_eq, rest_val,
        split_eq, data_eq⟩ := execute_fields_reads fields req parsed
    have available : req.count.val ≤ rest.length := by
      simpa only [Slice.length, rest_val, List.length_drop] using enough
    rw [execute_fields_continue w o slot l v receipt target accounts fields req
      first second rest data size cast_eq available first_eq nonce_eq second_eq expiry_eq
      count_eq rest_eq split_eq]
    apply execute_parsed_result w o slot l v receipt target extras accounts
      (by simp only [accounts, Slice.from_val]) fields.val req parsed data data_eq bound
    intro key header flags rs hflags hrs
    have hashed := execute_signed_resolved w o slot (some v.idx) l receipt
      key header accounts req.metas data (req.length ▸ req.bounded) flags rs hflags hrs
    rw [data_eq] at hashed
    exact hashed

/-- Three distinct outer indices satisfy the execute theorem's account premises. -/
theorem execute_outer_roles_witness :
    let roles : List (Ref 3) :=
      [⟨⟨0, by decide⟩, true, false⟩, ⟨⟨1, by decide⟩, false, false⟩,
        ⟨⟨2, by decide⟩, false, false⟩]
    (roles.map Ref.idx).Nodup ∧ roles.length ≤ maxAccounts := by decide

/-- Repeated outer indices do not satisfy the distinct-role premise. -/
theorem execute_outer_roles_negative :
    let roles : List (Ref 3) :=
      [⟨⟨0, by decide⟩, true, false⟩, ⟨⟨0, by decide⟩, false, false⟩,
        ⟨⟨2, by decide⟩, false, false⟩]
    ¬ (roles.map Ref.idx).Nodup := by decide

end
end Basalt.EntryLedger
