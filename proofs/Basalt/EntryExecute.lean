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

/-! # Signed invocation correspondence

The translated execute handler in `program/src/entry.rs` agrees with the account model on the
complete outcome under the ledger runtime, including refusals, the post-parser runtime helpers
and the invocation oracle's exit ledger. SBF execution is a separate boundary.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Basalt.Shell basalt
namespace Basalt.EntryLedger
section
set_option autoImplicit false
variable {n : Nat}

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
    (h : Ledger n) (vault receipt target sponsor : Ref n) (accounts : Slice (Ref n))
    (nonce expiry : U64) (count : U8) (metas data : Slice U8) := do
  let RuntimeInst := runtime w o slot (some vault.idx)
  let b ← basalt_core.uniform metas
  if b
  then
    let b1 ← RuntimeInst.writable h vault
    if b1
    then
      let a ← RuntimeInst.address h target
      let a1 ← RuntimeInst.program_id h
      let b2 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
          a1
      if b2
      then
        Result.ok (core.result.Result.Err
          solana_program_error.ProgramError.IncorrectProgramId, h)
      else
        let r2 ← entry.sponsor_signs RuntimeInst h sponsor
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r3, h1) ← entry.load RuntimeInst h vault
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 ← entry.Loaded.scope RuntimeInst val2 h1 vault
            let a2 ← RuntimeInst.address h1 sponsor
            let a3 ← RuntimeInst.address h1 target
            let header ←
              basalt_core.execute_header s2 a2 nonce expiry a3 count
            let s3 ← lift (Array.to_slice header)
            let (r4, h2) ←
              entry.execute_signed RuntimeInst h1 receipt val2.key s3
                accounts metas data
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r5 ← RuntimeInst.clock h2
              let cf5 ←
                core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r6 ←
                  basalt_core.execute val2.vault nonce expiry val4 val3
                let r7 ←
                  core.result.Result.map_err
                    P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                    r6 (entry.refuse)
                let cf6 ←
                  core.result.Result.Insts.CoreOpsTry.branch r7
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let (r8, h3) ←
                    entry.store RuntimeInst h2 vault val5
                  let cf7 ←
                    core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let before ← RuntimeInst.lamports h3 vault
                    let s4 ← lift (Array.to_slice val2.domain)
                    let s5 ← lift (Array.to_slice val2.key)
                    let s6 ← lift (Array.to_slice val2.bump)
                    let (r9, h4) ←
                      entry.call RuntimeInst h3 target accounts metas
                        data
                        (Array.make 4#usize [
                          entry.SEED, s4, s5, s6
                          ])
                    let cf8 ←
                      core.result.Result.Insts.CoreOpsTry.branch r9
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i5 ← RuntimeInst.lamports h4 vault
                      let r10 ← basalt_core.held before i5
                      let r11 ←
                        core.result.Result.map_err
                          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                          r10 (entry.refuse)
                      Result.ok (r11, h4)
                    | core.ops.control_flow.ControlFlow.Break
                      residual =>
                      let r10 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          Unit (core.convert.FromSame
                          solana_program_error.ProgramError) residual
                      Result.ok (r10, h4)
                  | core.ops.control_flow.ControlFlow.Break residual
                    =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame
                        solana_program_error.ProgramError) residual
                    Result.ok (r9, h3)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      solana_program_error.ProgramError) residual
                  Result.ok (r8, h2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    solana_program_error.ProgramError) residual
                Result.ok (r6, h2)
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
            Result.ok (r4, h1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame
              solana_program_error.ProgramError) residual
          Result.ok (r3, h)
    else
      Result.ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument, h)
  else
    Result.ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidArgument, h)

-- The extracted branches share a simp list for their Rust result and ledger equations.
set_option linter.unusedSimpArgs false in
/-- The actual execute parser reaches its continuation on the exact local slice equations. -/
theorem execute_fields_continue (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v receipt target sponsor : Ref n)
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
    entry.execute (runtime w o slot (some v.idx)) l v receipt target sponsor accounts fields =
      executeParsed w o slot l v receipt target sponsor accounts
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
-- The extracted branches share a simp list for their Rust result and ledger equations.
set_option linter.unusedSimpArgs false in
/-- Given a successful field parse, the ordered vault, receipt, target, sponsor and extras, matching
call data, at most 64 accounts and the local signed-hash equation, the continuation agrees with the
shell on the refusal class or complete successful ledger. -/
theorem execute_parsed_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v receipt target sponsor : Ref n) (extras : List (Ref n))
    (accounts : Slice (Ref n)) (accounts_eq : accounts.val = v :: receipt :: target :: sponsor :: extras)
    (fields : Bytes) (req : ExecuteFields) (parsed : readExecute fields = .ok req)
    (data : Slice U8) (data_eq : data.val = req.data)
    (bound : (v :: receipt :: target :: sponsor :: extras).length ≤ maxAccounts)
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
    outcome false (executeParsed w o slot l v receipt target sponsor accounts
      req.nonce req.expiry req.count req.metas data) =
      Except.map Executed.ledger
        (walletExecute w c o l slot v receipt target sponsor extras fields bound) := by
  have actual : accounts = Slice.from (v :: receipt :: target :: sponsor :: extras)
      (bound.trans (by change 64 ≤ _; scalar_tac)) := by
    apply (Slice.eq_iff _ _).mpr
    simpa only [Slice.from_val] using accounts_eq
  rw [actual] at hash ⊢
  let accounts := Slice.from (v :: receipt :: target :: sponsor :: extras)
    (bound.trans (by change 64 ≤ _; scalar_tac))
  have accounts_eq : accounts.val = v :: receipt :: target :: sponsor :: extras := by
    simp only [accounts, Slice.from_val]
  rw [Slice.from_val] at hash
  have count_eq : Usize.ofNat (v :: receipt :: target :: sponsor :: extras).length
      (bound.trans (by change 64 ≤ _; scalar_tac)) = accounts.len := by
    apply UScalar.eq_of_val_eq
    change _ = accounts.val.length
    rw [accounts_eq]
    rfl
  obtain ⟨u, hu, _⟩ := Basalt.uniform_total req.metas
  have hux := Shell.extracted_ok hu
  have hp := Shell.observe_of_ok parsed
  simp only [walletExecute, hp, hux, Bind.bind, Except.bind]
  simp only [executeParsed, hu, Aeneas.Std.bind_ok, Bind.bind, run_writable,
    run_address, run_program,
    Basalt.wallet_array_eq, load_result]
  cases u with
  | false => simp [check, Except.map, errorClass]
  | true =>
    simp only [check, _root_.dite_true, ↓reduceIte, Except.bind]
    by_cases hw : v.writable = true
    · simp only [hw, ↓reduceIte, _root_.dite_true, Except.bind]
      by_cases ho : w.addr target.idx = w.program
      · simp [ho, check, Except.bind, Except.map, errorClass]
      · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte,
          not_false_eq_true, dite_eq_left ho, Except.bind, Aeneas.Std.bind_ok,
          Bind.bind, ite_eq_right ho, sponsor_signs_result]
        by_cases he : sponsor.signer = true
        · simp only [he, ↓reduceIte, _root_.dite_true, Except.bind,
            Aeneas.Std.bind_ok, Bind.bind, core.result.Result.Insts.CoreOpsTry.branch,
            load_result]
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
            obtain ⟨header, hh⟩ := Basalt.execute_header_total loaded.scope (w.addr sponsor.idx)
              req.nonce req.expiry (w.addr target.idx) req.count
            have hbound : req.metas.length ≤ 61 := req.length ▸ req.bounded
            simp only [hh, Shell.extracted_ok hh, Aeneas.Std.bind_ok, Bind.bind, lift,
              run_address, loadedRecord, Except.bind, Slice.from_val]
            rw [← count_eq] at hash
            rcases signed_flags_classification
              (Usize.ofNat (v :: receipt :: target :: sponsor :: extras).length
                (bound.trans (by change 64 ≤ _; scalar_tac))) req.metas.val with
              ⟨flags, hflags, hall⟩ | ⟨hflags, hbad⟩
            · rw [hflags]
              simp only [Except.bind]
              obtain ⟨rs, hrs⟩ : ∃ rs : MetaReads (v :: receipt :: target :: sponsor :: extras)
                  (Usize.ofNat (v :: receipt :: target :: sponsor :: extras).length
                    (bound.trans (by change 64 ≤ _; scalar_tac))) req.metas.val,
                  resolveMetas (v :: receipt :: target :: sponsor :: extras)
                    (Usize.ofNat (v :: receipt :: target :: sponsor :: extras).length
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
              rw [Shell.observe_of_ok hrs]
              simp only [Except.bind]
              have hsigned := hash loaded.record.key header.to_slice flags rs hflags hrs
              rw [Array.val_to_slice] at hsigned
              simp only [hsigned, hflags, Shell.observe_of_ok hrs, Aeneas.Std.bind_ok,
                Bind.bind, uncurry_apply_pair, Except.bind, Array.val_to_slice]
              rcases Basalt.Shell.error_or_ok (Shell.signed w (l receipt.idx) loaded.record.key
                  (header.val ++ executeSuffix w flags rs ++ req.data)) with
                ⟨err, hs⟩ | ⟨valid, hs⟩
              · rw [Shell.observe_error hs]
                simp only [Except.bind, Except.map]
                rw [hs]
                simp [hs, Shell.observe_error hs, Except.bind, Except.map,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.convert.FromSame.from]
              · rw [Shell.observe_of_ok hs]
                obtain ⟨answer, ha⟩ := Basalt.wallet_execute_total loaded.vault
                  req.nonce req.expiry slot valid
                simp only [hs, Shell.observe_of_ok hs, run_clock, Aeneas.Std.bind_ok, Bind.bind,
                  core.result.Result.Insts.CoreOpsTry.branch, Except.bind]
                cases answer with
                | Err reason =>
                  simp [ha, Shell.decision_error ha, core.result.Result.map_err, refuse_result,
                    P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.convert.FromSame.from, Except.bind, Except.map]
                | Ok next =>
                  simp only [ha, Shell.decision_ok ha, core.result.Result.map_err,
                    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, Bind.bind,
                    Except.bind, store_result]
                  rcases Basalt.Shell.error_or_ok (Shell.store (l v.idx).data next) with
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
                      Shell.observe_of_ok hrs]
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
                    rcases Basalt.Shell.error_or_ok (o ⟨target.idx, v.idx, loaded.record.domain,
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
                        rw [Shell.decision_error hheld]
                        simp only [Except.bind, Except.map]
                        rw [hheld]
                        simp [hheld, Shell.decision_error hheld, Except.bind,
                          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once,
                          refuse_result]
                      | Ok value =>
                        cases value
                        rw [Shell.decision_ok hheld]
                        simp only [Except.bind, Except.map, pure, Except.pure, Executed.ledger]
                        rw [hheld]
                        simp [hheld, Shell.decision_ok hheld, Except.bind, pure, Except.pure,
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
        · simp [he, check, Except.bind, Except.map, errorClass,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from]
    · simp [hw, check, Except.bind, Except.map, errorClass]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
/-- On the ordered vault, receipt, target, sponsor and extras with pairwise-distinct indices and at
most 64 accounts, execute agrees with the shell on the refusal class or complete successful ledger.
-/
theorem execute_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (l : Ledger n) (v receipt target sponsor : Ref n) (extras : List (Ref n))
    (fields : Slice U8)
    (_distinct : ((v :: receipt :: target :: sponsor :: extras).map Ref.idx).Nodup)
    (bound : (v :: receipt :: target :: sponsor :: extras).length ≤ maxAccounts) :
    let accounts := Slice.from (v :: receipt :: target :: sponsor :: extras)
      (bound.trans (by change 64 ≤ _; scalar_tac))
    outcome false (entry.execute (runtime w o slot (some v.idx)) l v receipt target sponsor
      accounts fields) = Except.map Executed.ledger
        (walletExecute w c o l slot v receipt target sponsor extras fields.val bound) := by
  dsimp only
  let accounts := Slice.from (v :: receipt :: target :: sponsor :: extras)
    (bound.trans (by change 64 ≤ _; scalar_tac))
  rcases Basalt.Shell.error_or_ok (readExecute fields.val) with ⟨e, parsed⟩ | ⟨req, parsed⟩
  · obtain ⟨rfl, refused⟩ := execute_parse_refusal (runtime w o slot (some v.idx))
      l v receipt target sponsor accounts fields e parsed
    dsimp only [accounts] at refused
    rw [refused]
    simp [walletExecute, Shell.observe_error parsed, Bind.bind, Except.bind,
      Except.map, errorClass]
  · obtain ⟨size, _, cast_eq, enough, first, second, rest, data,
        first_eq, nonce_eq, second_eq, expiry_eq, count_eq, rest_eq, rest_val,
        split_eq, data_eq⟩ := execute_fields_reads fields req parsed
    have available : req.count.val ≤ rest.length := by
      simpa only [Slice.length, rest_val, List.length_drop] using enough
    rw [execute_fields_continue w o slot l v receipt target sponsor accounts fields req
      first second rest data size cast_eq available first_eq nonce_eq second_eq expiry_eq
      count_eq rest_eq split_eq]
    apply execute_parsed_result w o slot l v receipt target sponsor extras accounts
      (by simp only [accounts, Slice.from_val]) fields.val req parsed data data_eq bound
    intro key header flags rs hflags hrs
    have hashed := execute_signed_resolved w o slot (some v.idx) l receipt
      key header accounts req.metas data (req.length ▸ req.bounded) flags rs hflags hrs
    rw [data_eq] at hashed
    exact hashed

end
end Basalt.EntryLedger
