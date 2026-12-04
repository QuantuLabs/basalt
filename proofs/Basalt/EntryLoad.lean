/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger

/-! # Loaded vault correspondence

The translated `program/src/entry.rs::load` at source 0752b2c23156 returns the shell's
loaded record and refusal codes. Scope construction retains the same account identity.
These equalities concern the ledger runtime, independently of SBF execution.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

section
set_option autoImplicit false

variable {n : Nat}

/-- The production loaded fields retain the decoded record and live vault balance. -/
def loadedRecord {w : World n} {l : Ledger n} {a : Ref n}
    (x : Shell.Loaded w l a.idx) : entry.Loaded where
  vault := x.vault
  domain := x.record.domain
  key := x.record.key
  bump := Array.make 1#usize [x.record.bump]

/-- Production loading agrees with every shell result and preserves the ledger. -/
theorem load_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (a : Ref n) :
    entry.load (runtime w o slot first) l a =
      .ok (match Shell.load w l a.idx with
        | .ok x => (.Ok (loadedRecord x), l)
        | .error e => (.Err (code e), l)) := by
  obtain ⟨record, decoded⟩ := Basalt.decode_total (l a.idx).data
  have hx : extracted (basalt_core.decode (l a.idx).data) =
      .ok ⟨record, decoded⟩ := by
    generalize hm : basalt_core.decode (l a.idx).data = m at decoded ⊢
    cases decoded
    rfl
  by_cases owned : (l a.idx).owner = w.program
  · cases executable : (l a.idx).executable with
    | true =>
      simp [entry.load, runtime, Shell.load, check, owned, executable, code,
        Bind.bind, Except.bind]
    | false =>
      cases record with
      | none =>
        simp [entry.load, runtime, Shell.load, check, owned, executable, decoded, hx,
          code, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Bind.bind, Except.bind]
      | some r =>
        have bump_bytes : (Array.make 1#usize [r.bump]).to_slice.val = [r.bump] := by
          simp
        cases derived : w.derivePda w.program r.domain r.key r.bump with
        | none =>
          have hs : Shell.load w l a.idx = .error .seeds := by
            simp only [Shell.load, check, dite_eq_left owned, executable,
              _root_.dite_true, hx, Bind.bind, Except.bind]
            split
            · rfl
            · rename_i address hd
              rw [derived] at hd
              contradiction
          simp [entry.load, runtime, owned, executable, decoded, hs, derived, code,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            lift]
        | some address =>
          have ne_result := array_ne_result 32#usize (w.addr a.idx) address
          simp only [core.cmp.impls.PartialEqShared.ne] at ne_result
          by_cases same : w.addr a.idx = address
          · rw [same] at ne_result
            let x : Shell.Loaded w l a.idx := {
              record := r
              owned := owned
              nonExecutable := executable
              decoded := decoded
              derived := derived.trans (congrArg some same.symm)
            }
            rw [Shell.load_complete x]
            simp [entry.load, runtime, owned, executable, decoded, derived,
              core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              lift, ne_result, same, loadedRecord, Shell.Loaded.vault, x]
          · have hs : Shell.load w l a.idx = .error .seeds := by
              simp only [Shell.load, check, dite_eq_left owned, executable,
                _root_.dite_true, hx, Bind.bind, Except.bind]
              split
              · rename_i hd
                rw [derived] at hd
              · rename_i address' hd
                have he := Option.some.inj (hd.symm.trans derived)
                subst address'
                simp [same]
            simp [entry.load, runtime, owned, executable, decoded, derived, hs, code,
              core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              lift, ne_result, same]
  · simp [entry.load, runtime, Shell.load, check, owned, code, Bind.bind, Except.bind]

/-- The production scope uses the successful shell record and the same runtime identity. -/
theorem loaded_scope_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (a : Ref n)
    (x : Shell.Loaded w l a.idx) :
    entry.Loaded.scope (runtime w o slot first) (loadedRecord x) l a = .ok x.scope := by
  simp [entry.Loaded.scope, runtime, loadedRecord, Shell.Loaded.scope]

end
end Basalt.EntryLedger
