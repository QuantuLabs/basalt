/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Representation

/-! # Loader execution on copied account data

The stores issued by `program/src/lib.rs::close` (2d148fe1) can be separated by input
loads and SHA-256 calls. Successful Solanalib execution applies the stores in order and
runs the loader's read-back on the resulting buffer.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge

/-- Projection of an SBF run onto its ordered account stores. Loads and SHA-256 calls
retain their actual replies in the run checked by the runtime. -/
inductive StoreTrace : List (Nat × Bytes) → List (Event × Reply) → Prop where
  | done : StoreTrace [] []
  | load {ops evs} (addr len : Nat) (bs : Bytes) : StoreTrace ops evs →
      StoreTrace ops ((.load addr len, .bytes bs) :: evs)
  | hash {ops evs} (slices : List Bytes) (answer : SysAns) : StoreTrace ops evs →
      StoreTrace ops ((.sys (.hash .sha256 slices), .sys answer) :: evs)
  | store {ops evs} (addr : Nat) (bs : Bytes) : StoreTrace ops evs →
      StoreTrace ((addr, bs) :: ops) ((.store addr bs, .unit) :: evs)

/-- In an admitted execution, the loader reads the state obtained from the actual
ordered stores. Read-only operations cannot supply a different buffer to read-back. -/
theorem trace_readback {W : World} {c : InvCtx} {st : InvState} {post : TxState}
    {ops : List (Nat × Bytes)} {evs : List (Event × Reply)} {fin : Final}
    (trace : StoreTrace ops evs) (run : Exec W (.invoke c st evs fin (.ok post))) :
    ∃ last, foldE (fun state op => storeRegion c state op.1 op.2) st ops = .ok last ∧
      readBack c.abi c.cfg c.frame.programIdx last.buf last.ts c.layout c.release = .ok post := by
  induction trace generalizing st with
  | done =>
    cases run with
    | exit0 read => exact ⟨_, rfl, read⟩
  | load _ _ _ _ ih =>
    cases run with
    | load _ rest => exact ih rest
  | hash _ _ _ ih =>
    cases run with
    | sys _ step rest =>
      rw [(sysStep_hash step).1] at rest
      exact ih rest
  | store addr bytes _ ih =>
    cases run with
    | store step rest =>
      obtain ⟨last, stores, read⟩ := ih rest
      exact ⟨last, by simpa only [foldE, step] using stores, read⟩

/-- Every successful ABI-v1/L per-account read-back performs the lamport write,
data update and then owner update at the same in-range account. -/
theorem readback_account {ts out : TxState} {sc : SetterCtx} {v : BufVals} {len : Nat}
    (valid : sc.txIdx < ts.accts.length) (whole : v.data.length = v.postLen)
    (read : readBackAcct .v1 .L ts sc v len = .ok out) :
    out.acct sc.txIdx = applied (ts.acct sc.txIdx) v ∧
    out.lamportsDelta = ts.lamportsDelta + ((v.lamports : Int) - (ts.acct sc.txIdx).lamports) ∧
    ((ts.acct sc.txIdx).owner ≠ v.owner → sc.txIdx ∈ out.touched) := by
  unfold readBackAcct at read
  split at read
  · cases read
  · rename_i one first
    split at read
    · cases read
    · split at read
      · cases read
      · rename_i two second
        have v1 : sc.txIdx < one.accts.length :=
          (Changes.of_lamportStep first).length.symm ▸ valid
        have v2 : sc.txIdx < two.accts.length := (Changes.of_dataStep second).length.symm ▸ v1
        obtain ⟨lam, delta, _⟩ := lamportStep_result valid first
        obtain ⟨bytes, sameDelta, _⟩ := dataStepL_result v1 whole second
        obtain ⟨owner, lastDelta, _⟩ := ownerStep_result v2 read
        refine ⟨by rw [owner, bytes, lam]; rfl, lastDelta.trans (sameDelta.trans delta), ?_⟩
        intro different
        have changed : (two.acct sc.txIdx).owner ≠ v.owner := by
          simpa only [bytes, lam] using different
        simp only [ownerStep, changed, ite_false, setOwner, v2, ite_true] at read
        split at read
        · cases read
        · split at read
          · cases read
          · split at read
            · cases read
            · cases read
              simp [TxState.setAcct, v2]

/-- Changing only transaction metadata preserves the represented ledger. -/
theorem Represents.of_accounts {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {before after : TxState} (rep : Represents w l before) (keys : after.keys = before.keys)
    (accounts : after.accts = before.accts) : Represents w l after :=
  ⟨keys ▸ rep.keyCount, accounts ▸ rep.accountCount,
    fun i => by simpa only [TxState.key, keys] using rep.key i,
    fun i => by simpa only [TxState.acct, accounts] using rep.cell i⟩

/-- The SDK does not take a new guard in close. A fresh loader store is free.
Releasing the last shared or exclusive lease leaves the same in-place logical bytes. -/
theorem close_guard_release (ts : TxState) (store : Store) (i : Nat)
    (last : (store i).lease = .exclusive ∨ (store i).lease = .shared 1) :
    (initialStore ts i).lease = .free ∧
    stepInPlace store (.release i) = some (store.upd i {store i with lease := .free}, none) := by
  refine ⟨rfl, ?_⟩
  rcases last with h | h <;> simp [stepInPlace, StoreOp.target, leaseStep, h, Lease.release]

/-- Releasing one of two shared guards leaves the other guard active. -/
theorem Fixtures.shared_guard_witness : Lease.release (.shared 2) = some (.shared 1) := rfl

/-- Every successful instruction has an admitted frame, program body and accepted pop. -/
theorem instruction_body {W : World} {ts out : TxState} {f : Frame}
    (ran : ProcInstr W ts f (.ok out)) :
    ∃ pushed body, push W.prof ts f = .ok pushed ∧
      RunProgram W (resetReturnData pushed) f (.ok body) ∧ pop body = .ok out := by
  generalize eq : (Except.ok out : Except InstrError TxState) = res at ran
  cases ran with
  | pushFail => cases eq
  | @run _ pushed _ res hp body =>
    cases res with
    | error e => cases eq
    | ok b => exact ⟨pushed, b, hp, body, rfl⟩

/-- Actual loader selection and a successful SBF call provide an admitted run of that code. -/
theorem sbf_run {W : World} {ts body : TxState} {f : Frame} {code : Program}
    (selected : dispatch W ts f = .sbf .v1 code) (ran : RunProgram W ts f (.ok body)) :
    ∃ run, code (entryOf W .v1 ts f) run ∧
      Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
        run.steps run.final (.ok body)) := by
  cases ran with
  | sbf loader _ emitted exec =>
    rw [selected] at loader
    cases loader
    exact ⟨_, emitted, exec⟩
  | system loader _ | systemNonce loader _ _ | unmodelled loader _ _
  | computeBudget loader | loaderV3 loader _ _ => rw [selected] at loader; cases loader

end Basalt.RuntimeBridge
