/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryEnvelope
import Basalt.EntryInit
import Basalt.EntryWithdraw
import Basalt.EntryAuthorize
import Basalt.EntryClaim
import Basalt.EntryExecute
import Basalt.EntryBegin
import Basalt.Link
import Basalt.ShellCases
import Basalt.ShellVerification

/-! # Production dispatch on the account ledger

The loader checks and dispatcher in `program/src/entry.rs` (source 17235294f2dd) determine
the refusal class or the complete exit ledger for every account and instruction slice.
-/

open Aeneas Aeneas.Std Basalt.Shell

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat} {w : World n} {c : Callee n} {o : Oracle w c} {l out : Ledger n}
  {slot : U64} {accounts : Slice (Ref n)} {data : Slice U8}

/-- The eight production handlers implement the ledger transitions on their dispatch domains. -/
theorem handler_results (w : World n) {c : Callee n} (o : Oracle w c) (l : Ledger n)
    (slot : U64) : HandlerResults w o l slot where
  init p v s f hpv hps hvs := initialize_result w o slot (some p.idx) l p v s f hpv hps hvs
  withdraw v r t f h := withdraw_result w o slot (some v.idx) l v r t f h
  authorize v t f := authorize_result w o slot (some v.idx) l v t f
  claim v r f h := claim_result w o slot (some v.idx) l v r f h
  execute v r t xs f bound fresh := execute_result w o slot l v r t xs f fresh bound
  beginReceipt s r f h := begin_result w o slot (some s.idx) l s r f h
  advance s r f h := advance_result w o slot (some s.idx) l s r f h
  close s r f h := close_result w o slot (some s.idx) l s r f h

/-- The production raw entry and the ledger model agree on every representable input. -/
theorem raw_eq_dispatch (w : World n) {c : Callee n} (o : Oracle w c) (l : Ledger n)
    (slot : U64) (accounts : Slice (Ref n)) (data : Slice U8) :
    raw w o l slot accounts data = Shell.dispatch w c o l slot accounts.val data.val :=
  raw_congr (handler_results w o l slot) accounts data

/-- A ledger success is precisely a normal Rust return with that complete ledger. -/
theorem outcome_success_iff (initializing : Bool)
    (r : Result (core.result.Result Unit Code × Ledger n)) (out : Ledger n) :
    outcome initializing r = .ok out ↔ r = .ok (.Ok (), out) := by
  constructor
  · intro h
    let ret (x : core.result.Result Unit Code × Ledger n) : Res (Ledger n) :=
      match x with
      | (.Ok (), l) => .ok l
      | (.Err e, _) => .error (errorClass initializing e)
    cases r with
    | ret pair =>
      rcases pair with ⟨qr, l⟩
      cases qr with
      | Ok u => cases u; rw [outcome_ok] at h; cases h; rfl
      | Err e => rw [outcome_err] at h; contradiction
    | vis e k =>
      have hx := Link.resultCases_vis e k ret (.error .runtime) (.error .runtime)
      have impossible : (.error .runtime : Res (Ledger n)) = .ok out := hx.symm.trans h
      contradiction
    | div =>
      have hx := Link.resultCases_div ret (fun _ _ => .error .runtime) (.error .runtime)
      have impossible : (.error .runtime : Res (Ledger n)) = .ok out := hx.symm.trans h
      contradiction
  · rintro rfl
    exact outcome_ok initializing out

/-- Success is exactly a normal return of the production dispatcher after the two loader checks. -/
theorem raw_returned_iff {n : Nat} (w : World n) {c : Callee n} (o : Oracle w c)
    (l out : Ledger n) (slot : U64) (refs : Slice (Ref n)) (data : Slice U8) :
    raw w o l slot refs data = .ok out ↔
      (0 < refs.length ∧ refs.length ≤ 64) ∧ (refs.val.map Ref.idx).Nodup ∧
      basalt.entry.dispatch (runtime w o slot (refs.val.head?.map Ref.idx)) l refs data =
        .ok (.Ok (), out) := by
  rw [raw_checks]
  by_cases count : 0 < refs.length ∧ refs.length ≤ 64
  · by_cases fresh : (refs.val.map Ref.idx).Nodup
    · simp [count, fresh, dispatch, outcome_success_iff]
    · simp [count, fresh]
  · simp [count]

/-- The extracted mapping returns the code for each refusal of the linked receipt verifier. -/
theorem receipt_fault_result (f : basalt_slh.receipt.Fault) (s : Slice U8) :
    ∃ e : Err, Link.receiptResult (.ok (.Err f, s)) = .error e ∧
      basalt.entry.fault f = .ok (code e) := by
  cases f with
  | State => exact ⟨.account, rfl, rfl⟩
  | Input => exact ⟨.instruction, rfl, rfl⟩
  | Signature =>
    exact ⟨.signature, rfl, by simp only [basalt.entry.fault, basalt.entry.INVALID_SIGNATURE, code]⟩

/-- Every successful production dispatch has the certificate used by the account theorems. -/
theorem raw_success
    (h : raw w o l slot accounts data = .ok out) :
    ∃ x, Shell.run w c o l slot accounts.val data.val = .ok x ∧ x.ledger = out := by
  exact Shell.dispatch_success ((raw_eq_dispatch w o l slot accounts data).symm.trans h)

/-- A successful production instruction conserves lamports across its distinct input addresses. -/
theorem raw_conservation
    (h : raw w o l slot accounts data = .ok out) :
    (∑ i ∈ (accounts.val.map Ref.idx).toFinset, (out i).lamports.val) =
      ∑ i ∈ (accounts.val.map Ref.idx).toFinset, (l i).lamports.val := by
  exact Shell.dispatch_participating_lamports_eq ((raw_eq_dispatch w o l slot accounts data).symm.trans h)

/-- On a reachable ledger, changing a vault or lending its signature identifies its authority. -/
theorem raw_authorization
    {tag : U8} {fields : Bytes} (wire : data.val = tag :: fields) (nonzero : tag.val ≠ 0)
    (history : Reachable w c l) (layout : ReceiptLayout w.crypto) (sound : ReceiptSound w.crypto)
    (h : raw w o l slot accounts data = .ok out) :
    ∃ x : Success w c l slot,
      Shell.run w c o l slot accounts.val data.val = .ok x ∧ x.ledger = out ∧
      ∀ i, OwnedVault w l i →
        ((out i).data ≠ (l i).data ∨ (out i).lamports.val < (l i).lamports.val ∨ x.lends i) →
        x.opcode = tag.val ∧ x.fieldBytes = fields ∧ x.active = some i ∧ x.authority := by
  obtain ⟨x, accepted, rfl⟩ := raw_success h
  refine ⟨x, accepted, rfl, ?_⟩
  intro i vault effect
  rw [wire] at accepted
  exact reachable_instruction_authorization history layout sound accepted nonzero i vault effect

-- The verifier takes its hash interpretation as a local instance.
set_option linter.concreteInstances false in
/-- On a reachable ledger with the linked verifier, an effective non-init instruction identifies
the active vault and the authority for its change, debit or signer privilege. -/
theorem linked_raw_authorization [Slh.HashModel] {o : Oracle (Link.linkedWorld w) c}
    {tag : U8} {fields : Bytes} (wire : data.val = tag :: fields) (nonzero : tag.val ≠ 0)
    (history : Reachable (Link.linkedWorld w) c l)
    (first : raw (Link.linkedWorld w) o l slot accounts data = .ok out) :
    ∃ x : Success (Link.linkedWorld w) c l slot,
      Shell.run (Link.linkedWorld w) c o l slot accounts.val data.val = .ok x ∧ x.ledger = out ∧
      ∀ i, OwnedVault (Link.linkedWorld w) l i →
        ((out i).data ≠ (l i).data ∨ (out i).lamports.val < (l i).lamports.val ∨ x.lends i) →
        x.opcode = tag.val ∧ x.fieldBytes = fields ∧ x.active = some i ∧ x.authority :=
  raw_authorization wire nonzero history Link.linked_receipt_layout Link.linked_receipt_sound first

/-- After a successful wallet opcode and any intervening committed trace, the active vault retains
its consumed nonce floor and the extracted entry refuses the same accounts and bytes. -/
theorem raw_replay_refused {tag : U8} {fields : Bytes} (wire : data.val = tag :: fields)
    (wallet : tag.val ∈ [1, 2, 3, 4]) (first : raw w o l slot accounts data = .ok out)
    {later : Ledger n} (between : CommittedTrace w c out later) (laterOracle : Oracle w c)
    (laterSlot : U64) :
    (∃ (x : Success w c l slot) (i : Fin n) (before : basalt_core.Record),
      Shell.run w c o l slot accounts.val data.val = .ok x ∧ x.ledger = out ∧
      x.active = some i ∧ basalt_core.decode (l i).data = .ok (some before) ∧
      VaultPersists w (l i) (later i) before.key (before.nonce.val + 1)) ∧
    ∃ e, raw w laterOracle later laterSlot accounts data = .error e := by
  obtain ⟨x, accepted, rfl⟩ := raw_success first
  have envelope := accepted
  rw [wire] at envelope
  obtain ⟨i, active⟩ := x.active_iff_wallet_opcode.mpr ((run_envelope envelope).1 ▸ wallet)
  obtain ⟨⟨before, read, persists⟩, refusal⟩ :=
    Shell.raw_replay_refused (laterOracle := laterOracle) (laterSlot := laterSlot)
      accepted active between
  exact ⟨⟨x, i, before, accepted, rfl, active, read, persists⟩,
    raw_eq_dispatch w laterOracle later laterSlot accounts data ▸ refusal⟩

open ShellPlan ShellHistory in
/-- A successful extracted authorize installs a plan whose annotated ledger history conforms to
the intended payment list or contains distinct encoded payments with the same digest. -/
theorem raw_plan_history_conforms_or_collision {fields : Bytes} (wire : data.val = 2#u8 :: fields)
    (first : raw w o l slot accounts data = .ok out) :
    ∃ (v receipt : Ref n) (a : Authorized w l slot v receipt),
      Shell.run w c o l slot accounts.val data.val = .ok (.authorize a) ∧ a.ledger = out ∧
      ∀ payments : List Pay, a.head = root a.loaded.scope w.crypto.sha256 a.expiry payments →
        ∀ {last final} (history : History w c a.loaded.scope v.idx out
          (some ⟨a.expiry, payments⟩) last final),
          (State w a.loaded.scope v.idx last final ∧ Conforms history) ∨
            (HasCollision history ∧ CollisionEvidence w c a.loaded.scope v.idx) := by
  obtain ⟨x, accepted, rfl⟩ := raw_success first
  have envelope := accepted
  rw [wire] at envelope
  have tag : x.opcode = 2 := (run_envelope envelope).1
  cases x with
  | authorize a =>
    exact ⟨_, _, a, accepted, rfl, fun payments head {_ _} history =>
      ShellHistory.plan_history_conforms_or_collision a accepted payments head history⟩
  | receipt _ a => cases kind : a.kind <;> simp [Success.opcode, kind] at tag
  | init | withdraw | claim | execute => simp [Success.opcode] at tag

private theorem execute_fits : (4#u8 :: Cases.executeFields).length ≤ Usize.max := by
  simp [Cases.executeFields, Basalt.leBytes, BitVec.toLEBytes_length]
  scalar_tac

/-- The production execute fixture passes the vault as writable and signing to the callee. -/
theorem raw_execute_witness :
    ∃ x : Executed Cases.world Cases.identityCallee Cases.planned 90#u64
        Cases.vaultRef Cases.receiptRef Cases.targetRef [] Cases.executeFields,
      raw Cases.world Cases.identityOracle Cases.planned 90#u64
        (Slice.from [Cases.vaultRef, Cases.receiptRef, Cases.targetRef]
          (by change 3 ≤ Usize.max; scalar_tac))
        (Slice.from (4#u8 :: Cases.executeFields) execute_fits) = .ok x.ledger ∧
      x.callMetas.entries = [⟨Cases.vaultRef, true, true⟩] := by
  rw [raw_eq_dispatch]
  simpa only [Slice.from_val] using Cases.execute_dispatch

/-- The same production opcode with an empty body refuses the instruction. -/
theorem raw_malformed_witness :
    raw Cases.world Cases.identityOracle Cases.planned 90#u64
      (Slice.from [Cases.vaultRef, Cases.receiptRef, Cases.targetRef]
          (by change 3 ≤ Usize.max; scalar_tac))
      (Slice.from [4#u8] (by change 1 ≤ Usize.max; scalar_tac)) = .error .instruction := by
  rw [raw_eq_dispatch]
  exact Cases.malformed_dispatch _ _

end Basalt.EntryLedger
