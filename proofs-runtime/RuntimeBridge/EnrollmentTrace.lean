/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentTranslation
import RuntimeBridge.EnrollmentLedger

/-! # The caller trace of initialization

A successful invoke supplies its own prepared frame, synchronized child, copy-back and reply.
The adapter supplies the ordered requests and stores. The runtime derives each translated role.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentNative
open Basalt.RuntimeBridge.EnrollmentCalls Basalt.RuntimeBridge.EnrollmentTranslation
open Basalt.RuntimeBridge.EnrollmentLedger

namespace Basalt.RuntimeBridge.EnrollmentTrace

/-- The runtime's successive stages of one accepted invoke event with its observed reply. -/
structure Invocation (W : World) (c : InvCtx) (st : InvState) (req : CpiReq) (ans : SysAns) where
  prep : CpiPrep
  sync : InvState
  child : TxState
  resumed : InvState
  lengths : List (Nat × Nat)
  prepare : cpiPrepare W.prof W.prims c st.ts req = .ok prep
  enter : updateCallee W.prof c st prep.translated = .ok sync
  inner : ProcInstr W sync.ts prep.callee (.ok child)
  leave : updateCaller W.prof c {sync with ts := child} prep.translated = .ok (resumed, lengths)
  reply : ans = cpiAnswer resumed req lengths prep.translated

/-- Every successful invoke supplies the stages and the continuation for its own reply. -/
private theorem invoked {W : World} {c : InvCtx} {st : InvState} {req : CpiReq} {ans : SysAns}
    {rest : List (Event × Reply)} {fin : Final} {out : TxState}
    (ran : Exec W (.invoke c st ((.sys (.invoke req), .sys ans) :: rest) fin (.ok out))) :
    ∃ call : Invocation W c st req ans, Exec W (.invoke c call.resumed rest fin (.ok out)) := by
  obtain ⟨prep, sync, child, resumed, lens, hp, hi, hc, hl, _, reply, tail⟩ :=
    InitCpi.cpi_execution ran
  exact ⟨⟨prep, sync, child, resumed, lens, hp, hi, hc, hl, reply⟩, tail⟩

/-- A normalized copy-ABI trace from the adapter. Loads and read-only syscalls may occur
between native calls. The final events are the writes of the enrollment block. -/
inductive Trace (W : World) (c : InvCtx) (p v : SerAcct) (sys : Nat)
    (group : List Bytes) (writes : List (Nat × Bytes)) :
    InvState → List Operation → List (Event × Reply) → Prop where
  | finish {st evs} : PaymentTrace writes evs → Trace W c p v sys group writes st [] evs
  | load {st ops evs} (addr len : Nat) (bs : Bytes) : Trace W c p v sys group writes st ops evs →
      Trace W c p v sys group writes st ops ((.load addr len, .bytes bs) :: evs)
  | query {st ops evs} (req : SysReq) (ans : SysAns)
      (read : ∀ next, sysStep W.prof W.prims W.sysvars W.epochStake c st req = .ok (ans, next) →
        next = st)
      (ordinary : ∀ r, req ≠ .invoke r)
      (tail : Trace W c p v sys group writes st ops evs) :
      Trace W c p v sys group writes st ops ((.sys req, .sys ans) :: evs)
  | call {st} {op : Operation} {ops evs} (req : CpiReq) (ans : SysAns)
      (checked : W.prof.features.pointerChecks = true)
      (payer : ∀ amount, op = .transfer amount → SuppliedInfo st req p)
      (vault : SuppliedInfo st req v)
      (args : req.ix = instruction (st.ts.key p.ia.txIdx) (st.ts.key v.ia.txIdx) op)
      (signers : req.signers = signerGroups group op)
      (tail : ∀ r : Invocation W c st req ans, Trace W c p v sys group writes r.resumed ops evs) :
      Trace W c p v sys group writes st (op :: ops) ((.sys (.invoke req), .sys ans) :: evs)

/-- The first call in a supplied nonempty normalized enrollment trace carries the account-info
premise that the vault is nonexecutable. -/
theorem vault_plain_of_nonempty {W : World} {c : InvCtx} {p v : SerAcct} {sys : Nat}
    {group : List Bytes} {writes : List (Nat × Bytes)} {st : InvState}
    {ops : List Operation} {events : List (Event × Reply)}
    (trace : Trace W c p v sys group writes st ops events) (nonempty : ops ≠ []) :
    (st.ts.acct v.ia.txIdx).executable = false := by
  revert nonempty
  induction trace with
  | finish tail => intro h; exact False.elim (h rfl)
  | load addr len bs tail ih => exact ih
  | query req ans read ordinary tail ih => exact ih
  | call req ans checked payer vault args signers tail ih =>
    intro _
    exact vault.plain

/-- A successful traced invocation reaches the final writes with its two actual native results
represented in the caller buffer at the original offsets. -/
theorem before_stores {W : World} {c : InvCtx} {p v : SerAcct} {sys : Nat} {entry st : InvState}
    {group : List Bytes} {ops : List Operation} {writes : List (Nat × Bytes)}
    {events : List (Event × Reply)}
    {fin : Final} {out : TxState} {a b : Account}
    (bounds : LayoutBounds entry p v sys) (abi : c.abi = .v1) (cfg : c.cfg = .L)
    (pSlot : serOf c p.ia.txIdx = some p) (vSlot : serOf c v.ia.txIdx = some v)
    (owned : (entry.ts.acct sys).owner = Ids.nativeLoader)
    (builtin : W.builtins Ids.systemProgram = some .system)
    (caller : Caller entry.ts c.frame p.ia.txIdx v.ia.txIdx sys)
    (signer : pdaSigners W.prims (entry.ts.key c.frame.programIdx) [group] =
      .ok [entry.ts.key v.ia.txIdx]) (issued : ∀ op ∈ ops, op.Issued)
    (trace : Trace W c p v sys group writes st ops events)
    (atCall : AtCall entry p v sys st a b) (run : Exec W (.invoke c st events fin (.ok out))) :
    ∃ assigned last, AtCall entry p v sys assigned (accounts a b ops).1 (accounts a b ops).2 ∧
      funding a b ops ∧ PaymentBuffer.stores c assigned writes = .ok last ∧
      readBack c.abi c.cfg c.frame.programIdx last.buf last.ts c.layout c.release = .ok out := by
  induction trace generalizing a b with
  | finish tail =>
    obtain ⟨last, stored, read⟩ := payment_trace_readback tail run
    exact ⟨_, last, atCall, trivial, stored, read⟩
  | load addr len bs _ ih =>
    cases run with
    | load _ tail => exact ih issued atCall tail
  | query req ans read ordinary _ ih =>
    cases run with
    | sys _ step tail =>
      rw [read _ step] at tail
      exact ih issued atCall tail
    | remainingComputeUnits _ tail => exact ih issued atCall tail
    | cpi _ _ _ _ _ => exact False.elim (ordinary _ rfl)
  | call req ans checked payer vault args signers _ ih =>
    obtain ⟨actual, continuation⟩ := invoked run
    have frame := prepared_operation (caller.of_keys atCall.keys)
      (by simpa only [TxState.key, atCall.keys] using signer) args signers actual.prepare
    have views := prepared_roles checked bounds.distinct pSlot vSlot payer vault frame
      actual.prepare
    obtain ⟨next, source⟩ := synchronized_call bounds atCall abi cfg
      (issued _ (List.mem_cons_self ..)) views actual.enter owned builtin
      (frame ▸ actual.inner) actual.leave
    obtain ⟨assigned, last, final, later, stored, read⟩ :=
      ih actual (fun op mem => issued op (List.mem_cons_of_mem _ mem)) next continuation
    exact ⟨assigned, last, final, ⟨source, later⟩, stored, read⟩

end Basalt.RuntimeBridge.EnrollmentTrace
