/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentReadBack
import RuntimeBridge.EnrollmentTrace

/-! # Runtime and extracted entry correspondence for initialization

A successful ABI-v1 invocation of the initializer funds, allocates and assigns the vault,
writes its enrollment fields and passes loader read-back and pop. The account model,
translated Rust entry and transaction table then agree on the complete application ledger.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentCalls
open Basalt.RuntimeBridge.EnrollmentTrace Basalt.RuntimeBridge.EnrollmentLedger
open Basalt.RuntimeBridge.EnrollmentReadBack Basalt.RuntimeBridge.EnrollmentTranslation

namespace Basalt.RuntimeBridge

variable {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {p v sys : Shell.Ref n}

/-- An extracted slice's logical byte count fits the runtime's 64-bit length field. -/
private theorem data_width {a : Account} {cell : Shell.Cell} (rep : CellRep cell a) :
    a.data.length < 256^8 := by
  have bound : cell.data.length ≤ Usize.max := by simp
  rw [rep.data]
  simp only [Slh.bytes, List.length_map]
  apply Nat.lt_of_le_of_lt bound
  rw [Usize.max, Usize.numBits, UScalarTy.numBits]
  rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> decide

/-- The SDK event contract for the copied ABI. Requests select their actual translated infos,
and the five data stores are surrounded only by optional writes to the vault borrow marker. -/
def EnrollmentEvents (W : World) (ts : TxState) (f : Frame) (p v sys : InstrAcct)
    (domain key : Shell.Addr) (bump : U8) (amount : U64) (owner : Pubkey)
    (steps : List (Event × Reply)) : Prop :=
  let ps := PaymentBuffer.recordAt W.prof ts f 0 p
  let vs := PaymentBuffer.recordAt W.prof ts f 1 v
  ∃ pre post, Guards vs pre ∧ Guards vs post ∧
    Trace W (invCtxOf W .v1 ts f) ps vs sys.txIdx (InitCpi.vaultSeeds domain key bump)
      (pre ++ (chunks (vs.offset + 88) (enrollment domain key bump) ++ post))
      (invStateOf W .v1 ts f) (programCalls amount owner) steps

/-- Complete runtime records of the two enrollment roles, including the fields preserved from
entry and the byte representation of the extracted source writes. -/
structure EnrollmentRecords (before after : TxState) (p v : Nat) (program : Pubkey)
    (domain key : Shell.Addr) (bump : U8) (amount : U64) : Prop where
  payer : after.acct p = {before.acct p with lamports := (before.acct p).lamports - amount.val}
  vault : after.acct v = {before.acct v with
    owner := program, lamports := (before.acct v).lamports + amount.val
    data := Slh.bytes (Shell.initialData domain key bump).val}

/-- Before pop, the loader has installed the payer and vault records of the public initializer. -/
theorem initialize_readback {W : World} {ts out : TxState} {f : Frame} {run : Run}
    {fields : Shell.Bytes} {domain key : Shell.Addr} {bump : U8} {amount : U64}
    (reads : Reads w l p v sys fields domain key bump amount) (canonical : Shell.Canonical w)
    (unique : ts.keys.Nodup) (program : ts.key f.programIdx = pubkey w.program)
    (find : w.findPda = findPda W.prims)
    (rep : Represents w l ts) (refs : f.accounts = [instrAcct p, instrAcct v, instrAcct sys])
    (ordinaryP : ¬ IsIxSysvar ts.keys p.idx.val) (ordinaryV : ¬ IsIxSysvar ts.keys v.idx.val)
    (copied : W.prof.memConfig = .L) (owned : (ts.acct sys.idx.val).owner = Ids.nativeLoader)
    (builtin : W.builtins Ids.systemProgram = some .system)
    (events : EnrollmentEvents W ts f (instrAcct p) (instrAcct v) (instrAcct sys)
      domain key bump amount (pubkey w.program) run.steps)
    (exec : Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
      run.steps run.final (.ok out))) :
    ∃ x : Shell.Initialized w l p v sys, Shell.initialize w l p v sys fields = .ok x ∧
      CellRep x.payerCell (out.acct p.idx.val) ∧ CellRep x.vaultCell (out.acct v.idx.val) ∧
      EnrollmentRecords ts out p.idx.val v.idx.val (pubkey w.program) domain key bump amount ∧
      out.acct sys.idx.val = ts.acct sys.idx.val := by
  let entry := invStateOf W .v1 ts f
  let ps := PaymentBuffer.recordAt W.prof ts f 0 (instrAcct p)
  let vs := PaymentBuffer.recordAt W.prof ts f 1 (instrAcct v)
  let ss := PaymentBuffer.recordAt W.prof ts f 2 (instrAcct sys)
  let a := ts.acct p.idx.val
  let b := ts.acct v.idx.val
  have rp := rep.cell p.idx
  have rv := rep.cell v.idx
  have fresh : (f.accounts.map InstrAcct.txIdx).Nodup := by
    have mapped := (List.nodup_map_iff Fin.val_injective).mpr reads.distinct
    simpa [refs, instrAcct] using mapped
  have sysKey : ts.key sys.idx.val = Ids.systemProgram := by
    rw [rep.key, reads.system, system_pubkey]
  have zero : b.data.length = 0 := by
    simpa only [b, rv.data, Slh.bytes, List.length_map, Slice.length] using reads.empty.2
  have hp : p.idx.val < ts.accts.length := rep.accountCount ▸ p.idx.isLt
  have hv : v.idx.val < ts.accts.length := rep.accountCount ▸ v.idx.isLt
  obtain ⟨bounds, images⟩ := entry_images W ts f (instrAcct p) (instrAcct v) (instrAcct sys)
    refs fresh hp hv ordinaryP ordinaryV sysKey zero (data_width rp)
    (rp.balance ▸ (l p.idx).lamports.bv.isLt) (rv.balance ▸ (l v.idx).lamports.bv.isLt)
  have layout : layout .v1 W.prof ts f = [ps, vs, ss] :=
    PaymentBuffer.layout_three W.prof ts f _ _ _ refs fresh
  have pSlot : serOf (invCtxOf W .v1 ts f) ps.ia.txIdx = some ps := by
    simp [serOf, invCtxOf, layout, ps, vs, ss, PaymentBuffer.recordAt, instrAcct]
  have vSlot : serOf (invCtxOf W .v1 ts f) vs.ia.txIdx = some vs := by
    have apart : p.idx.val ≠ v.idx.val := bounds.distinct
    simp [serOf, invCtxOf, layout, ps, vs, ss, PaymentBuffer.recordAt, instrAcct, apart]
  have pair : p.idx ≠ v.idx ∧ p.idx ≠ sys.idx ∧ v.idx ≠ sys.idx := by
    simpa [and_assoc] using reads.distinct
  have different (r : Shell.Ref n) (apart : r.idx ≠ sys.idx) :
      ts.key r.idx.val ≠ Ids.systemProgram := by
    intro eq
    apply apart
    apply w.distinct
    have mapped := (rep.key r.idx).symm.trans (eq.trans sysKey.symm) |>.trans (rep.key sys.idx)
    simpa only [address_pubkey] using congrArg address mapped
  have caller := caller_of_frame unique (rep.keyCount ▸ p.idx.isLt) (rep.keyCount ▸ v.idx.isLt)
    refs (fun eq => pair.1 (Fin.ext eq)) reads.signer reads.flags
    (different p pair.2.1) (different v pair.2.2) sysKey
  have signer : pdaSigners W.prims (ts.key f.programIdx) [InitCpi.vaultSeeds domain key bump] =
      .ok [ts.key v.idx.val] := by
    rw [program, rep.key]; exact InitCpi.canonical_signer (find ▸ reads.found)
  obtain ⟨pre, post, acquire, release, ordered⟩ := events
  have nativeVault := vault_plain_of_nonempty ordered
    (program_calls_nonempty amount (pubkey w.program))
  obtain ⟨assigned, last, before, funds, stored, read⟩ :=
    before_stores bounds rfl copied pSlot vSlot owned builtin caller signer
      (program_calls_issued amount (pubkey w.program)) ordered images exec
  rw [program_accounts] at before
  let pa := {a with lamports := a.lamports - amount.val}
  let va := {b with
    owner := pubkey w.program, lamports := b.lamports + amount.val, data := List.replicate 81 0}
  change AtCall entry ps vs sys.idx.val assigned pa va at before
  obtain ⟨pf, vf, table, finalTail⟩ :=
    final_records domain key bump copied bounds before (by simp [va]) acquire release stored
  let record := {va with data := Slh.bytes (Shell.initialData domain key bump).val}
  have payerVals := pf.loader before.payerBalance (before.payerLen ▸ bounds.payerWidth)
  have loop : record.data.length = 81 := by
    simpa [record, Slh.bytes, Slice.length] using Shell.initialData_length domain key bump
  have vaultVals := vf.loader before.vaultBalance (show record.data.length < 256^8 by omega)
  change readBack .v1 W.prof.memConfig f.programIdx last.buf last.ts
    (Solanalib.Runtime.layout .v1 W.prof ts f) W.prof.release = .ok out at read
  rw [copied] at read
  have count : last.ts.accts.length = ts.accts.length := table ▸ before.count
  have atP := selected_record (s := ps) (a := instrAcct p) (layout_nonDupDistinct ..)
    (count ▸ hp) (by rw [layout]; simp) rfl (by rw [payerVals]) read
  have atV := selected_record (s := vs) (a := instrAcct v) (layout_nonDupDistinct ..)
    (count ▸ hv) (by rw [layout]; simp) rfl (by rw [vaultVals]) read
  have payAt : assigned.ts.acct (instrAcct p).txIdx = pa := before.payer
  have vaultAt : assigned.ts.acct (instrAcct v).txIdx = va := before.vault
  rw [payerVals, table, payAt] at atP
  rw [vaultVals, table, vaultAt] at atV
  change out.acct p.idx.val = pa at atP
  change out.acct v.idx.val = record at atV
  have recs := PaymentBuffer.records_three W.prof ts f (instrAcct p) (instrAcct v)
    (instrAcct sys) refs fresh
  have reserve : 81 ≤ MAX_PERMITTED_DATA_INCREASE := by decide
  have sysAfter : vs.offset + 88 + 81 ≤ ss.offset + 40 := by
    change recordOffset .v1 W.prof ts f 1 + 88 + 81 ≤
      recordOffset .v1 W.prof ts f 2 + 40
    simp only [recordOffset, prefixLen, recs, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotRecord, length_recordV1]
    omega
  have initialSys := serialized_fields W.prof ts f 2 (instrAcct sys)
    (by simp [records_length, refs])
    (by simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero])
  change ∀ o n, vs.offset + 88 + 81 ≤ o →
    slice last.buf o n = slice assigned.buf o n at finalTail
  have sysFields : Fields last.buf ss.offset (ts.acct sys.idx.val) := by
    constructor
    · rw [finalTail _ _ (by omega), before.tailFields _ _ (by omega)]
      exact initialSys.owner
    · rw [finalTail _ _ (by omega), before.tailFields _ _ (by omega)]
      exact initialSys.lamports
    · rw [finalTail _ _ (by omega), before.tailFields _ _ (by omega)]
      exact initialSys.length
    · rw [finalTail _ _ (by omega), before.tailFields _ _ (by omega)]
      exact initialSys.data
  have rs := rep.cell sys.idx
  have sysVals := sysFields.loader (s := ss) (rs.balance ▸ (l sys.idx).lamports.bv.isLt)
    (data_width rs)
  have atS := selected_record (s := ss) (a := instrAcct sys) (layout_nonDupDistinct ..)
    (count ▸ (rep.accountCount ▸ sys.idx.isLt)) (by rw [layout]; simp) rfl
    (by rw [sysVals]) read
  rw [sysVals, table] at atS
  simp only [instrAcct] at atS
  rw [before.systemCell] at atS
  change out.acct sys.idx.val = ts.acct sys.idx.val at atS
  obtain ⟨x, accepted, ep, ev⟩ := initialized reads canonical rp rv funds nativeVault
  exact ⟨x, accepted, atP ▸ ep, atV ▸ ev, ⟨atP, atV⟩, atS⟩

/-- The selected SBF code issues initialization's normalized adapter events on successful runs. -/
def EmitsInitialization (W : World) (before : TxState) (f : Frame) (p v sys : InstrAcct)
    (domain key : Shell.Addr) (bump : U8) (amount : U64) (owner : Pubkey) : Prop :=
  ∀ pushed, push W.prof before f = .ok pushed →
    ∃ code, dispatch W (resetReturnData pushed) f = .sbf .v1 code ∧
      ∀ run body, code (entryOf W .v1 (resetReturnData pushed) f) run →
        Exec W (.invoke (invCtxOf W .v1 (resetReturnData pushed) f)
          (invStateOf W .v1 (resetReturnData pushed) f) run.steps run.final (.ok body)) →
        EnrollmentEvents W (resetReturnData pushed) f p v sys domain key bump amount owner run.steps

/-- A successful opcode-zero instruction returns the same complete ledger through public dispatch,
the extracted raw entry and the post-pop runtime table under the copied adapter contract. -/
theorem initialize_proc_instruction {W : World} {before after : TxState} {f : Frame}
    (unique : before.keys.Nodup) (program : before.key f.programIdx ≠ Ids.systemProgram)
    {l : Shell.Ledger before.keys.length} (p v sys : Shell.Ref before.keys.length)
    (refs : Slice (Shell.Ref before.keys.length)) (wire : Slice U8)
    (refsEq : refs.val = [p, v, sys]) (dataEq : wire.val = shellBytes f.data)
    (frame : f.accounts = [instrAcct p, instrAcct v, instrAcct sys])
    {fields : Shell.Bytes} {domain key : Shell.Addr} {bump : U8} {amount : U64}
    (tag : shellBytes f.data = 0#u8 :: fields)
    (reads : Reads (shellWorld W before.keys unique (before.key f.programIdx) program)
      l p v sys fields domain key bump amount)
    (rep : Represents (shellWorld W before.keys unique (before.key f.programIdx) program) l
      (instructionEntry before))
    (ordinaryP : ¬ IsIxSysvar before.keys p.idx.val)
    (ordinaryV : ¬ IsIxSysvar before.keys v.idx.val)
    (copied : W.prof.memConfig = .L)
    (owned : ((instructionEntry before).acct sys.idx.val).owner = Ids.nativeLoader)
    (builtin : W.builtins Ids.systemProgram = some .system)
    (adapter : EmitsInitialization W before f (instrAcct p) (instrAcct v) (instrAcct sys)
      domain key bump amount (before.key f.programIdx))
    (ran : ProcInstr W before f (.ok after))
    (callee : Shell.Callee before.keys.length)
    (oracle : Shell.Oracle
      (shellWorld W before.keys unique (before.key f.programIdx) program) callee) :
    let w := shellWorld W before.keys unique (before.key f.programIdx) program
    let slot := word64 W.sysvars.clock.slot
    ∃ x : Shell.Initialized w l p v sys, Shell.initialize w l p v sys fields = .ok x ∧
      Shell.dispatch w callee oracle l slot refs.val wire.val = .ok x.ledger ∧
      EntryLedger.raw w oracle l slot refs wire = .ok x.ledger ∧
      basalt.entry.dispatch (EntryLedger.runtime w oracle slot (refs.val.head?.map Shell.Ref.idx))
        l refs wire = .ok (.Ok (), x.ledger) ∧ Represents w x.ledger after ∧
      EnrollmentRecords (instructionEntry before) after p.idx.val v.idx.val (before.key f.programIdx)
        domain key bump amount ∧
      ∀ i, i ≠ p.idx.val → i ≠ v.idx.val →
        after.acct i = (instructionEntry before).acct i := by
  let w := shellWorld W before.keys unique (before.key f.programIdx) program
  let slot := word64 W.sysvars.clock.slot
  change Reads w l p v sys fields domain key bump amount at reads
  change Represents w l (instructionEntry before) at rep
  obtain ⟨written, runEntry⟩ := instruction_entry ran
  obtain ⟨pushed, body, pushOk, called, popped⟩ := instruction_body runEntry
  obtain ⟨code, selected, runs⟩ :=
    adapter pushed (by simpa only [push_instructionEntry] using pushOk)
  obtain ⟨run, admitted, walked⟩ := sbf_run selected called
  have events := runs run body admitted walked
  have keys : (resetReturnData pushed).keys = before.keys := (push_spec pushOk).1.keys
  have accts : (resetReturnData pushed).accts = (instructionEntry before).accts := by
    change pushed.accts = (instructionEntry before).accts
    exact push_accounts_of_coherent pushOk (writeIxSysvarIndex_coherent written)
  have owner : pubkey w.program = before.key f.programIdx := pubkey_address _
  have pid : (resetReturnData pushed).key f.programIdx = pubkey w.program := by
    simpa only [TxState.key, keys] using owner.symm
  have canonical : Shell.Canonical w :=
    world_canonical W before.keys unique (before.key f.programIdx) program
  obtain ⟨x, started, payer, vault, records, systemRecord⟩ := initialize_readback
    (ts := resetReturnData pushed) reads canonical (by rwa [keys]) pid rfl
    (rep.of_accounts keys accts) frame (by rwa [keys]) (by rwa [keys]) copied
    (by simpa only [TxState.acct, accts] using owned) builtin (by rwa [owner]) walked
  have dispatch : Shell.dispatch w callee oracle l slot refs.val wire.val = .ok x.ledger := by
    rw [refsEq, dataEq, tag]; exact dispatch_initialized callee oracle slot reads.distinct started
  have k := runEntry.frame after rfl
  have popAccts := (pop_spec popped).2.1
  have raw := (EntryLedger.raw_eq_dispatch w oracle l slot refs wire).trans dispatch
  have returned := (EntryLedger.raw_returned_iff w oracle l x.ledger slot refs wire).mp raw
  have kept (i : Nat) (apartP : i ≠ p.idx.val) (apartV : i ≠ v.idx.val) :
      after.acct i = (instructionEntry before).acct i := by
    by_cases atSystem : i = sys.idx.val
    · subst i
      simpa only [TxState.acct, popAccts, accts] using systemRecord
    apply runEntry.readonly_account (writeIxSysvarIndex_coherent written)
    rintro ⟨ia, member, eq, writable⟩
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact apartP eq.symm
    · exact apartV eq.symm
    · exact atSystem eq.symm
  refine ⟨x, started, dispatch, raw, returned.2.2,
    ⟨k.keys ▸ rep.keyCount, k.length ▸ rep.accountCount, ?_, ?_⟩, ⟨?_, ?_⟩, kept⟩
  · intro i
    change after.key i.val = pubkey (w.addr i)
    simpa only [TxState.key, k.keys] using rep.key i
  · intro i
    by_cases atV : i = v.idx
    · subst i
      rw [x.vault_effect]; simpa only [TxState.acct, popAccts] using vault
    by_cases atP : i = p.idx
    · subst i
      rw [x.payer_effect atV]; simpa only [TxState.acct, popAccts] using payer
    rw [x.frame i atP atV, kept i.val (fun h => atP (Fin.ext h)) (fun h => atV (Fin.ext h))]
    exact rep.cell i
  · simpa only [TxState.acct, popAccts, accts] using records.payer
  · simpa only [TxState.acct, popAccts, accts, owner] using records.vault

/-- On an index-coherent input the instruction entry is the raw account table. -/
theorem initialize_proc_instruction_of_coherent {W : World} {before after : TxState} {f : Frame}
    (unique : before.keys.Nodup) (program : before.key f.programIdx ≠ Ids.systemProgram)
    {l : Shell.Ledger before.keys.length} (p v sys : Shell.Ref before.keys.length)
    (refs : Slice (Shell.Ref before.keys.length)) (wire : Slice U8)
    (refsEq : refs.val = [p, v, sys]) (dataEq : wire.val = shellBytes f.data)
    (frame : f.accounts = [instrAcct p, instrAcct v, instrAcct sys])
    {fields : Shell.Bytes} {domain key : Shell.Addr} {bump : U8} {amount : U64}
    (tag : shellBytes f.data = 0#u8 :: fields)
    (reads : Reads (shellWorld W before.keys unique (before.key f.programIdx) program)
      l p v sys fields domain key bump amount)
    (rep : Represents (shellWorld W before.keys unique (before.key f.programIdx) program) l before)
    (ordinaryP : ¬ IsIxSysvar before.keys p.idx.val)
    (ordinaryV : ¬ IsIxSysvar before.keys v.idx.val)
    (coherent : IndexCoherent before) (copied : W.prof.memConfig = .L)
    (owned : (before.acct sys.idx.val).owner = Ids.nativeLoader)
    (builtin : W.builtins Ids.systemProgram = some .system)
    (adapter : EmitsInitialization W before f (instrAcct p) (instrAcct v) (instrAcct sys)
      domain key bump amount (before.key f.programIdx))
    (ran : ProcInstr W before f (.ok after))
    (callee : Shell.Callee before.keys.length)
    (oracle : Shell.Oracle
      (shellWorld W before.keys unique (before.key f.programIdx) program) callee) :
    let w := shellWorld W before.keys unique (before.key f.programIdx) program
    let slot := word64 W.sysvars.clock.slot
    ∃ x : Shell.Initialized w l p v sys, Shell.initialize w l p v sys fields = .ok x ∧
      Shell.dispatch w callee oracle l slot refs.val wire.val = .ok x.ledger ∧
      EntryLedger.raw w oracle l slot refs wire = .ok x.ledger ∧
      basalt.entry.dispatch (EntryLedger.runtime w oracle slot (refs.val.head?.map Shell.Ref.idx))
        l refs wire = .ok (.Ok (), x.ledger) ∧ Represents w x.ledger after ∧
      EnrollmentRecords before after p.idx.val v.idx.val (before.key f.programIdx)
        domain key bump amount ∧
      ∀ i, i ≠ p.idx.val → i ≠ v.idx.val → after.acct i = before.acct i := by
  have same := instructionEntry_of_write coherent
  simpa only [same] using initialize_proc_instruction unique program p v sys refs wire
    refsEq dataEq frame tag reads
    (by rwa [same]) ordinaryP ordinaryV copied (by rwa [same]) builtin adapter ran callee oracle

end Basalt.RuntimeBridge
