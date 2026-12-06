/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Authorization
import RuntimeBridge.ExecuteCall
import RuntimeBridge.ExecuteOmitted
import RuntimeBridge.ExecuteCopyBack

/-! # The translated execute handler at its external call

The public parser, metadata loops, receipt and core decisions determine the call and the exact
store schedule. A selector that returns a concrete child result determines the dispatch return.
-/

open Solanalib.Runtime Aeneas Aeneas.Std basalt_core

namespace Basalt.RuntimeBridge.ExecuteSource

/-- The SDK account count computed by the extracted handler after the dispatch bound. -/
def count {n : Nat} (refs : List (Shell.Ref n)) (small : refs.length ≤ Shell.maxAccounts) : Usize :=
  Usize.ofNat refs.length (small.trans (by change 64 ≤ _; scalar_tac))

/-- Source observations up to and including the vault encode. The second metadata loop calls the
same resolver on the same bytes. This witness contains no called ledger or permission. -/
structure Reads {n : Nat} (w : Shell.World n) (l : Shell.Ledger n) (slot : U64)
    (v r target sponsor : Shell.Ref n) (xs : List (Shell.Ref n)) (fields : Shell.Bytes)
    (bound : (v :: r :: target :: sponsor :: xs).length ≤ Shell.maxAccounts) where
  request : Shell.ExecuteFields
  parsed : Shell.readExecute fields = .ok request
  uniform : basalt_core.uniform request.metas = .ok true
  writable : v.writable = true
  other : w.addr target.idx ≠ w.program
  sponsorSigner : sponsor.signer = true
  loaded : Shell.Loaded w l v.idx
  header : Array U8 225#usize
  headerEq : execute_header loaded.scope (w.addr sponsor.idx) request.nonce request.expiry
    (w.addr target.idx) request.count = .ok header
  flags : Shell.FlagReads (count _ bound) request.metas.val
  flagsEq : Shell.readFlags (count _ bound) request.metas.val = .ok flags
  resolved : Shell.MetaReads (v :: r :: target :: sponsor :: xs) (count _ bound) request.metas.val
  resolvedEq : Shell.resolveMetas (v :: r :: target :: sponsor :: xs) (count _ bound) request.metas.val =
    .ok resolved
  signature : Bool
  signedEq : Shell.signed w (l r.idx) loaded.record.key
    (header.val ++ Shell.executeSuffix w flags resolved ++ request.data) = .ok signature
  next : Vault
  coreEq : basalt_core.execute loaded.vault request.nonce request.expiry slot signature = .ok
    (.Ok next)
  stored : Slice U8
  storedEq : encode (l v.idx).data next = .ok (true,stored)

variable {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {slot : U64} {v r t sponsor : Shell.Ref n}
  {xs : List (Shell.Ref n)} {fields : Shell.Bytes} {bound :
    (v :: r :: t :: sponsor :: xs).length ≤ Shell.maxAccounts}

/-- The exact signed target, ordered occurrences, payload and vault seeds of the request. -/
def Reads.call (q : Reads w l slot v r t sponsor xs fields bound) : Shell.Call n :=
  ⟨t.idx,v.idx,q.loaded.record.domain,q.loaded.record.key,q.loaded.record.bump,
    q.resolved.entries,q.request.data⟩

/-- Real source encode for execute has the admitted nonce and optional head/expiry stores; its
result is their bytewise action on the old allocation without any SDK growth. -/
theorem Reads.encoder (q : Reads w l slot v r t sponsor xs fields bound) (cap : Nat) :
    UpdateBytes.Admitted cap (Slh.bytes (l v.idx).data.val) (Authorization.encoder q.next) ∧
      (Authorization.encoder q.next).foldl UpdateBytes.Edit.apply (Slh.bytes (l v.idx).data.val) =
        Slh.bytes q.stored.val := Authorization.encode_edits _ _ _ _ q.storedEq

/-- Given the source reads, matching wire and ordered distinct roles within 64 accounts, the
selected child witness, its oracle equation and a successful held comparison, public dispatch,
ledger entry and the translated dispatcher all return that child’s ledger. -/
theorem returned (q : Reads w l slot v r t sponsor xs fields bound) {c : Shell.Callee n}
    (o : Shell.Oracle w c)
    (inv : Shell.Invoked w c q.call (Shell.executeStored l v.idx q.stored))
    (selected : o q.call (Shell.executeStored l v.idx q.stored) = .ok inv)
    (balance : (l v.idx).lamports.val ≤ (inv.ledger v.idx).lamports.val)
    (refs : Slice (Shell.Ref n)) (wire : Slice U8) (roles : refs.val = v :: r :: t :: sponsor :: xs)
    (tag : wire.val = 4#u8 :: fields) (fresh : (refs.val.map Shell.Ref.idx).Nodup) :
    UpdateBytes.Returned w o l inv.ledger slot refs wire := by
  apply UpdateBytes.from_dispatch
  rw [roles] at fresh ⊢
  rw [tag]
  have admitted : 0 < (v :: r :: t :: sponsor :: xs).length ∧ (v :: r :: t :: sponsor :: xs).length ≤ Shell.maxAccounts :=
    ⟨by simp,bound⟩
  have held : basalt_core.held ((Shell.executeStored l v.idx q.stored) v.idx).lamports
      (inv.ledger v.idx).lamports = .ok (.Ok ()) :=
        (Basalt.held_ok_iff ..).2 (by simpa using balance)
  have flags := q.flagsEq
  have resolved := Shell.observe_of_ok q.resolvedEq
  have signed := Shell.observe_of_ok q.signedEq
  dsimp only [count] at flags resolved signed
  dsimp only [Reads.call,count] at selected
  simp only [Shell.dispatch,Shell.run,Shell.route,Shell.check,dite_eq_left admitted,
    dite_eq_left fresh,show (4#u8).val = 4 from rfl,Shell.walletExecute,
    Shell.observe_of_ok q.parsed,Shell.extracted_ok q.uniform,_root_.dite_true,
    dite_eq_left q.writable,dite_eq_left q.other,dite_eq_left q.sponsorSigner,
      Shell.load_complete q.loaded,
    Shell.extracted_ok q.headerEq,flags,resolved,
    signed,Shell.decision_ok q.coreEq,Shell.store_ok q.storedEq,
    selected,Shell.decision_ok held,Shell.Success.ledger,Shell.Executed.ledger,
    Bind.bind,Except.bind,pure,Except.pure]


/-- Installing the same pending data on an omitted vault in both ledgers transports every
callee permission, including whole-cell framing and conservation. -/
theorem permitted_omitted_store {call : Shell.Call n} {before after : Shell.Ledger n}
    (raw : Shell.Permitted w call before after)
    (omitted : ∀ e ∈ call.entries, e.outer.idx ≠ call.vault) (bytes : Slice U8) :
    Shell.Permitted w call (Shell.executeStored before call.vault bytes)
      (Shell.executeStored after call.vault bytes) := by
  have kept := raw.untouched call.vault (by
    rintro ⟨e, mem, atVault, _⟩
    exact omitted e mem atVault)
  refine ⟨raw.privileges, raw.pda, ?_, ?_, ?_, ?_⟩
  · intro i absent
    by_cases atVault : i = call.vault
    · subst i; simp only [Shell.executeStored, Shell.put_here, kept]
    · simpa only [Shell.executeStored, Shell.put_other _ _ _ _ atVault] using raw.untouched i absent
  · intro foreign i own
    by_cases atVault : i = call.vault
    · subst i; simp only [Shell.executeStored, Shell.put_here, kept, le_refl, and_self]
    · simp only [Shell.executeStored, Shell.put_other _ _ _ _ atVault] at own ⊢
      exact raw.owned foreign i own
  · intro foreign i changed owner
    by_cases atVault : i = call.vault
    · subst i; simp only [Shell.executeStored, Shell.put_here, kept, ne_eq, not_true_eq_false]
        at changed
    · simp only [Shell.executeStored, Shell.put_other _ _ _ _ atVault] at changed owner ⊢
      exact raw.reassigned foreign i changed owner
  · simpa only [Shell.executeStored_total] using raw.conserved

/-- The caller's actual encode stores and copied return preserve the four vault fields. The
writable returned records use their in-region slots beyond the omitted vault's logical data. -/
theorem omitted_buffer (q : Reads w l slot v r t sponsor xs fields bound)
    {W : Solanalib.Runtime.World} {ctx : InvCtx} {start stored : InvState}
    {req : CpiReq} {answer : SysAns} (inv : EnrollmentTrace.Invocation W ctx stored req answer)
    (abi : ctx.abi = .v1) (cfg : ctx.cfg = .L) (coherent : IndexCoherent inv.sync.ts)
    (omitted : ∀ a ∈ inv.prep.callee.accounts, a.txIdx ≠ v.idx.val)
    (input : Represents w l inv.sync.ts) {po cap : Nat} {peer : Account} {tail : List InstrAcct}
    (head : ctx.frame.accounts = instrAcct v :: tail)
    (layoutEq : ctx.layout = layout .v1 W.prof start.ts ctx.frame)
    (pair : UpdateBytes.Pair start.buf 8 po cap (start.ts.acct v.idx.val) peer)
    {ops : List (Nat × Bytes)}
    (schedule : UpdateBytes.Ordered 8 po (Authorization.encoder q.next) ops)
    (stores : PaymentBuffer.stores ctx start ops = .ok stored)
    (region : ∀ x ∈ inv.prep.translated, x.calleeWritable = true → x.inRegion = true) :
    EnrollmentBuffer.Fields inv.resumed.buf 8
      {inv.child.acct v.idx.val with data := Slh.bytes q.stored.val} := by
  obtain ⟨sync, child, _⟩ := ExecuteTrace.omitted_record inv coherent _ omitted
  have st := payment_stores_state cfg stores
  have data : (start.ts.acct v.idx.val).data = Slh.bytes (l v.idx).data.val := by
    simpa only [sync, st] using (input.cell v.idx).data
  obtain ⟨safe, bytes⟩ := q.encoder cap
  rw [← data] at safe bytes
  have encoded := UpdateBytes.ordered_fields cfg pair schedule safe stores
  rw [bytes] at encoded
  have buf := ExecuteTrace.copy_in_buffer cfg inv.enter
  rw [child, st]
  apply ExecuteCopyBack.earlier_fields abi cfg (a := {start.ts.acct v.idx.val with
    data := Slh.bytes q.stored.val}) (ok := inv.leave)
  · simpa only [buf] using encoded.targetFields
  · change 8 + 88 + (Slh.bytes q.stored.val).length ≤ inv.sync.buf.length
    rw [buf]
    have room := encoded.room
    have fits : (Slh.bytes q.stored.val).length ≤ cap := encoded.fits
    omega
  · exact region
  · intro x mem _
    obtain ⟨_, _, _, translated⟩ := InitCpi.prepared_frame inv.prepare
    obtain ⟨a, member, idx⟩ := ExecuteTrace.translated_member translated mem
    have apart : x.t ≠ v.idx.val := fun eq => omitted a member (idx.trans eq)
    have gap := ExecuteTrace.translated_after_first translated head layoutEq mem apart
    change 8 + 88 + (start.ts.acct v.idx.val).data.length ≤ x.ser.offset + 40 at gap
    have length : q.stored.length = (l v.idx).data.length := by
      by_contra changed
      exact Bool.noConfusion (Shell.store_resize_only_authorize _ _ q.next false q.storedEq changed).1
    rw [data] at gap
    change 8 + 88 + (Slh.bytes q.stored.val).length ≤ x.ser.offset + 40
    simp only [Slh.bytes, List.length_map] at gap ⊢
    change 8 + 88 + q.stored.length ≤ x.ser.offset + 40
    rw [length]
    exact gap

/-- The supplied call relation has exactly the observed request, input and successor. -/
def observed {n : Nat} (call : Shell.Call n) (input output : Shell.Ledger n) : Shell.Callee n :=
  fun c l result => c = call ∧ l = input ∧ result = output

/-- An actual signed child omitting the vault admits a source witness on the encoded ledgers.
The exact observed relation has a selecting oracle and the held comparison succeeds. -/
theorem returned_omitted {W : Solanalib.Runtime.World} {ctx : InvCtx} {st : InvState}
    {req : CpiReq} {answer : SysAns} {child : Shell.Ledger n}
    (q : Reads w l (word64 W.sysvars.clock.slot) v r t sponsor xs fields bound)
    (inv : EnrollmentTrace.Invocation W ctx st req answer) (copied : W.prof.memConfig = .L)
    (ordinary : Ids.sysvarOwner ≠ pubkey w.program)
    (issuer : st.ts.key ctx.frame.programIdx = pubkey w.program)
    (active : st.ts.currentProgram = some (pubkey w.program)) (coherent : IndexCoherent inv.sync.ts)
    (unique : st.ts.keys.Nodup) (consistent : ctx.frame.FlagsConsistent)
    (ix : req.ix = ExecuteMetas.instruction st.ts q.call)
    (groups : req.signers = [InitCpi.vaultSeeds q.call.domain q.call.key q.call.bump])
    (derivation : w.derivePda = derivePda W.prims)
    (input : Represents w l inv.sync.ts) (output : Represents w child inv.child)
    (omitted : ∀ e ∈ q.call.entries, e.outer.idx ≠ v.idx)
    (refs : Slice (Shell.Ref n)) (wire : Slice U8) (roles : refs.val = v :: r :: t :: sponsor :: xs)
    (frame : ctx.frame.accounts = refs.val.map instrAcct)
    (wireEq : wire.val = shellBytes ctx.frame.data)
    (tag : shellBytes ctx.frame.data = 4#u8 :: fields) (fresh : (refs.val.map Shell.Ref.idx).Nodup) :
    let encoded := Shell.executeStored l v.idx q.stored
    let visible := Shell.executeStored child v.idx q.stored
    Shell.Permitted w q.call l child ∧ Shell.Permitted w q.call encoded visible ∧
      inv.resumed.ts.acct v.idx.val = st.ts.acct v.idx.val ∧
      (visible v.idx).data = q.stored ∧ (visible v.idx).lamports = (l v.idx).lamports ∧
      ∃ o : Shell.Oracle w (observed q.call encoded visible),
        UpdateBytes.Returned w o l visible (word64 W.sysvars.clock.slot) refs wire := by
  classical
  have count : st.ts.keys.length = n := by
    simpa only [(Changes.of_updateCallee inv.enter).keys] using input.keyCount
  have valid (a : InstrAcct) (mem : a ∈ ctx.frame.accounts) : a.txIdx < st.ts.keys.length := by
    rw [frame] at mem
    obtain ⟨ref, _, rfl⟩ := List.mem_map.mp mem
    exact count ▸ ref.idx.isLt
  have outer (e : Shell.CallEntry n) (mem : e ∈ q.call.entries) :
      instrAcct e.outer ∈ ctx.frame.accounts := by
    rw [frame, roles]
    exact List.mem_map_of_mem (ExecuteMetas.resolved_members q.resolved e mem)
  obtain ⟨_, positions, _, raw, _⟩ := execute_call q.call inv copied ordinary issuer active coherent
    unique valid outer consistent ix groups derivation q.loaded.derived input output
  have absent (a : InstrAcct) (mem : a ∈ inv.prep.callee.accounts) : a.txIdx ≠ v.idx.val := by
    rw [positions] at mem
    obtain ⟨requested, inRequest, rfl⟩ := List.mem_map.mp mem
    obtain ⟨e, inEntries, rfl⟩ := List.mem_map.mp inRequest
    exact fun eq => omitted e inEntries (Fin.ext eq)
  obtain ⟨sync, ret, resumed⟩ := ExecuteTrace.omitted_record inv coherent _ absent
  have kept : child v.idx = l v.idx :=
    (output.cell v.idx).unique ((ret.trans sync.symm).symm ▸ input.cell v.idx)
  let encoded := Shell.executeStored l v.idx q.stored
  let visible := Shell.executeStored child v.idx q.stored
  have perm : Shell.Permitted w q.call encoded visible :=
    permitted_omitted_store raw omitted q.stored
  have money : (visible v.idx).lamports = (l v.idx).lamports := by
    simp only [visible, Shell.executeStored_lamports, kept]
  let o : Shell.Oracle w (observed q.call encoded visible) := fun c src =>
    if h : c = q.call ∧ src = encoded then
      .ok ⟨visible, ⟨h.1, h.2, rfl⟩, by rw [h.1, h.2]; exact perm⟩
    else .error .runtime
  let chosen : Shell.Invoked w (observed q.call encoded visible) q.call encoded :=
    ⟨visible, ⟨rfl, rfl, rfl⟩, perm⟩
  have selects : o q.call encoded = .ok chosen := by simp [o, chosen]
  exact ⟨raw, perm, resumed, by simp only [Shell.executeStored, Shell.put_here],
    money, o, returned q o chosen selects (Nat.le_of_eq (congrArg UScalar.val money.symm))
      refs wire roles (wireEq.trans tag) fresh⟩

end Basalt.RuntimeBridge.ExecuteSource
