/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.PaymentEntry
import RuntimeBridge.PaymentBank
import RuntimeBridge.PaymentReadBack
import RuntimeBridge.PaymentTrace

/-! # Payment instruction runtime correspondence

Connects checked withdrawal and claim observations to paid balances and encoded vault bytes.
Relates ABI-v1 writes and loader authority checks to complete instruction execution under the
stated runtime premises.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge

variable {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {slot : U64}
  {v r : Shell.Ref n} {t : Option (Shell.Ref n)} {payload : Shell.Bytes}
  {paid : basalt_core.Paid} {data : Slice U8}

/-- A payment action is a successful parsed withdrawal with a receipt or claim without one, carrying
the exact instruction bytes, paid result, and encoded vault bytes. -/
inductive PaymentAction (w : Shell.World n) (l : Shell.Ledger n) (slot : U64)
    (v r : Shell.Ref n) : Option (Shell.Ref n) → Shell.Bytes → basalt_core.Paid → Slice U8 → Prop
  | withdraw (receipt : Shell.Ref n) (x : Shell.Withdrawn w l slot v r receipt) :
      PaymentAction w l slot v r (some receipt) (1#u8 :: x.fields) x.paid x.data
  | claim (x : Shell.Claimed w l slot v r) :
      PaymentAction w l slot v r none (3#u8 :: x.fields) x.paid x.data

private theorem payment_dispatch (act : PaymentAction w l slot v r t payload paid data)
    (distinct : ((v :: r :: t.toList).map Shell.Ref.idx).Nodup)
    (c : Shell.Callee n) (o : Shell.Oracle w c) :
    Shell.dispatch w c o l slot (v :: r :: t.toList) payload =
      .ok (Shell.paymentLedger l v r paid data) := by
  cases act with
  | withdraw _ x => exact withdraw_dispatch c o x distinct
  | claim x => exact claim_dispatch c o x distinct

private theorem payment_length (act : PaymentAction w l slot v r t payload paid data) :
    data.length = (l v.idx).data.length := by
  by_contra changed
  have wrong {b : Slice U8} {vault : basalt_core.Vault}
      (ok : basalt_core.encode (l v.idx).data vault = .ok (true, b))
      (different : b.length ≠ (l v.idx).data.length) :=
    (Shell.store_resize_only_authorize _ _ _ false ok different).1
  cases act with
  | withdraw _ x => cases wrong x.encode_eq changed
  | claim x => cases wrong x.encode_eq changed

private theorem payment_rent (act : PaymentAction w l slot v r t payload paid data)
    {p : Profile} {ts : TxState} (distinct : v.idx ≠ r.idx)
    (rep : Represents w (Shell.paymentLedger l v r paid data) ts)
    (price : w.rent = fun len => word64 (p.rent.minBalance len))
    (fits : p.rent.minBalance (ts.acct v.idx.val).data.length < U64_LIMIT) :
    0 < (ts.acct v.idx.val).lamports ∧
      p.rent.minBalance (ts.acct v.idx.val).data.length ≤ (ts.acct v.idx.val).lamports := by
  cases act with
  | withdraw _ x => exact withdraw_exit_rent x distinct rep price fits
  | claim x => exact claim_exit_rent x distinct rep price fits

/-- Payment writes specify ABI v1 encoding before ordered vault and recipient balance stores, with
prefix writes disjoint from the vault's owner, balance and length fields and the recipient's and
optional receipt's owner, balance, length and data fields. -/
structure PaymentWrites (W : World) (ts : TxState) (f : Frame) (v r : Shell.Ref n)
    (t : Option (Shell.Ref n)) (paid : basalt_core.Paid) (data : Slice U8)
    (steps : List (Event × Reply)) where
  /-- All program stores preceding the two final balance assignments. -/
  prefixOps : List (Nat × Bytes)
  /-- The vault header is unchanged during encoding. -/
  header : PaymentBuffer.Disjoint prefixOps (recordOffset .v1 W.prof ts f 0 + 40) 48
  /-- The encode and guards leave the recipient's owner through data untouched. -/
  recipient : PaymentBuffer.Disjoint prefixOps (recordOffset .v1 W.prof ts f 1 + 40)
    (48 + (ts.acct r.idx.val).data.length)
  /-- A withdrawal may use the receipt's guard byte outside its owner through data. -/
  receipt : ∀ a, t = some a → PaymentBuffer.Disjoint prefixOps
    (recordOffset .v1 W.prof ts f 2 + 40) (48 + (ts.acct a.idx.val).data.length)
  /-- The source encoder supplies the vault logical bytes before the two balance writes. -/
  encode : ∀ mid, PaymentBuffer.stores (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
    prefixOps = .ok mid → slice mid.buf (recordOffset .v1 W.prof ts f 0 + 88)
      (ts.acct v.idx.val).data.length = Slh.bytes data.val
  /-- Relative offsets here are the ABI balance fields of the first and second record. -/
  trace : PaymentTrace (prefixOps ++ [
    (recordOffset .v1 W.prof ts f 0 + 72, u64le paid.vault.lamports.val),
    (recordOffset .v1 W.prof ts f 1 + 72, u64le paid.recipient_lamports.val)]) steps

/-- Successful consecutive store lists meet at the state left by the first list. -/
theorem stores_append {c : InvCtx} {st out : InvState} {xs ys : List (Nat × Bytes)}
    (run : PaymentBuffer.stores c st (xs ++ ys) = .ok out) :
    ∃ mid, PaymentBuffer.stores c st xs = .ok mid ∧ PaymentBuffer.stores c mid ys = .ok out := by
  induction xs generalizing st with
  | nil => exact ⟨st, rfl, run⟩
  | cons op xs ih =>
    simp only [List.cons_append, PaymentBuffer.stores, foldE] at run
    split at run
    · cases run
    · rename_i next step
      obtain ⟨mid, a, b⟩ := ih run
      exact ⟨mid, by simpa only [PaymentBuffer.stores, foldE, step] using a, b⟩

private theorem frame_indices {ts : TxState} {f : Frame}
    (refs : f.accounts = (v :: r :: t.toList).map instrAcct) (rep : Represents w l ts) :
    ∀ a ∈ f.accounts, a.txIdx < ts.accts.length ∧
      (ts.acct a.txIdx).lamports < 256^8 ∧ (ts.acct a.txIdx).data.length < 256^8 := by
  intro a ha
  rw [refs] at ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  have h := rep.cell b.idx
  change b.idx.val < ts.accts.length ∧ (ts.acct b.idx.val).lamports < 256^8 ∧
    (ts.acct b.idx.val).data.length < 256^8
  have bound : (l b.idx).data.length ≤ Usize.max := by simp
  rw [rep.accountCount, h.balance, h.data]
  refine ⟨b.idx.isLt, (l b.idx).lamports.bv.isLt, ?_⟩
  simp only [Slh.bytes, List.length_map]
  apply Nat.lt_of_le_of_lt bound
  rw [Usize.max, Usize.numBits, UScalarTy.numBits]
  rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> decide

private theorem expected_cell {ts : TxState} (rep : Represents w l ts) (i : Fin n)
    (distinct : v.idx ≠ r.idx) (pay : basalt_core.Paid) (bytes : Slice U8) :
    CellRep ((Shell.paymentLedger l v r pay bytes) i)
      (applied (ts.acct i.val) (PaymentBuffer.expected ts v.idx.val r.idx.val
        pay.vault.lamports.val pay.recipient_lamports.val (Slh.bytes bytes.val) i.val)) := by
  by_cases vault : i = v.idx
  · subst i
    rw [Shell.paymentLedger_vault _ _ _ _ _ distinct]
    simp only [PaymentBuffer.expected, ite_true, applied]
    exact ⟨(rep.cell _).owner, rfl, rfl, (rep.cell _).executable⟩
  · have off : i.val ≠ v.idx.val := fun h => vault (Fin.ext h)
    by_cases payee : i = r.idx
    · subst i
      rw [Shell.paymentLedger_recipient]
      simp only [PaymentBuffer.expected, off, ite_false, ite_true, applied]
      exact ⟨(rep.cell _).owner, rfl, (rep.cell _).data, (rep.cell _).executable⟩
    · have off' : i.val ≠ r.idx.val := fun h => payee (Fin.ext h)
      rw [Shell.paymentLedger_frame _ _ _ _ _ _ vault payee]
      simpa only [PaymentBuffer.expected, off, off', ite_false, applied] using rep.cell i

private theorem payment_readback {W : World} {ts out : TxState} {f : Frame} {buf : Bytes}
    (act : PaymentAction w l slot v r t payload paid data) (rep : Represents w l ts)
    (refs : f.accounts = (v :: r :: t.toList).map instrAcct) (distinct : v.idx ≠ r.idx)
    (records : ∀ s ∈ layout .v1 W.prof ts f, ∀ ia, s.slot = .acct ia →
      bufVals .v1 buf s = PaymentBuffer.expected ts v.idx.val r.idx.val
        paid.vault.lamports.val paid.recipient_lamports.val (Slh.bytes data.val) ia.txIdx)
    (vault : ∃ s ∈ layout .v1 W.prof ts f, s.slot = .acct (instrAcct v))
    (recipient : ∃ s ∈ layout .v1 W.prof ts f, s.slot = .acct (instrAcct r))
    (ran : readBack .v1 .L f.programIdx buf ts (layout .v1 W.prof ts f) W.prof.release = .ok out) :
    Represents w (Shell.paymentLedger l v r paid data) out := by
  have sourceSize : (Slh.bytes data.val).length = (ts.acct v.idx.val).data.length := by
    simp only [Slh.bytes, List.length_map, (rep.cell v.idx).data]
    exact payment_length act
  have allWhole (s) (mem : s ∈ layout .v1 W.prof ts f) (ia) (slotEq : s.slot = .acct ia) :
      (bufVals .v1 buf s).data.length = (bufVals .v1 buf s).postLen := by
    rw [records s mem ia slotEq]
    unfold PaymentBuffer.expected
    split
    · rename_i atVault; simpa only [atVault] using sourceSize
    · split <;> rfl
  have allIdx (s) (mem : s ∈ layout .v1 W.prof ts f) (ia) (slotEq : s.slot = .acct ia) :
      ia.txIdx < ts.accts.length :=
    (frame_indices refs rep ia (layoutIn_invCtxOf W .v1 ts f s mem ia slotEq)).1
  have frame := Changes.of_readBack ran
  refine ⟨frame.keys ▸ rep.keyCount, frame.length ▸ rep.accountCount, ?_, ?_⟩
  · intro i
    simpa only [TxState.key, frame.keys] using rep.key i
  · intro i
    by_cases selected : ∃ s ∈ layout .v1 W.prof ts f, ∃ ia, s.slot = .acct ia ∧ ia.txIdx = i.val
    · obtain ⟨s, mem, ia, slotEq, index⟩ := selected
      have got := (readback_slot (layout_nonDupDistinct ..) allIdx allWhole ran s mem ia slotEq).1
      rw [records s mem ia slotEq, index] at got
      rw [got]
      exact expected_cell rep i distinct paid data
    · have off (a : Shell.Ref n) (slotIn : ∃ s ∈ layout .v1 W.prof ts f,
          s.slot = .acct (instrAcct a)) : i ≠ a.idx := by
        rintro rfl
        obtain ⟨s, mem, bs⟩ := slotIn
        exact selected ⟨s, mem, _, bs, rfl⟩
      have unchanged := frame.other i.val <| by
        rintro ⟨s, mem, ia, bs, eq, _⟩
        exact selected ⟨s, mem, ia, bs, eq⟩
      rw [Shell.paymentLedger_frame _ _ _ _ _ _ (off v vault) (off r recipient), unchanged]
      exact rep.cell i

/-- For distinct represented accounts, an admitted ABI v1 payment execution in memory mode L with
the specified source writes, matching rent, and bounded rent value yields the shell payment ledger
and a represented positive rent-exempt runtime vault. -/
theorem payment_invocation {W : World} {ts out : TxState} {f : Frame} {run : Run}
    (act : PaymentAction w l (word64 W.sysvars.clock.slot) v r t (shellBytes f.data) paid data)
    (rep : Represents w l ts) (refs : f.accounts = (v :: r :: t.toList).map instrAcct)
    (indices : (f.accounts.map InstrAcct.txIdx).Nodup)
    (writes : PaymentWrites W ts f v r t paid data run.steps)
    (exec : Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
      run.steps run.final (.ok out)))
    (copied : W.prof.memConfig = .L) (price : w.rent = fun z => word64 (W.prof.rent.minBalance z))
    (fits : W.prof.rent.minBalance (ts.acct v.idx.val).data.length < U64_LIMIT)
    (c : Shell.Callee n) (o : Shell.Oracle w c) :
    let ledger := Shell.paymentLedger l v r paid data
    Shell.dispatch w c o l (word64 W.sysvars.clock.slot) (v :: r :: t.toList) (shellBytes f.data) =
        .ok ledger ∧ Represents w ledger out ∧ 0 < (out.acct v.idx.val).lamports ∧
      W.prof.rent.minBalance (out.acct v.idx.val).data.length ≤ (out.acct v.idx.val).lamports := by
  have eq : ((v :: r :: t.toList).map Shell.Ref.idx).map Fin.val = f.accounts.map InstrAcct.txIdx :=
    by simp [refs, List.map_map, instrAcct]
  have noDup := (List.nodup_map_iff Fin.val_injective).mp (eq.symm ▸ indices)
  have different : v.idx ≠ r.idx := fun h => (List.nodup_cons.mp noDup).1 (by simp [h])
  obtain ⟨last, stores, read⟩ := payment_trace_readback writes.trace exec
  have same := payment_stores_state (show (invCtxOf W .v1 ts f).cfg = .L from copied) stores
  obtain ⟨encoded, prefixOk, balances⟩ := stores_append stores
  simp only [PaymentBuffer.stores, foldE] at balances
  split at balances
  · cases balances
  · rename_i debited debit
    split at balances
    · cases balances
    · rename_i finished credit
      cases balances
      have shape : f.accounts = instrAcct v :: instrAcct r :: (t.map instrAcct).toList := by
        cases t <;> exact refs
      have guard (a) (hit : t.map instrAcct = some a) :
          PaymentBuffer.Disjoint writes.prefixOps (recordOffset .v1 W.prof ts f 2 + 40)
            (48 + (ts.acct a.txIdx).data.length) := by
        obtain ⟨b, original, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact writes.receipt b original
      have result := PaymentBuffer.payment_records W.prof ts f (instrAcct v) (instrAcct r)
        (t.map instrAcct) (Slh.bytes data.val) shape indices (fun a ha => (frame_indices refs rep
        a ha).2) copied rfl prefixOk writes.header writes.recipient guard
        (writes.encode encoded prefixOk) debit credit paid.vault.lamports.bv.isLt
        paid.recipient_lamports.bv.isLt
      change readBack .v1 W.prof.memConfig f.programIdx _ _ _ W.prof.release = .ok out at read
      rw [copied, same] at read
      have finalRep := payment_readback act rep refs different result.1 result.2.1 result.2.2 read
      have size := congrArg List.length (finalRep.cell v.idx).data
      rw [Shell.paymentLedger_vault _ _ _ _ _ different] at size
      have len := congrArg List.length (rep.cell v.idx).data
      simp only [Slh.bytes, List.length_map] at size len
      have equalLen : (out.acct v.idx.val).data.length = (ts.acct v.idx.val).data.length :=
        size.trans ((payment_length act).trans len.symm)
      exact ⟨payment_dispatch act noDup c o, finalRep,
        payment_rent act different finalRep price (equalLen.symm ▸ fits)⟩

/-- The payment source binding requires distinct ordered accounts and constrains every successful
ABI v1 execution of the selected SBF code to the parsed payment action and specified account writes.
-/
def PerformsPayment (W : World) (before : TxState) (f : Frame) (w : Shell.World n)
    (l : Shell.Ledger n) (v r : Shell.Ref n) (t : Option (Shell.Ref n)) : Prop :=
  f.accounts = (v :: r :: t.toList).map instrAcct ∧ (f.accounts.map InstrAcct.txIdx).Nodup ∧
  ∀ pushed, push W.prof before f = .ok pushed →
    let ts := resetReturnData pushed
    ∃ code, dispatch W ts f = .sbf .v1 code ∧ ∀ run body, code (entryOf W .v1 ts f) run →
      Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
        run.steps run.final (.ok body)) →
      ∃ paid bytes, PaymentAction w l (word64 W.sysvars.clock.slot) v r t (shellBytes f.data)
        paid bytes ∧ Nonempty (PaymentWrites W ts f v r t paid bytes run.steps)

/-- A successful source-bound payment instruction on a coherent represented state with unique keys,
a non-System program, memory mode L, and u64-bounded rent yields a represented successful shell
dispatch and a positive rent-exempt vault. -/
theorem payment_proc_instruction {W : World} {before after : TxState} {f : Frame}
    (unique : before.keys.Nodup) (program : before.key f.programIdx ≠ Ids.systemProgram)
    {l : Shell.Ledger before.keys.length} (v r : Shell.Ref before.keys.length)
    (t : Option (Shell.Ref before.keys.length))
    (ran : ProcInstr W before f (.ok after))
    (handler : PerformsPayment W before f
      (shellWorld W before.keys unique (before.key f.programIdx) program) l v r t)
    (rep : Represents (shellWorld W before.keys unique (before.key f.programIdx) program) l before)
    (coherent : IndexCoherent before) (copied : W.prof.memConfig = .L)
    (fits : W.prof.rent.minBalance (before.acct v.idx.val).data.length < U64_LIMIT)
    (c : Shell.Callee before.keys.length)
    (o : Shell.Oracle (shellWorld W before.keys unique (before.key f.programIdx) program) c) :
    let w := shellWorld W before.keys unique (before.key f.programIdx) program
    ∃ ledger, Shell.dispatch w c o l (word64 W.sysvars.clock.slot)
      (v :: r :: t.toList) (shellBytes f.data) = .ok ledger ∧ Represents w ledger after ∧
      0 < (after.acct v.idx.val).lamports ∧
      W.prof.rent.minBalance (after.acct v.idx.val).data.length ≤
        (after.acct v.idx.val).lamports := by
  obtain ⟨pushed, body, pushedOk, called, popped⟩ := instruction_body ran
  obtain ⟨refs, nodup, bindCode⟩ := handler
  obtain ⟨code, selected, runs⟩ := bindCode pushed pushedOk
  obtain ⟨run, trace, walked⟩ := sbf_run selected called
  obtain ⟨pay, bytes, act, ⟨writes⟩⟩ := runs run body trace walked
  have accounts : (resetReturnData pushed).accts = before.accts := by
    change pushed.accts = before.accts
    exact push_accounts_of_coherent pushedOk coherent
  have keys : (resetReturnData pushed).keys = before.keys := (push_spec pushedOk).1.keys
  have cap : W.prof.rent.minBalance ((resetReturnData pushed).acct v.idx.val).data.length <
      U64_LIMIT := by simpa only [TxState.acct, accounts] using fits
  obtain ⟨ok, finalRep, rent⟩ := payment_invocation act (rep.of_accounts keys accounts) refs
    nodup writes walked copied rfl cap c o
  have popFields := pop_spec popped
  exact ⟨_, ok, finalRep.of_accounts popFields.1 popFields.2.1,
    by simpa only [TxState.acct, popFields.2.1] using rent⟩

end Basalt.RuntimeBridge
