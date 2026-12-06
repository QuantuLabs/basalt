/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.UpdateInstruction
import Basalt.CodecWrites

/-! # Plan authorization in the copied runtime buffer

The SDK's optional 81-to-121-byte growth precedes the nonce store and, for an extended vault,
the head and expiry stores. All field values come from the extracted authorization decision.
-/

open Solanalib.Runtime Aeneas Aeneas.Std basalt_core
open Basalt.RuntimeBridge.UpdateBytes

namespace Basalt.RuntimeBridge.Authorization

/-- Vault encoder stores in the order of the extracted Rust function. -/
def encoder (v : Vault) : List Edit :=
  [.put 72 [Slh.bytes (core.num.U64.to_le_bytes v.nonce).val]] ++
    (if v.extended then [.put 81 [(pubkey v.head).bytes],
      .put 113 [Slh.bytes (core.num.U64.to_le_bytes v.expiry).val]] else [])

/-- SDK resize is issued exactly when the next state is extended and the old allocation is base. -/
def edits (s : Slice U8) (v : Vault) : List Edit :=
  (if v.extended = true ∧ s.length = 81 then [.grow] else []) ++ encoder v

/-- An in-bounds extracted slice assignment has the same byte effect as the copied VM store. -/
private theorem set_bytes (base bs : List U8) (i : Nat) (fit : i+bs.length ≤ base.length) :
    Slh.bytes (base.setSlice! i bs) = writeAt (Slh.bytes base) i (Slh.bytes bs) := by
  have limit : min bs.length (base.length-i) = bs.length := Nat.min_eq_left (by omega)
  simp [Slh.bytes, List.setSlice!, limit, writeAt, List.map_take, List.map_drop]

/-- Every successful extracted encoder admits its complete concrete store schedule, whose local
byte result agrees exactly with the returned slice in both supported layouts. -/
theorem encode_edits (s out : Slice U8) (v : Vault) (cap : Nat)
    (ok : encode s v = .ok (true,out)) :
    Admitted cap (Slh.bytes s.val) (encoder v) ∧
      (encoder v).foldl Edit.apply (Slh.bytes s.val) = Slh.bytes out.val := by
  have size : s.length = if v.extended then 121 else 81 := by
    by_contra miss
    have rejected := (encode_refused_iff s v).mpr miss
    rw [ok] at rejected
    simp at rejected
  let nonce := (core.num.U64.to_le_bytes v.nonce).val
  let expiry := (core.num.U64.to_le_bytes v.expiry).val
  have nl : nonce.length = 8 := (core.num.U64.to_le_bytes v.nonce).property
  have el : expiry.length = 8 := (core.num.U64.to_le_bytes v.expiry).property
  have headLen : v.head.val.length = 32 := v.head.property
  have bounded : s.val.length = s.length := rfl
  cases flag : v.extended with
  | false =>
    have len : s.length = 81 := by simpa [flag] using size
    have fact := encode_base_spec s v len flag
    rw [ok] at fact
    simp only [WP.spec_ok] at fact
    have inside : 72+nonce.length ≤ s.val.length := by omega
    refine ⟨?_, ?_⟩
    · simpa [encoder, flag, Admitted, Edit.Fits, Slh.bytes, nonce] using inside
    · simp only [encoder,flag,Bool.false_eq_true,↓reduceIte,List.append_nil,
        List.foldl_cons,List.foldl_nil,Edit.apply,List.flatten_cons,List.flatten_nil,
          List.append_nil]
      rw [fact.2]; exact (set_bytes _ nonce _ inside).symm
  | true =>
    have len : s.length = 121 := by simpa [flag] using size
    have fact := encode_plan_spec s v len flag
    rw [ok] at fact
    simp only [WP.spec_ok] at fact
    let a := s.val.setSlice! 72 nonce
    let b := a.setSlice! 81 v.head.val
    have aLen : a.length = s.val.length := by simp [a]
    have bLen : b.length = a.length := by simp [b]
    have f1 : 72+nonce.length ≤ s.val.length := by omega
    have f2 : 81+v.head.val.length ≤ a.length := by omega
    have f3 : 113+expiry.length ≤ b.length := by omega
    have w1 := set_bytes s.val nonce 72 f1
    have w2 := set_bytes a v.head.val 81 f2
    have w3 := set_bytes b expiry 113 f3
    change Slh.bytes a = _ at w1
    change Slh.bytes b = _ at w2
    simp only [encoder,flag,↓reduceIte,List.cons_append,List.nil_append,Admitted,Edit.Fits,
      Edit.apply,List.foldl_cons,List.foldl_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    change (_ ∧ _ ∧ _ ∧ True) ∧
      writeAt (writeAt (writeAt (Slh.bytes s.val) 72 (Slh.bytes nonce)) 81
        (Slh.bytes v.head.val)) 113 (Slh.bytes expiry) = Slh.bytes out.val
    simp only [pubkey]
    rw [← w1,← w2,← w3]
    refine ⟨⟨?_,?_,?_,trivial⟩, ?_⟩
    · simpa only [Slh.bytes,List.length_map] using f1
    · simpa only [Slh.bytes,List.length_map] using f2
    · simpa only [Slh.bytes,List.length_map] using f3
    · rw [fact.2]

/-- The SDK growth condition and exact three encoder fields give the returned authorization
bytes. On an 81-byte input selecting an extended vault, the original reservation fits 121 bytes. -/
theorem authorize_edits (s out : Slice U8) (v : Vault)
    (ok : encode (Shell.storeInput s true v) v = .ok (true,out)) :
    let old := Slh.bytes s.val
    Admitted (old.length + MAX_PERMITTED_DATA_INCREASE) old (edits s v) ∧
      (edits s v).foldl Edit.apply old = Slh.bytes out.val := by
  let old := Slh.bytes s.val
  have h := encode_edits _ out v (old.length + MAX_PERMITTED_DATA_INCREASE) ok
  by_cases grow : v.extended = true ∧ s.length = 81
  · have bytes : Slh.bytes (Shell.storeInput s true v).val = old ++ List.replicate 40 0 := by
      simp [Shell.storeInput, Shell.growData, grow.1, grow.2, old, Slh.bytes]
    have size : old.length = 81 := by simpa [old,Slh.bytes,Slice.length] using grow.2
    have space : 121 ≤ old.length + MAX_PERMITTED_DATA_INCREASE := by rw [size]; decide
    rw [bytes] at h
    rw [edits, ite_eq_left grow, List.cons_append, List.nil_append]
    exact ⟨⟨⟨size,space⟩,h.1⟩,h.2⟩
  · have eq : Shell.storeInput s true v = s := by
      cases ext : v.extended with
      | false => simp [Shell.storeInput,ext]
      | true =>
        have different : s.length ≠ 81 := fun hs => grow ⟨ext,hs⟩
        simp [Shell.storeInput,Shell.growData,ext,different]
    simpa only [edits,grow,↓reduceIte,List.nil_append,eq] using h

/-- The parser, account loader, signed-message result, authorization decision and encoder
observations suffice for a successful public plan handler. -/
theorem complete {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {slot : U64}
    {v p sponsor : Shell.Ref n} (x : Shell.Authorized w l slot v p sponsor) :
    Shell.walletAuthorize w l slot v p sponsor x.fields = .ok x := by
  unfold Shell.walletAuthorize
  simp only [Shell.observe_of_ok x.parsed, Bind.bind, Except.bind]
  simp only [Shell.check, dite_eq_left x.writable, dite_eq_left x.sponsorSigner, Shell.load_complete x.loaded,
    Shell.extracted_ok x.message_eq, Shell.observe_of_ok x.signed_eq,
    Shell.decision_ok x.decision_eq, Shell.store_ok x.encode_eq]
  rfl

/-- Clearing a base vault at its current nonce succeeds, increments the nonce and keeps its
81-byte input. This control distinguishes authorization from unconditional growth. -/
theorem clear_base (s : Slice U8) (size : s.length = 81) :
    let base : Vault := ⟨100#u64, 0#u64, false, Basalt.zeroHead, 0#u64⟩
    let next : Vault := {base with nonce := 1#u64}
    authorize base 0#u64 90#u64 Basalt.zeroHead 90#u64 200#u64 true = .ok (.Ok next) ∧
      (Shell.storeInput s true next).length = 81 ∧ edits s next = encoder next := by
  refine ⟨?_,size,?_⟩
  · have inc : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
    simp [authorize,live,next_nonce,Basalt.wallet_array_ne,Basalt.zeroHead,inc,lift,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [edits]

/-- A successful copied authorize instruction returns the same plan bytes and ledger through
public and extracted dispatch. Every other complete runtime record survives the instruction. -/
theorem proc_instruction {W : World} {before after : TxState} {f : Frame}
    (unique : before.keys.Nodup) (program : before.key f.programIdx ≠ Ids.systemProgram)
    {l : Shell.Ledger before.keys.length} (v p sponsor : Shell.Ref before.keys.length)
    (refs : Slice (Shell.Ref before.keys.length)) (wire : Slice U8)
    (roles : refs.val = [v,p,sponsor]) (wireEq : wire.val = shellBytes f.data)
    (frame : f.accounts = [instrAcct v,instrAcct p,instrAcct sponsor]) (distinct : ([v.idx,p.idx,sponsor.idx]).Nodup)
    (x : Shell.Authorized (shellWorld W before.keys unique (before.key f.programIdx) program)
      l (word64 W.sysvars.clock.slot) v p sponsor)
    (tag : shellBytes f.data = 2#u8 :: x.fields)
    (rep : Represents (shellWorld W before.keys unique (before.key f.programIdx) program) l
      (instructionEntry before))
    (copied : W.prof.memConfig = .L)
    (events : Emits W before f .first (edits (l v.idx).data x.next))
    (ran : ProcInstr W before f (.ok after))
    (callee : Shell.Callee before.keys.length)
    (oracle : Shell.Oracle (shellWorld W before.keys unique
      (before.key f.programIdx) program) callee) :
    let w := shellWorld W before.keys unique (before.key f.programIdx) program
    let slot := word64 W.sysvars.clock.slot
    let entry := instructionEntry before
    Shell.walletAuthorize w l slot v p sponsor x.fields = .ok x ∧
      Returned w oracle l x.ledger slot refs wire ∧
      Represents w x.ledger after ∧
      after.acct v.idx.val = {entry.acct v.idx.val with data := Slh.bytes x.data.val} ∧
      (after.acct v.idx.val).data.length =
        (if x.next.extended && decide ((entry.acct v.idx.val).data.length = 81)
         then 121 else (entry.acct v.idx.val).data.length) ∧
      ∀ i, i ≠ v.idx.val → after.acct i = entry.acct i := by
  let w := shellWorld W before.keys unique (before.key f.programIdx) program
  let slot := word64 W.sysvars.clock.slot
  obtain ⟨safe,bytes⟩ := authorize_edits _ _ _ x.encode_eq
  obtain ⟨written, runEntry⟩ := instruction_entry ran
  obtain ⟨represented,target,others⟩ :=
    proc_records_three v p sponsor frame (by simpa [frame,instrAcct, Fin.val_inj] using distinct)
      rep (writeIxSysvarIndex_coherent written) copied _ _ safe bytes
      (by simpa only [Emits, push_instructionEntry] using events) runEntry
  have size := (Shell.store_readback _ _ _ _ true x.loaded.decoded x.encode_eq
    (Basalt.wallet_authorize_base _ _ _ _ _ _ _ _ x.decision_eq)).2
  have refsDistinct : ([v,p,sponsor].map Shell.Ref.idx).Nodup := by simpa using distinct
  have bound : 0 < ([v,p,sponsor] : List (Shell.Ref before.keys.length)).length ∧
      ([v,p,sponsor] : List (Shell.Ref before.keys.length)).length ≤ Shell.maxAccounts := by
    simp only [List.length_cons,List.length_nil]
    decide
  refine ⟨complete x, from_dispatch ?_, represented, target, ?_, others⟩
  · rw [roles,wireEq,tag]
    simp only [Shell.dispatch,Shell.run,Shell.route,Shell.check,dite_eq_left bound,
      dite_eq_left refsDistinct,show (2#u8).val = 2 from rfl,complete x,
      Shell.Success.ledger,Bind.bind,Except.bind,pure,Except.pure]
  · rw [target,(rep.cell v.idx).data]
    cases ext : x.next.extended <;> simpa [ext,Slh.bytes,Slice.length] using size

end Basalt.RuntimeBridge.Authorization
