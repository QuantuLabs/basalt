/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentCalls

/-! # Translated account infos for enrollment

The SDK supplies current length words. The original loader layout fixes the record positions.
Successful pointer checks recover the in-region roles in their actual native order.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentNative
open Basalt.RuntimeBridge.EnrollmentCalls

namespace Basalt.RuntimeBridge.EnrollmentTranslation

/-- The SDK identifies a nonexecutable account and reads its length at the original position. -/
structure SuppliedInfo (st : InvState) (req : CpiReq) (s : SerAcct) : Prop where
  plain : (st.ts.acct s.ia.txIdx).executable = false
  length : ∀ k, req.infos.findIdx? (fun i => i.key == st.ts.key s.ia.txIdx) = some k →
    (req.infos.getD k req.infos.head!).dataLen = leNat (slice st.buf (s.offset + 80) 8)

/-- An admitted pointer-checked translation takes all four pointers from the original slot. -/
private theorem translated_info {p : Profile} {c : InvCtx} {st : InvState} {req : CpiReq}
    {s : SerAcct} {ia : InstrAcct} {item : Option Translated}
    (checked : p.features.pointerChecks = true) (info : SuppliedInfo st req s)
    (position : serOf c s.ia.txIdx = some s)
    (idx : ia.txIdx = s.ia.txIdx) (writable : ia.writable = true)
    (ok : translateOne p c st.ts req ia = .ok item) :
    ∃ x, item = some x ∧ Info st.buf s x := by
  unfold translateOne at ok
  simp only [idx, info.plain, Bool.false_eq_true, ↓reduceIte, position] at ok
  cases lookup : req.infos.findIdx? (fun i => i.key == st.ts.key s.ia.txIdx) with
  | none => rw [lookup] at ok; contradiction
  | some k =>
    rw [lookup] at ok
    simp only [checked, Bool.true_and] at ok
    split at ok
    · contradiction
    · rename_i allowed
      split at ok
      · contradiction
      · cases ok
        refine ⟨_, rfl, ⟨rfl, rfl, ?_, writable, info.length k lookup⟩⟩
        simp at allowed ⊢
        exact ⟨allowed.1, allowed.2.1, allowed.2.2.1, allowed.2.2.2.1⟩

/-- Inversion of one successful element of the runtime's ordered translation pass. -/
private theorem map_cons {α β ε : Type} {f : α → Except ε β} {a : α} {xs : List α}
    {out : List β} (ok : mapE f (a :: xs) = .ok out) :
    ∃ b tail, f a = .ok b ∧ mapE f xs = .ok tail ∧ out = b :: tail := by
  simp only [mapE] at ok
  split at ok
  · contradiction
  · rename_i b one
    split at ok
    · contradiction
    · rename_i tail rest
      cases ok
      exact ⟨b, tail, one, rest, rfl⟩

/-- Successful preparation determines the writable in-region accounts of each enrollment CPI.
The caller supplies current raw info lengths. The translated roles are a conclusion. -/
theorem prepared_roles {prof : Profile} {P : Prims} {c : InvCtx} {st : InvState} {req : CpiReq}
    {prep : CpiPrep} {p v : SerAcct} {sys : Nat} {op : Operation}
    (checked : prof.features.pointerChecks = true) (apart : p.ia.txIdx ≠ v.ia.txIdx)
    (pSlot : serOf c p.ia.txIdx = some p) (vSlot : serOf c v.ia.txIdx = some v)
    (payer : ∀ amount, op = .transfer amount → SuppliedInfo st req p)
    (vault : SuppliedInfo st req v) (frame : prep.callee = op.frame p.ia.txIdx v.ia.txIdx sys)
    (prepare : cpiPrepare prof P c st.ts req = .ok prep) :
    Roles st.buf p v op prep.translated := by
  obtain ⟨_, _, _, translated⟩ := InitCpi.prepared_frame prepare
  unfold translateInfos at translated
  split at translated
  · contradiction
  · split at translated
    · contradiction
    · split at translated
      · contradiction
      · rename_i items mapped
        have result := (Except.ok.inj translated).symm
        rw [result]
        rw [frame] at mapped
        cases op with
        | transfer amt =>
          have order : firstAccounts ((Operation.transfer amt).frame p.ia.txIdx v.ia.txIdx sys) =
              [⟨p.ia.txIdx, true, true⟩, ⟨v.ia.txIdx, false, true⟩] := by
            simp [Operation.frame, firstAccounts, slots, slotOf, Frame.firstIdx,
              List.findIdx?_cons, apart]
          rw [order] at mapped
          obtain ⟨z, zs, hz, hz', rfl⟩ := map_cons mapped
          obtain ⟨y, ys, hy, done, rfl⟩ := map_cons hz'
          cases done
          obtain ⟨x, rfl, px⟩ := translated_info (ia := ⟨p.ia.txIdx, true, true⟩)
            checked (payer amt rfl) pSlot rfl rfl hz
          obtain ⟨t, rfl, vx⟩ := translated_info (ia := ⟨v.ia.txIdx, false, true⟩)
            checked vault vSlot rfl rfl hy
          exact .transfer px vx
        | allocate | assign _ =>
          simp [Operation.frame, firstAccounts, slots, slotOf, Frame.firstIdx,
            List.findIdx?_cons] at mapped
          obtain ⟨z, zs, hz, done, eq⟩ := map_cons mapped
          cases done
          obtain ⟨x, hx, vx⟩ := translated_info (ia := ⟨v.ia.txIdx, true, true⟩)
            checked vault vSlot rfl rfl hz
          subst items; subst z
          first | exact .allocate vx | exact .assign vx


/-- Raw System instruction requested by the adapter, with all meta flags and wire bytes. -/
def instruction (p v : Pubkey) : Operation → CpiInstruction
  | .transfer amount => InitCpi.transferInstruction p v amount.val
  | .allocate => InitCpi.vaultInstruction v (u32le 8 ++ u64le 81)
  | .assign owner => InitCpi.vaultInstruction v (u32le 1 ++ owner.bytes)

/-- Only Allocate and Assign receive the four vault seeds. -/
def signerGroups (group : List Bytes) : Operation → List (List Bytes)
  | .transfer _ => []
  | _ => [group]

/-- Transaction lookup and effective privileges of the three distinct outer account roles. -/
structure Caller (ts : TxState) (f : Frame) (i j sys : Nat) : Prop where
  payer : txIndexOf ts (ts.key i) = some i
  vault : txIndexOf ts (ts.key j) = some j
  distinct : i ≠ j
  hasPayer : f.hasTx i = true
  hasVault : f.hasTx j = true
  payWrite : f.writableTx i = true
  vaultWrite : f.writableTx j = true
  paySign : f.signerTx i = true
  system : ∃ s, instrAcctOf ts f Ids.systemProgram = some s ∧ s.txIdx = sys

/-- Raw request bytes, canonical PDA signers and real outer privileges imply the prepared frame. -/
theorem prepared_operation {prof : Profile} {P : Prims} {c : InvCtx} {ts : TxState}
    {req : CpiReq} {prep : CpiPrep} {p v sys : Nat} {op : Operation} {group : List Bytes}
    (caller : Caller ts c.frame p v sys)
    (derived : pdaSigners P (ts.key c.frame.programIdx) [group] = .ok [ts.key v])
    (args : req.ix = instruction (ts.key p) (ts.key v) op)
    (groups : req.signers = signerGroups group op)
    (prepare : cpiPrepare prof P c ts req = .ok prep) :
    prep.callee = op.frame p v sys := by
  obtain ⟨s, lookup, rfl⟩ := caller.system
  cases op with
  | transfer amount =>
    exact InitCpi.payer_transfer_frame prepare p v amount.val s caller.distinct args groups
      caller.payer caller.vault caller.hasPayer caller.hasVault caller.payWrite caller.vaultWrite
      caller.paySign lookup
  | allocate | assign _ =>
    obtain ⟨keys, signing, selected, _⟩ := InitCpi.prepared_frame prepare
    change req.signers = [group] at groups
    rw [groups, derived] at signing
    cases signing
    rw [args, instruction, InitCpi.prepare_vault ts c.frame v s _ caller.vault
      caller.hasVault caller.vaultWrite lookup] at selected
    exact (Except.ok.inj selected).symm

/-- Account lookup and privileges can be reused after a transaction metadata or record change. -/
theorem Caller.of_keys {ts out : TxState} {f : Frame} {p v sys : Nat}
    (caller : Caller ts f p v sys) (keys : out.keys = ts.keys) : Caller out f p v sys := by
  refine ⟨?_, ?_, caller.distinct, caller.hasPayer, caller.hasVault, caller.payWrite,
    caller.vaultWrite, caller.paySign, ?_⟩
  · simpa only [txIndexOf, TxState.key, keys] using caller.payer
  · simpa only [txIndexOf, TxState.key, keys] using caller.vault
  · simpa only [instrAcctOf, TxState.key, keys] using caller.system

/-- A unique, in-range transaction key is found at exactly its own index. -/
private theorem key_lookup {ts : TxState} (unique : ts.keys.Nodup) {i : Nat}
    (valid : i < ts.keys.length) : txIndexOf ts (ts.key i) = some i := by
  have key : ts.key i = ts.keys[i] := by simp [TxState.key, List.getD_eq_getElem?_getD, valid]
  rw [txIndexOf, key, List.idxOf?_eq_some_iff]
  refine ⟨valid, rfl, ?_⟩
  intro j less eq
  exact Nat.ne_of_lt less (unique.eq_of_getElem_eq (by omega) valid eq)

/-- The serialized three-role frame determines the privileges and address lookups used in CPI. -/
theorem caller_of_frame {ts : TxState} {f : Frame} {p v s : InstrAcct}
    (unique : ts.keys.Nodup) (ip : p.txIdx < ts.keys.length) (iv : v.txIdx < ts.keys.length)
    (frame : f.accounts = [p, v, s]) (apart : p.txIdx ≠ v.txIdx)
    (signer : p.signer = true) (flags : p.writable = true ∧ v.writable = true)
    (pid : ts.key p.txIdx ≠ Ids.systemProgram) (vid : ts.key v.txIdx ≠ Ids.systemProgram)
    (system : ts.key s.txIdx = Ids.systemProgram) : Caller ts f p.txIdx v.txIdx s.txIdx := by
  refine ⟨key_lookup unique ip, key_lookup unique iv, apart, ?_, ?_, ?_, ?_, ?_, ⟨s, ?_, rfl⟩⟩
  · simp [Frame.hasTx, frame]
  · simp [Frame.hasTx, frame]
  · simp [Frame.writableTx, frame, flags.1]
  · simp [Frame.writableTx, frame, flags.2]
  · simp [Frame.signerTx, frame, signer]
  · simp [instrAcctOf, frame, pid, vid, system]

end Basalt.RuntimeBridge.EnrollmentTranslation
