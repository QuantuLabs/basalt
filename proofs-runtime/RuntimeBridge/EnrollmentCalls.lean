/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentBuffer
import RuntimeBridge.EnrollmentNative

/-! # Synchronization of the enrollment System calls

Each call reads the current payer or vault through its original serialized position, invokes
the native System program, and copies writable results back to that same caller.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentNative

namespace Basalt.RuntimeBridge.EnrollmentCalls

/-- Translated infos used by the conditional transfer and the two single-vault calls. -/
inductive Roles (buf : Bytes) (p v : SerAcct) : Operation → List Translated → Prop where
  | transfer {a x y} : Info buf p x → Info buf v y → Roles buf p v (.transfer a) [x, y]
  | allocate {y} : Info buf v y → Roles buf p v .allocate [y]
  | assign {owner y} : Info buf v y → Roles buf p v (.assign owner) [y]

/-- Admission and available room at the fixed pair of serialized positions. -/
structure LayoutBounds (entry : InvState) (p v : SerAcct) (sys : Nat) : Prop where
  payer : p.ia.txIdx < entry.ts.accts.length
  vault : v.ia.txIdx < entry.ts.accts.length
  distinct : p.ia.txIdx ≠ v.ia.txIdx
  systemP : sys ≠ p.ia.txIdx
  systemV : sys ≠ v.ia.txIdx
  ordinarySystem : ¬ IsIxSysvar entry.ts.keys sys
  ordinaryP : ¬ IsIxSysvar entry.ts.keys p.ia.txIdx
  ordinaryV : ¬ IsIxSysvar entry.ts.keys v.ia.txIdx
  system : entry.ts.key sys = Ids.systemProgram
  payerWidth : p.entryLen < 256^8
  separate : p.offset + 88 + p.entryLen ≤ v.offset
  room : v.offset + 88 + 81 ≤ entry.buf.length

/-- The two current account records, in both the loaded table and the original caller layout. -/
structure AtCall (entry : InvState) (p v : SerAcct) (sys : Nat) (st : InvState)
    (a b : Account) : Prop where
  keys : st.ts.keys = entry.ts.keys
  count : st.ts.accts.length = entry.ts.accts.length
  size : st.buf.length = entry.buf.length
  systemOwner : (st.ts.acct sys).owner = (entry.ts.acct sys).owner
  payer : st.ts.acct p.ia.txIdx = a
  vault : st.ts.acct v.ia.txIdx = b
  payerFields : Fields st.buf p.offset a
  vaultFields : Fields st.buf v.offset b
  payerLen : a.data.length = p.entryLen
  vaultLen : b.data.length ≤ 81
  payerBalance : a.lamports < 256^8
  vaultBalance : b.lamports < 256^8
  systemCell : st.ts.acct sys = entry.ts.acct sys
  tailFields : ∀ o n, v.offset + 88 + 81 ≤ o → slice st.buf o n = slice entry.buf o n

/-- Inverting a writable head of the runtime copy-back fold retains the returned length. -/
private theorem copy_cons {p : Profile} {c : InvCtx} {st out : InvState} {x : Translated}
    {xs : List Translated} {lens : List (Nat × Nat)} (write : x.calleeWritable = true)
    (ok : updateCaller p c st (x :: xs) = .ok (out, lens)) :
    ∃ mid n tail, updateCallerOne p c st x = .ok (mid, n) ∧
      updateCaller p c mid xs = .ok (out, tail) ∧ lens = (x.infoIdx, n) :: tail := by
  simp only [updateCaller, write, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · contradiction
  · rename_i mid n one
    split at ok
    · contradiction
    · rename_i last tail rest
      cases ok
      exact ⟨mid, n, tail, one, rest, rfl⟩

/-- Successful copy-back returns each writable role's caller-info index and current native
length in translation order, including growth from a zero-length entry record. -/
theorem returned_lengths {p : Profile} {c : InvCtx} {st out : InvState}
    {xs : List Translated} {lens : List (Nat × Nat)}
    (writable : ∀ x ∈ xs, x.calleeWritable = true)
    (ok : updateCaller p c st xs = .ok (out, lens)) :
    lens = xs.map (fun x => (x.infoIdx, (st.ts.acct x.t).data.length)) := by
  induction xs generalizing st lens with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨mid, n, tail, one, rest, eq⟩ := copy_cons (writable x (List.mem_cons_self ..)) ok
    have same := updateCallerOne_ts one
    have size : n = (st.ts.acct x.t).data.length := by
      unfold updateCallerOne at one
      dsimp only at one
      split at one
      · cases one
      · split at one <;> cases one <;> rfl
    rw [eq, size, ih (st := mid) (fun y hy => writable y (List.mem_cons_of_mem _ hy)) rest, same]
    rfl

/-- Allocate and Assign return the new SDK length in the actual syscall reply at the vault
info's index when the sole translated account is writable and in-region. -/
theorem vault_reply {p : Profile} {c : InvCtx} {st out : InvState} {req : CpiReq}
    {x : Translated} {lens : List (Nat × Nat)} (write : x.calleeWritable = true)
    (region : x.inRegion = true) (valid : x.infoIdx < req.infos.length)
    (ok : updateCaller p c st [x] = .ok (out, lens)) :
    (cpiAnswer out req lens [x]).out[x.infoIdx]? =
      some (u64le (st.ts.acct x.t).data.length) := by
  have lensEq := returned_lengths (xs := [x]) (fun y hy => List.mem_singleton.mp hy ▸ write) ok
  simp [cpiAnswer, lensEq, region, List.getElem?_map, List.getElem?_range valid]

/-- One successful role copy restores its field image and reports the current length. -/
private theorem one_copy {p : Profile} {c : InvCtx} {st out : InvState} {x : Translated}
    {s : SerAcct} {old now : Account} {n : Nat}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (slot : x.ser = s) (idx : x.t = s.ia.txIdx) (live : x.info.dataLen = old.data.length)
    (fields : Fields st.buf s.offset old) (account : st.ts.acct s.ia.txIdx = now)
    (grow : old.data.length ≤ now.data.length)
    (room : s.offset + 88 + now.data.length ≤ st.buf.length)
    (run : updateCallerOne p c st x = .ok (out, n)) :
    Fields out.buf s.offset now ∧ Overwrite st.buf out.buf (s.offset + 40) (48 + now.data.length) ∧
      n = now.data.length ∧ out.ts = st.ts := by
  have observed : st.ts.acct x.t = now := idx ▸ account
  have result := copyback_fields abi cfg region live (slot ▸ fields)
    (observed ▸ grow) (by rwa [slot, observed]) run
  simpa only [slot, observed] using result

/-- Given the two native account effects, the real copy-back fold installs both caller views.
Single-vault instructions preserve the payer view. Transfer writes payer then vault. -/
private theorem copy_roles {prof : Profile} {c : InvCtx} {st out : InvState}
    {p v : SerAcct} {op : Operation} {b a : Account} {xs : List Translated} {lens}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (roles : Roles st.buf p v op xs)
    (pa : Fields st.buf p.offset a) (va : Fields st.buf v.offset b)
    (pwidth : a.data.length < 256^8) (vwidth : b.data.length < 256^8)
    (payer : st.ts.acct p.ia.txIdx = op.payer a) (vault : st.ts.acct v.ia.txIdx = op.vault b)
    (grow : b.data.length ≤ (op.vault b).data.length)
    (limit : (op.vault b).data.length ≤ 81)
    (sep : p.offset + 88 + a.data.length ≤ v.offset + 40)
    (room : v.offset + 88 + (op.vault b).data.length ≤ st.buf.length)
    (copy : updateCaller prof c st xs = .ok (out, lens)) :
    Fields out.buf p.offset (op.payer a) ∧ Fields out.buf v.offset (op.vault b) ∧
      out.buf.length = st.buf.length ∧
      (∀ o n, v.offset + 88 + 81 ≤ o → slice out.buf o n = slice st.buf o n) := by
  cases roles with
  | transfer xp xv =>
    obtain ⟨mid, np, tail, pc, vc, _⟩ := copy_cons xp.writable copy
    obtain ⟨pf, pm, _, ts⟩ := one_copy abi cfg xp.region xp.slot xp.index
      (xp.live_length pa pwidth) pa payer (Nat.le_refl _) (by dsimp [Operation.payer]; omega) pc
    obtain ⟨last, nv, rest, vcopy, done, _⟩ := copy_cons xv.writable vc
    have old := va.disjoint pm (Or.inr (by dsimp [Operation.payer]; omega))
    obtain ⟨vf, vm, _, _⟩ := one_copy abi cfg xv.region xv.slot xv.index
      (xv.live_length va vwidth) old (ts ▸ vault) grow (pm.length ▸ room) vcopy
    cases done
    refine ⟨pf.disjoint vm (Or.inl sep), vf, vm.length.trans pm.length, ?_⟩
    intro o n afterVault
    rw [vm.outside o n (Or.inr (by omega)), pm.outside o n (Or.inr (by dsimp [Operation.payer]; omega))]
  | allocate xv | assign xv =>
    obtain ⟨last, nv, rest, vcopy, done, _⟩ := copy_cons xv.writable copy
    obtain ⟨vf, vm, _, _⟩ := one_copy abi cfg xv.region xv.slot xv.index
      (xv.live_length va vwidth) va vault grow room vcopy
    cases done
    refine ⟨pa.disjoint vm (Or.inl sep), vf, vm.length, ?_⟩
    intro o n afterVault
    exact vm.outside o n (Or.inr (by omega))

/-- Successful copy-in, native instruction processing and copy-back advance the represented
payer and vault by exactly one enrollment operation, even when native push/reset/pop differ. -/
theorem synchronized_call {W : World} {c : InvCtx} {entry st sync out : InvState} {child : TxState}
    {p v : SerAcct} {sys : Nat} {op : Operation} {a b : Account}
    {xs : List Translated} {lens : List (Nat × Nat)}
    (bounds : LayoutBounds entry p v sys) (atCall : AtCall entry p v sys st a b)
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (issued : op.Issued)
    (roles : Roles st.buf p v op xs)
    (enter : updateCallee W.prof c st xs = .ok sync)
    (owned : (entry.ts.acct sys).owner = Ids.nativeLoader)
    (builtin : W.builtins Ids.systemProgram = some .system)
    (inner : ProcInstr W sync.ts (op.frame p.ia.txIdx v.ia.txIdx sys) (.ok child))
    (leave : updateCaller W.prof c {sync with ts := child} xs = .ok (out, lens)) :
    AtCall entry p v sys out (op.payer a) (op.vault b) ∧ op.Funding a b := by
  have pw : a.data.length < 256^8 := atCall.payerLen ▸ bounds.payerWidth
  have vw : b.data.length < 256^8 := by have := atCall.vaultLen; omega
  have hi : p.ia.txIdx < st.ts.accts.length := atCall.count ▸ bounds.payer
  have hj : v.ia.txIdx < st.ts.accts.length := atCall.count ▸ bounds.vault
  have view {x : Translated} {s : SerAcct} {acc : Account} (info : Info st.buf s x)
      (fields : Fields st.buf s.offset acc) (idx : st.ts.acct s.ia.txIdx = acc)
      (slen : acc.data.length < 256^8) (money : acc.lamports < 256^8)
      (bound : s.ia.txIdx < st.ts.accts.length) :
      x.inRegion = true ∧ x.info.dataLen = (st.ts.acct x.t).data.length ∧
        Fields st.buf x.ser.offset (st.ts.acct x.t) ∧ (st.ts.acct x.t).lamports < 256^8 ∧
        x.t < st.ts.accts.length := by
    rw [info.slot, info.index, idx]
    exact ⟨info.region, info.live_length fields slen, fields, money, bound⟩
  have views := callee_table abi cfg (xs := xs) (st := st) (fun x mem => by
    cases roles with
    | transfer xp xv =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact view xp atCall.payerFields atCall.payer pw atCall.payerBalance hi
      · exact view xv atCall.vaultFields atCall.vault vw atCall.vaultBalance hj
    | allocate xv | assign xv =>
      obtain rfl := List.mem_singleton.mp mem
      exact view xv atCall.vaultFields atCall.vault vw atCall.vaultBalance hj) enter
  obtain ⟨buf, accts, keys⟩ := views
  have sameKeys := keys.trans atCall.keys
  have sysKey : sync.ts.key sys = Ids.systemProgram := by
    simpa only [TxState.key, sameKeys] using bounds.system
  have sysOwner : (sync.ts.acct sys).owner = (entry.ts.acct sys).owner := by
    simpa only [TxState.acct, accts] using atCall.systemOwner
  have ord : ¬ IsIxSysvar sync.ts.keys sys := sameKeys ▸ bounds.ordinarySystem
  have native := native_accounts op issued (accts ▸ hi) (accts ▸ hj) bounds.distinct
    (sameKeys ▸ bounds.ordinaryP) (sameKeys ▸ bounds.ordinaryV)
    sysKey (fun _ pushOk => native_selection (op := op) (p := p.ia.txIdx) (v := v.ia.txIdx)
      sysKey (sysOwner.trans owned) ord builtin pushOk) inner
  have pi : sync.ts.acct p.ia.txIdx = a := by
    simpa only [TxState.acct, accts] using atCall.payer
  have vi : sync.ts.acct v.ia.txIdx = b := by
    simpa only [TxState.acct, accts] using atCall.vault
  rw [pi, vi] at native
  obtain ⟨payer, vault, funds⟩ := native
  have nextP : (op.payer a).data.length = p.entryLen := by cases op <;> exact atCall.payerLen
  have nextV : (op.vault b).data.length ≤ 81 := by
    cases op with
    | transfer | assign => exact atCall.vaultLen
    | allocate => simp [Operation.vault]
  have larger : b.data.length ≤ (op.vault b).data.length := by
    cases op with
    | transfer | assign => rfl
    | allocate => simpa [Operation.vault] using atCall.vaultLen
  have room : v.offset + 88 + (op.vault b).data.length ≤ sync.buf.length := by
    rw [buf, atCall.size]
    have := bounds.room
    omega
  have sep : p.offset + 88 + a.data.length ≤ v.offset + 40 := by
    have h := bounds.separate
    rw [atCall.payerLen]; omega
  obtain ⟨pf, vf, len, tailFields⟩ := copy_roles (st := {sync with ts := child}) abi cfg (buf ▸ roles)
    (buf ▸ atCall.payerFields) (buf ▸ atCall.vaultFields) pw vw payer vault larger nextV sep room leave
  have result := updateCaller_ts leave
  have effect := inner.frame child rfl
  have other := effect.other sys (by
    rintro (writable | administrative)
    · exact (native_writable writable).elim bounds.systemP bounds.systemV
    · exact ord administrative)
  have kc : child.keys = entry.ts.keys := effect.keys.trans sameKeys
  have count : child.accts.length = entry.ts.accts.length :=
    effect.length.trans ((congrArg List.length accts).trans atCall.count)
  refine ⟨⟨result ▸ kc, result ▸ count, len.trans (congrArg List.length buf |>.trans atCall.size),
    result ▸ (congrArg Account.owner other).trans sysOwner, result ▸ payer, result ▸ vault,
    pf, vf, nextP, nextV, ?_, ?_, ?_, ?_⟩, funds⟩
  · cases op with
    | transfer => exact lt_of_le_of_lt (Nat.sub_le ..) atCall.payerBalance
    | allocate | assign => exact atCall.payerBalance
  · cases op with
    | transfer => exact funds.2.2.2
    | allocate | assign => exact atCall.vaultBalance
  · have prior : sync.ts.acct sys = entry.ts.acct sys := by
      simpa only [TxState.acct, accts] using atCall.systemCell
    exact result ▸ other.trans prior
  · intro o n afterVault
    exact (tailFields o n afterVault).trans (buf ▸ atCall.tailFields o n afterVault)

end Basalt.RuntimeBridge.EnrollmentCalls
