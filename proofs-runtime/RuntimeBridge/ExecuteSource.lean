/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Authorization
import RuntimeBridge.ExecutePreparation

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

end Basalt.RuntimeBridge.ExecuteSource
