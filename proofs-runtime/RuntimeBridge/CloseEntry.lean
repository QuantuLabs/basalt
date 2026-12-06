/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Representation

/-! # Receipt close entry observations

Shows that successful close input reads and checked refund addition select the account model's
close result. Loader application of the resulting writes is a separate boundary.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge

variable {n : Nat}

/-- The checked arguments of the running close handler, expressed on its runtime
account table, effective flags, instruction bytes and SHA-256 provider. -/
structure CloseReads (P : Prims) (entry : TxState) (f : Frame)
    (s r : Shell.Ref n) (seed : Shell.Bytes) : Prop where
  accounts : f.accounts = [instrAcct s, instrAcct r]
  distinct : (f.accounts.map InstrAcct.txIdx).Nodup
  payload : f.data = 7 :: Slh.bytes seed
  signer : (instrAcct s).signer = true
  receiptWritable : (instrAcct r).writable = true
  owner : (entry.acct r.idx.val).owner = entry.key f.programIdx
  seedBound : seed.length ≤ 32
  seeded : (entry.key r.idx.val).bytes = P.sha256
    ((entry.key s.idx.val).bytes ++ Slh.bytes seed ++ (entry.key f.programIdx).bytes)
  sponsorWritable : (instrAcct s).writable = true
  noWallet : ¬ (((entry.acct r.idx.val).data.length = 81 ∨
    (entry.acct r.idx.val).data.length = 121) ∧
    (entry.acct r.idx.val).data.take 8 = Slh.bytes basalt_core.MAGIC.val)
  fits : (entry.acct s.idx.val).lamports + (entry.acct r.idx.val).lamports < U64_LIMIT

/-- The SDK balance stored at the sponsor's view. -/
def refundValue (entry : TxState) (s r : Shell.Ref n) : Nat :=
  (entry.acct s.idx.val).lamports + (entry.acct r.idx.val).lamports

/-- The resulting ledger expressed using the Shell's public cell update and close. -/
def closeLedger (l : Shell.Ledger n) (s r : Shell.Ref n) (value : Nat) : Shell.Ledger n :=
  Shell.put (Shell.put l s.idx { l s.idx with lamports := word64 value }) r.idx
    (Shell.closedReceipt (l r.idx))

/-- The raw distinctness check distinguishes the two in-range account positions. -/
theorem CloseReads.separate {P : Prims} {entry : TxState} {f : Frame} {s r : Shell.Ref n}
    {seed : Shell.Bytes} (h : CloseReads P entry f s r seed) : s.idx ≠ r.idx := by
  have hd := h.distinct
  rw [h.accounts] at hd
  simpa [instrAcct, Fin.val_inj] using hd

/-- A successful close dispatch follows from the runtime reads and the checked sum. -/
theorem close_dispatch {P : Prims} {entry : TxState} {f : Frame} {s r : Shell.Ref n}
    {seed : Shell.Bytes} {w : Shell.World n} {l : Shell.Ledger n}
    (reads : CloseReads P entry f s r seed) (rep : Represents w l entry)
    (program : entry.key f.programIdx = pubkey w.program)
    (hash : ∀ bs, (pubkey (w.crypto.sha256 bs)).bytes = P.sha256 (Slh.bytes bs))
    (callee : Shell.Callee n) (oracle : Shell.Oracle w callee) (slot : U64) :
    Shell.dispatch w callee oracle l slot [s, r] (shellBytes f.data) =
      .ok (closeLedger l s r (refundValue entry s r)) := by
  have injective : Function.Injective pubkey := fun _ _ eq =>
    by simpa only [address_pubkey] using congrArg address eq
  let checked : Shell.SponsoredReceipt w l s r seed := {
    signer := reads.signer, writable := reads.receiptWritable
    owner := injective ((rep.cell r.idx).owner.symm.trans (reads.owner.trans program))
    derived := by
      apply injective
      apply (fun {x y : Pubkey} (h : x.bytes = y.bytes) =>
        (Pubkey.ofBytes_bytes x).symm.trans ((congrArg Pubkey.ofBytes h).trans
          (Pubkey.ofBytes_bytes y)))
      rw [hash, ← rep.key r.idx, reads.seeded, rep.key s.idx, program]
      simp [pubkey, Slh.bytes] }
  have checks : Shell.sponsoredReceipt w l s r seed = .ok checked := by
    simp only [Shell.sponsoredReceipt, Shell.check, dite_eq_left checked.signer,
      dite_eq_left checked.writable, dite_eq_left checked.owner, dite_eq_left checked.derived,
      Bind.bind, Except.bind, pure, Except.pure]
  let value := refundValue entry s r
  have valEq : (word64 value).val = (l s.idx).lamports.val + (l r.idx).lamports.val := by
    exact (word64_val reads.fits).trans
      (congrArg₂ Nat.add (rep.cell s.idx).balance (rep.cell r.idx).balance)
  have refunded : basalt_core.refund (l s.idx).lamports (l r.idx).lamports =
      .ok (.Ok (word64 value)) := by
    rcases refund_result (l s.idx).lamports (l r.idx).lamports with ⟨v, h, exactSum⟩ | ⟨_, bad⟩
    · have eq : v = word64 value := UScalar.eq_of_val_eq (exactSum.trans valEq.symm)
      exact eq ▸ h
    · have fits := reads.fits
      rw [(rep.cell s.idx).balance, (rep.cell r.idx).balance] at fits
      exact False.elim (Nat.not_le_of_lt fits bad)
  have noWallet : ¬ (((l r.idx).data.length = 81 ∨ (l r.idx).data.length = 121) ∧
      (l r.idx).data.val.take 8 = basalt_core.MAGIC.val) := by
    intro wallet
    apply reads.noWallet
    have dataLength : (entry.acct r.idx.val).data.length = (l r.idx).data.length := by
      simpa only [Slh.bytes, List.length_map] using
        congrArg List.length (rep.cell r.idx).data
    refine ⟨by simpa only [dataLength] using wallet.1, ?_⟩
    rw [(rep.cell r.idx).data]
    simpa only [Slh.bytes, List.map_take] using congrArg Slh.bytes wallet.2
  let action := Shell.ReceiptChange.close seed reads.seedBound checked reads.sponsorWritable
    noWallet (word64 value) refunded
  have decision {α : Type} {v : α} {m : Result (core.result.Result α basalt_core.Refusal)}
      (ok : m = .ok (.Ok v)) : Shell.decision m = .ok ⟨v, ok⟩ := by cases ok; rfl
  have close : Shell.closeReceipt w l s r seed = .ok action := by
    simp only [Shell.closeReceipt, Shell.check, dite_eq_left reads.seedBound,
      Bind.bind, Except.bind]
    rw [checks]
    have hw : s.writable = true := reads.sponsorWritable
    simp only [dite_eq_left hw, dite_eq_left noWallet, decision refunded, pure, Except.pure,
      action]
  have payload : shellBytes f.data = 7#u8 :: seed := by
    rw [reads.payload]
    change 7#u8 :: shellBytes (Slh.bytes seed) = _
    rw [shell_bytes]
  rw [payload]
  simp [Shell.dispatch, Shell.run, Shell.route, Shell.check, reads.separate, close,
    Bind.bind, Except.bind, pure, Except.pure, Shell.Success.ledger, action,
    Shell.ReceiptChange.ledger, closeLedger, value]

end Basalt.RuntimeBridge
