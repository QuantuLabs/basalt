/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryCorrespondence

/-! # The acting sponsor

The same account signs and supplies the address in each admitted request. A three-account
withdrawal credits that signer. Reusing the same receipt for a different sponsor requires
a collision in the request hash or in its wallet-context frame.
-/

open Aeneas.Std

namespace Basalt.Shell

variable {n : Nat} {w : World n} {l : Ledger n} {c : Callee n}
  {slot : U64} {v r t s g : Ref n} {xs : List (Ref n)} {fields : Bytes}

/-- Both withdrawal shapes bind the sponsor that signed to the bytes accepted by the receipt. -/
theorem Withdrawn.sponsor_bound (x : Withdrawn w l slot v r t s) :
    s.signer = true ∧
    CanonicalSigned (.withdraw x.loaded.scope (w.addr s.idx) (w.addr r.idx)
      x.amount x.nonce x.expiry) x.message.val ∧
    signed w (l t.idx) x.loaded.record.key x.message.val = .ok true :=
  ⟨x.sponsorSigner, .withdraw x.message_eq, x.signed_true⟩

/-- Authorization binds the signing third account to the accepted plan request. -/
theorem Authorized.sponsor_bound (x : Authorized w l slot v t s) :
    s.signer = true ∧ CanonicalSigned (.plan x.loaded.scope (w.addr s.idx)
      x.nonce x.expiry x.head) x.message.val ∧
    signed w (l t.idx) x.loaded.record.key x.message.val = .ok true :=
  ⟨x.sponsorSigner, .plan x.message_eq, x.signed_true⟩

/-- Execute binds the signing fourth account to the accepted header and resolved call suffix. -/
theorem Executed.sponsor_bound (x : Executed w c l slot v t g s xs fields) :
    let suffix := executeSuffix w x.flags x.callMetas ++ x.request.data
    s.signer = true ∧ CanonicalSigned (.execute x.loaded.scope (w.addr s.idx)
      x.request.nonce x.request.expiry (w.addr g.idx) x.request.count suffix)
        (x.header.val ++ suffix) ∧
    signed w (l t.idx) x.loaded.record.key (x.header.val ++ suffix) = .ok true :=
  ⟨x.sponsorSigner, .execute x.header_eq _, by simpa only [List.append_assoc] using
    x.signed_invocation⟩

/-- The same request bytes cannot decode as a canonical request for another sponsor. -/
theorem canonical_other_sponsor {a b : SignedRequest} {bytes : Bytes}
    (valid : CanonicalSigned a bytes) (different : a.sponsor ≠ b.sponsor) :
    ¬ CanonicalSigned b bytes := fun other =>
  different (congrArg SignedRequest.sponsor (canonical_signed_injective valid other rfl))

/-- With both collision alternatives excluded, the same receipt and key refuse another sponsor. -/
theorem signed_other_sponsor_refused {a b : SignedRequest} {one two : Bytes}
    {cell : Cell} {key : Addr} (layout : ReceiptLayout w.crypto)
    (first : CanonicalSigned a one) (other : CanonicalSigned b two)
    (different : a.sponsor ≠ b.sponsor) (accepted : signed w cell key one = .ok true)
    (requestHash : ¬ HashCollision w.crypto one two)
    (frameHash : ¬ HashCollision w.crypto
      (frame basalt_core.WALLET_CONTEXT.val (w.crypto.sha256 one).val)
      (frame basalt_core.WALLET_CONTEXT.val (w.crypto.sha256 two).val)) :
    signed w cell key two ≠ .ok true := by
  intro used
  exact (signed_request_crossing layout first other
    (fun h => different (congrArg SignedRequest.sponsor h)) accepted used).elim requestHash frameHash

end Basalt.Shell

namespace Basalt.EntryLedger

open Shell

/-- A successful three-account raw withdrawal pays its signing recipient, debits the vault by
the same amount, and preserves every other complete cell. -/
theorem raw_withdraw_self_effects {n : Nat} {w : World n} {c : Callee n} {o : Oracle w c}
    {l out : Ledger n} {slot : U64} {v s t : Ref n} {accounts : Slice (Ref n)}
    {wire : Slice U8} {fields : Bytes} (roles : accounts.val = [v,s,t])
    (payload : wire.val = 1#u8 :: fields) (accepted : raw w o l slot accounts wire = .ok out) :
    ∃ x : Withdrawn w l slot v s t s,
      out = x.ledger ∧ s.signer = true ∧
      (out v.idx).lamports.val + x.amount.val = (l v.idx).lamports.val ∧
      (out s.idx).lamports.val = (l s.idx).lamports.val + x.amount.val ∧
      (out s.idx) = { l s.idx with lamports := x.paid.recipient_lamports } ∧
      ∀ i, i ≠ v.idx → i ≠ s.idx → out i = l i := by
  rw [raw_eq_dispatch, roles, payload] at accepted
  by_cases distinct : ([v,s,t].map Ref.idx).Nodup
  · have bound : 0 < ([v,s,t] : List (Ref n)).length ∧
        ([v,s,t] : List (Ref n)).length ≤ maxAccounts := by
      change 0 < 3 ∧ 3 ≤ 64
      decide
    have sep : v.idx ≠ s.idx := fun h =>
      (List.nodup_cons.mp distinct).1 (by simp [h])
    cases handler : walletWithdraw w l slot v s t s fields with
    | error e =>
      simp only [Shell.dispatch, Shell.run, check, dite_eq_left bound, dite_eq_left distinct,
        Bind.bind, Except.bind, show (1#u8).val = 1 from rfl, Shell.route, handler] at accepted
      cases accepted
    | ok x =>
      have same : x.ledger = out := by
        simpa only [Shell.dispatch, Shell.run, check, dite_eq_left bound, dite_eq_left distinct,
          Bind.bind, Except.bind, show (1#u8).val = 1 from rfl, Shell.route, handler,
          pure, Except.pure, Success.ledger, Except.ok.injEq] using accepted
      subst out
      exact ⟨x, rfl, x.sponsorSigner, (x.balances sep).1, (x.balances sep).2.1,
        paymentLedger_recipient .., fun i hv hs => paymentLedger_frame _ _ _ _ _ i hv hs⟩
  · rw [Shell.dispatch, run_repeated_refused _ _ distinct] at accepted
    cases accepted

end Basalt.EntryLedger
