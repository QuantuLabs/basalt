/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Shell
import Basalt.ShellAuth

/-! # Successful instruction effects and authority

Proves lamport conservation and, for other program-owned decodable vaults, unchanged owner and
data with nondecreasing balances. Under receipt integrity, layout and soundness premises, a
successful noninitialization action that changes an owned vault's data, debits it or lends its
signer identifies that active vault and its signature or plan authority.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {c : Callee n} {l : Ledger n} {slot : U64}

private theorem payment_outside {v r : Ref n} {paid : Paid} {bytes : Slice U8} {i : Fin n}
    (away : i ≠ v.idx) (credit : (l r.idx).lamports.val ≤ paid.recipient_lamports.val) :
    let t := paymentLedger l v r paid bytes
    (t i).owner = (l i).owner ∧ (t i).data = (l i).data ∧ (l i).lamports.val ≤ (t i).lamports.val := by
  by_cases payee : i = r.idx
  · subst i
    exact by simpa [paymentLedger] using credit
  · simp [paymentLedger, payee, away]

/-- At every other existing vault the complete byte slice and owner survive. Lamports may be
credited, including by the callee. Initialization is covered only as an operation on other vaults. -/
theorem Success.outside_vault (x : Success w c l slot) (i : Fin n)
    (owned : (l i).owner = w.program) (decodable : ∃ rec, decode (l i).data = .ok (some rec))
    (away : x.active ≠ some i) :
    (x.ledger i).owner = (l i).owner ∧ (x.ledger i).data = (l i).data ∧
      (l i).lamports.val ≤ (x.ledger i).lamports.val := by
  cases x with
  | @init p v s distinct x =>
    have hv : i ≠ v.idx := by
      intro eq; subst i
      exact w.program_distinct (owned.symm.trans x.empty_vault.1)
    by_cases hp : i = p.idx
    · subst i
      have z : x.topup.val = 0 := by
        by_contra hn
        exact w.program_distinct (owned.symm.trans (x.transfer.source (by omega)).1)
      have spent := x.transfer.spent
      simp only [Success.ledger, x.payer_effect distinct, Initialized.payerCell, true_and]
      omega
    · simp [Success.ledger, x.frame i hp hv]
  | @withdraw v r t sponsor distinct x =>
    have hv : i ≠ v.idx := fun h => away (by simp [Success.active, h])
    apply payment_outside hv
    have hc := x.core.paid.credited
    change x.paid.recipient_lamports.val = (l r.idx).lamports.val + x.amount.val at hc
    omega
  | @authorize v t sponsor x =>
    have hv : i ≠ v.idx := fun h => away (by simp [Success.active, h])
    simp [Success.ledger, Authorized.ledger, hv]
  | @claim v r distinct x =>
    have hv : i ≠ v.idx := fun h => away (by simp [Success.active, h])
    apply payment_outside hv
    have hc := x.core.paid.credited
    change x.paid.recipient_lamports.val = (l r.idx).lamports.val + x.amount.val at hc
    omega
  | @execute v t g sponsor extras fields x =>
    have hv : i ≠ v.idx := fun h => away (by simp [Success.active, h])
    have hd := x.basalt_other i owned hv
    exact ⟨hd.1, hd.2, x.owned_nondecrease i owned⟩
  | @receipt s r distinct x =>
    have hd := x.vault_unchanged i decodable
    refine ⟨hd.1, hd.2, ?_⟩
    have hr : i ≠ r.idx := by
      intro eq; subst i
      exact x.target_not_decodable decodable
    by_cases hs : i = s.idx
    · subst i
      have h := x.balances distinct
      cases hk : x.kind <;> simp only [hk] at h
      all_goals first | exact Nat.le_of_eq (congrArg UScalar.val h.1.symm)
                      | exact h.1.symm ▸ Nat.le_add_right _ _
    · simp [Success.ledger, x.others i hs hr]

/-- Every successful shell instruction preserves the total balance of the finite account ledger. -/
theorem Success.conserved (x : Success w c l slot) : total x.ledger = total l := by
  cases x with
  | init d x => exact x.total d
  | withdraw d x => exact x.total d
  | authorize x => exact x.total
  | claim d x => exact x.total d
  | execute x => exact x.conservation
  | receipt d x => exact x.conservation d

/-- Successful wallet actions expose their checked nonce and expiry, using the loaded expiry for
claims and no terms for initialization or receipt operations. -/
def Success.terms : Success w c l slot → Option (U64 × U64)
  | .withdraw _ x => some (x.nonce,x.expiry)
  | .authorize x => some (x.nonce,x.expiry)
  | .claim _ x => some (x.nonce,x.loaded.record.expiry)
  | .execute x => some (x.request.nonce,x.request.expiry)
  | .init .. | .receipt .. => none

/-- An active wallet instruction consumes the current nonce under a live expiry. -/
theorem Success.nonce_expiry (x : Success w c l slot) {i : Fin n} (active : x.active = some i) :
    ∃ before after nonce expiry, decode (l i).data = .ok (some before) ∧
      decode (x.ledger i).data = .ok (some after) ∧ x.terms = some (nonce,expiry) ∧
      nonce = before.nonce ∧ after.nonce.val = before.nonce.val + 1 ∧ expiry ≠ 0#u64 ∧ slot ≤ expiry := by
  cases x with
  | init | receipt => cases active
  | withdraw d x =>
    cases active
    exact ⟨_, _, _, _, x.loaded.decoded, x.decoded d, rfl, x.core.paid.current,
      x.core.paid.advanced, x.core.live⟩
  | authorize x =>
    cases active
    exact ⟨_, _, _, _, x.loaded.decoded, x.decoded, rfl, x.core.current, x.core.advanced, x.core.live⟩
  | claim d x =>
    cases active
    exact ⟨_, _, _, _, x.loaded.decoded, x.decoded d, rfl, x.core.paid.current,
      x.core.paid.advanced, x.core.live⟩
  | execute x =>
    cases active
    exact ⟨_, _, _, _, x.loaded.decoded, x.decoder, rfl, x.core_facts.current,
      x.core_facts.advanced, x.core_facts.live⟩

/-- An invoked entry requests a signer privilege absent from its outer reference. -/
def Success.lends (x : Success w c l slot) (i : Fin n) : Prop :=
  match x with
  | .execute e => ∃ m ∈ e.callMetas.entries,
      m.outer.idx = i ∧ m.signer = true ∧ m.outer.signer = false
  | _ => False

/-- Only the active vault can supply a signer privilege missing from the outer reference. -/
theorem Success.active_of_lends (x : Success w c l slot) {i : Fin n} (grant : x.lends i) :
    x.active = some i := by
  cases x with
  | execute e =>
    obtain ⟨m, member, idx, requested, outer⟩ := grant
    have vault := ((e.invoked.permitted.privileges m member).2 requested).resolve_left
      (by simp [outer])
    exact congrArg some (vault.symm.trans idx)
  | init | withdraw | authorize | claim | receipt => cases grant

/-- A wallet-context signature verifies the request digest under the given key, or a valid
signature supplies a distinct frame with the same binding and hash. -/
def SignedEvidence (crypto : Crypto) (key : Addr) (msg : Bytes) : Prop :=
  (∃ sig, crypto.slhVerify key WALLET_CONTEXT.val (crypto.sha256 msg).val sig = true) ∨
    AttestedCollision crypto key msg

/-- For withdrawal, authorization, and execution, wallet authority requires canonical action bytes
and either an accepted signature for their digest under the enrolled key in the wallet context or
attested framing collision evidence, while claims require a nonzero head matching the canonical
payment hash at the loaded expiry. -/
def Success.authority : Success w c l slot → Prop
  | .withdraw (r := r) (s := s) _ x =>
    s.signer = true ∧
    CanonicalSigned (.withdraw x.loaded.scope (w.addr s.idx) (w.addr r.idx) x.amount x.nonce x.expiry) x.message.val ∧
    SignedEvidence w.crypto x.loaded.record.key x.message.val
  | .authorize (s := s) x =>
    s.signer = true ∧
    CanonicalSigned (.plan x.loaded.scope (w.addr s.idx) x.nonce x.expiry x.head) x.message.val ∧
    SignedEvidence w.crypto x.loaded.record.key x.message.val
  | .execute (g := g) (s := s) x =>
    let suffix := executeSuffix w x.flags x.callMetas ++ x.request.data
    s.signer = true ∧
    CanonicalSigned (.execute x.loaded.scope (w.addr s.idx) x.request.nonce x.request.expiry
      (w.addr g.idx) x.request.count suffix) (x.header.val ++ suffix) ∧
    SignedEvidence w.crypto x.loaded.record.key (x.header.val ++ suffix)
  | .claim (r := r) _ x =>
    pay_message x.loaded.scope (w.addr r.idx) x.amount x.nonce x.loaded.record.expiry x.next = .ok x.message ∧
    x.loaded.record.head ≠ Basalt.zeroHead ∧ x.loaded.record.head = w.crypto.sha256 x.message.val
  | .init .. | .receipt .. => False

/-- For an active successful instruction, input receipt integrity, layout and soundness establish canonical authority and the explicit signature/collision alternatives. -/
theorem Success.active_authority (x : Success w c l slot) {i : Fin n}
    (active : x.active = some i) (integrity : Integrity w.crypto w.program l)
    (layout : ReceiptLayout w.crypto) (sound : ReceiptSound w.crypto) : x.authority := by
  cases x with
  | init | receipt => cases active
  | withdraw d x => exact ⟨x.sponsorSigner, .withdraw x.message_eq, signed_valid_or_collision integrity layout sound x.signed_true⟩
  | authorize x => exact ⟨x.sponsorSigner, .plan x.message_eq, signed_valid_or_collision integrity layout sound x.signed_true⟩
  | claim d x => exact ⟨x.message_eq, x.core.active, x.core.committed⟩
  | execute x =>
    exact ⟨x.sponsorSigner, .execute x.header_eq _, signed_valid_or_collision integrity layout sound
      (by simpa only [List.append_assoc] using x.signed_invocation)⟩

/-- For an instruction following enrollment, a debit, a change to the vault data, or delegation of its
PDA signature selects this vault's wallet operation. Foreign incoming credits are permitted. -/
theorem account_authorization (x : Success w c l slot) (i : Fin n)
    (_walletOrReceipt : x.opcode ≠ 0) (owned : (l i).owner = w.program)
    (decodable : ∃ rec, decode (l i).data = .ok (some rec))
    (effect : (x.ledger i).data ≠ (l i).data ∨
      (x.ledger i).lamports.val < (l i).lamports.val ∨ x.lends i)
    (integrity : Integrity w.crypto w.program l) (layout : ReceiptLayout w.crypto)
    (sound : ReceiptSound w.crypto) : x.active = some i ∧ x.authority := by
  have act : x.active = some i := by
    by_contra away
    have h := x.outside_vault i owned decodable away
    rcases effect with bytes | debit | signedCpi
    · exact bytes h.2.1
    · exact (Nat.not_lt_of_ge h.2.2) debit
    · exact away (x.active_of_lends signedCpi)
  exact ⟨act, x.active_authority act integrity layout sound⟩

end Basalt.Shell
