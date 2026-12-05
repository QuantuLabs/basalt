/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellLoad
import Basalt.ShellStorage

/-! # Withdrawal authorization and claim account handlers

Models withdrawal, plan authorization and claim by composing field parsing, loaded vaults,
extracted decisions and storage equations. Certificates expose receipt authentication for signed
actions, and decoded output, paired balances and conservation for payments between distinct
vault and recipient indices.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {l : Ledger n} {slot : U64}
  {vault recipient receipt sponsor : Ref n}

/-- The three exact little-endian words in Rust withdraw fields. -/
def withdrawFields (fields : Bytes) : Res (U64 × U64 × U64) := do
  let (amount, rest) ← word fields
  let (nonce, rest) ← word rest
  let (expiry, rest) ← word rest
  let _ ← check (rest = []) .instruction
  return (amount, nonce, expiry)

/-- Rent is read at the original allocation, before storing a payment. -/
def paymentAt (w : World n) (l : Ledger n) (vault recipient : Ref n)
    (amount nonce : U64) : Payment :=
  ⟨amount, nonce, (l recipient.idx).lamports, w.rent (l vault.idx).data.length⟩

/-- Rust store, then vault lamports, then recipient lamports. -/
def paymentLedger (l : Ledger n) (vault recipient : Ref n) (paid : Paid)
    (data : Slice U8) : Ledger n :=
  put (put l vault.idx { l vault.idx with data := data, lamports := paid.vault.lamports })
    recipient.idx { l recipient.idx with lamports := paid.recipient_lamports }

/-- Evidence retained after a successful modeled withdrawal. -/
structure Withdrawn (w : World n) (l : Ledger n) (slot : U64)
    (vault recipient receipt sponsor : Ref n) where
  fields : Bytes
  amount : U64
  nonce : U64
  expiry : U64
  parsed : withdrawFields fields = .ok (amount, nonce, expiry)
  writable : vault.writable = true ∧ recipient.writable = true ∧ (l recipient.idx).executable = false
  sponsorSigner : sponsor.signer = true
  loaded : Loaded w l vault.idx
  message : Aeneas.Std.Array U8 233#usize
  message_eq : withdraw_message loaded.scope (w.addr sponsor.idx) (w.addr recipient.idx) amount nonce expiry = .ok message
  verified : Bool
  signed_eq : signed w (l receipt.idx) loaded.record.key message.val = .ok verified
  paid : Paid
  decision_eq : withdraw loaded.vault (paymentAt w l vault recipient amount nonce)
    expiry slot verified = .ok (.Ok paid)
  signed_true : signed w (l receipt.idx) loaded.record.key message.val = .ok true
  data : Slice U8
  encode_eq : encode (l vault.idx).data paid.vault = .ok (true, data)

/-- Applies a successful withdrawal to its vault and recipient cells. -/
def Withdrawn.ledger (x : Withdrawn w l slot vault recipient receipt sponsor) : Ledger n :=
  paymentLedger l vault recipient x.paid x.data

/-- The withdrawal certificate records the verified message, vault bytes and both balances. -/
def walletWithdraw (w : World n) (l : Ledger n) (slot : U64)
    (vault recipient receipt sponsor : Ref n) (fields : Bytes) : Res (Withdrawn w l slot vault recipient receipt sponsor) := do
  let f ← observe (withdrawFields fields)
  let amount := f.val.1
  let nonce := f.val.2.1
  let expiry := f.val.2.2
  let writable ← check (vault.writable = true ∧ recipient.writable = true ∧
    (l recipient.idx).executable = false) .argument
  let sponsorSigner ← check (sponsor.signer = true) .signer
  let loaded ← load w l vault.idx
  let message ← extracted (withdraw_message loaded.scope (w.addr sponsor.idx) (w.addr recipient.idx) amount nonce expiry)
  let payment := paymentAt w l vault recipient amount nonce
  let answer ← observe (signed w (l receipt.idx) loaded.record.key message.val.val)
  let paid ← decision (withdraw loaded.vault payment
    expiry slot answer.val)
  let data ← store (l vault.idx).data paid.val.vault
  let facts := Basalt.wallet_withdraw_success _ _ _ _ _ _ paid.property
  return {
    fields := fields, amount := amount, nonce := nonce, expiry := expiry,
    parsed := f.property, writable := writable.down, sponsorSigner := sponsorSigner.down,
    loaded := loaded, message := message.val, message_eq := message.property,
    verified := answer.val, signed_eq := answer.property, paid := paid.val,
    decision_eq := paid.property,
    signed_true := answer.property.trans (congrArg Except.ok facts.authorized),
    data := data.val, encode_eq := data.property }

/-- Evidence retained after a successful modeled plan authorization. -/
structure Authorized (w : World n) (l : Ledger n) (slot : U64) (vault receipt sponsor : Ref n) where
  fields : Bytes
  nonce : U64
  expiry : U64
  head : Addr
  parsed : planFields fields = .ok (nonce, expiry, head)
  writable : vault.writable = true
  sponsorSigner : sponsor.signer = true
  loaded : Loaded w l vault.idx
  message : Aeneas.Std.Array U8 221#usize
  message_eq : plan_message loaded.scope (w.addr sponsor.idx) nonce expiry head = .ok message
  verified : Bool
  signed_eq : signed w (l receipt.idx) loaded.record.key message.val = .ok verified
  next : Vault
  decision_eq : authorize loaded.vault nonce expiry head slot (w.rent 121) verified = .ok (.Ok next)
  signed_true : signed w (l receipt.idx) loaded.record.key message.val = .ok true
  data : Slice U8
  encode_eq : encode (storeInput (l vault.idx).data true next) next = .ok (true, data)

/-- Applies the authorized plan to its vault cell. -/
def Authorized.ledger (x : Authorized w l slot vault receipt sponsor) : Ledger n :=
  put l vault.idx { l vault.idx with data := x.data }

/-- The authorization certificate includes the installed head and any vault growth. -/
def walletAuthorize (w : World n) (l : Ledger n) (slot : U64)
    (vault receipt sponsor : Ref n) (fields : Bytes) : Res (Authorized w l slot vault receipt sponsor) := do
  let f ← observe (planFields fields)
  let nonce := f.val.1
  let expiry := f.val.2.1
  let head := f.val.2.2
  let writable ← check (vault.writable = true) .argument
  let sponsorSigner ← check (sponsor.signer = true) .signer
  let loaded ← load w l vault.idx
  let message ← extracted (plan_message loaded.scope (w.addr sponsor.idx) nonce expiry head)
  let answer ← observe (signed w (l receipt.idx) loaded.record.key message.val.val)
  let next ← decision (authorize loaded.vault nonce expiry head slot (w.rent 121) answer.val)
  let data ← store (storeInput (l vault.idx).data true next.val) next.val
  let facts := Basalt.wallet_authorize_success _ _ _ _ _ _ _ _ next.property
  return {
    fields := fields, nonce := nonce, expiry := expiry, head := head,
    parsed := f.property, writable := writable.down, sponsorSigner := sponsorSigner.down,
    loaded := loaded, message := message.val, message_eq := message.property,
    verified := answer.val, signed_eq := answer.property, next := next.val,
    decision_eq := next.property,
    signed_true := answer.property.trans (congrArg Except.ok facts.authorized),
    data := data.val, encode_eq := data.property }

/-- Evidence retained after a successful modeled plan claim. -/
structure Claimed (w : World n) (l : Ledger n) (slot : U64) (vault recipient : Ref n) where
  fields : Bytes
  amount : U64
  nonce : U64
  next : Addr
  parsed : planFields fields = .ok (amount, nonce, next)
  writable : vault.writable = true ∧ recipient.writable = true ∧ (l recipient.idx).executable = false
  loaded : Loaded w l vault.idx
  message : Aeneas.Std.Array U8 228#usize
  message_eq : pay_message loaded.scope (w.addr recipient.idx) amount nonce loaded.vault.expiry next = .ok message
  paid : Paid
  decision_eq : claim loaded.vault (paymentAt w l vault recipient amount nonce) next slot
    (w.crypto.sha256 message.val) = .ok (.Ok paid)
  data : Slice U8
  encode_eq : encode (l vault.idx).data paid.vault = .ok (true, data)

/-- Applies a successful claim to the vault and recipient cells. -/
def Claimed.ledger (x : Claimed w l slot vault recipient) : Ledger n :=
  paymentLedger l vault recipient x.paid x.data

/-- The claim certificate retains the payment link, successor and committed balances. -/
def walletClaim (w : World n) (l : Ledger n) (slot : U64)
    (vault recipient : Ref n) (fields : Bytes) : Res (Claimed w l slot vault recipient) := do
  let f ← observe (planFields fields)
  let amount := f.val.1
  let nonce := f.val.2.1
  let next := f.val.2.2
  let writable ← check (vault.writable = true ∧ recipient.writable = true ∧
    (l recipient.idx).executable = false) .argument
  let loaded ← load w l vault.idx
  let message ← extracted (pay_message loaded.scope (w.addr recipient.idx) amount nonce loaded.vault.expiry next)
  let payment := paymentAt w l vault recipient amount nonce
  let paid ← decision (claim loaded.vault payment next slot
    (w.crypto.sha256 message.val.val))
  let data ← store (l vault.idx).data paid.val.vault
  return {
    fields := fields, amount := amount, nonce := nonce, next := next,
    parsed := f.property, writable := writable.down,
    loaded := loaded, message := message.val, message_eq := message.property,
    paid := paid.val, decision_eq := paid.property, data := data.val, encode_eq := data.property }

/-- The successful account certificate satisfies the corresponding extracted core success facts. -/
theorem Withdrawn.core (x : Withdrawn w l slot vault recipient receipt sponsor) :
    Basalt.WalletWithdrawFacts x.loaded.vault (paymentAt w l vault recipient x.amount x.nonce)
      x.expiry slot x.verified x.paid :=
  Basalt.wallet_withdraw_success _ _ _ _ _ _ x.decision_eq

/-- The successful account certificate satisfies the corresponding extracted core success facts. -/
theorem Authorized.core (x : Authorized w l slot vault receipt sponsor) :
    Basalt.WalletAuthorizeFacts x.loaded.vault x.nonce x.expiry x.head slot
      (w.rent 121) x.verified x.next :=
  Basalt.wallet_authorize_success _ _ _ _ _ _ _ _ x.decision_eq

theorem Claimed.core (x : Claimed w l slot vault recipient) :
    Basalt.WalletClaimFacts x.loaded.vault (paymentAt w l vault recipient x.amount x.nonce)
      x.next slot (w.crypto.sha256 x.message.val) x.paid :=
  Basalt.wallet_claim_success _ _ _ _ _ _ x.decision_eq

theorem paymentLedger_vault (l : Ledger n) (vault recipient : Ref n) (paid : Paid)
    (data : Slice U8) (distinct : vault.idx ≠ recipient.idx) :
    paymentLedger l vault recipient paid data vault.idx =
      { l vault.idx with data := data, lamports := paid.vault.lamports } := by
  simp [paymentLedger, distinct]

theorem paymentLedger_recipient (l : Ledger n) (vault recipient : Ref n) (paid : Paid)
    (data : Slice U8) :
    paymentLedger l vault recipient paid data recipient.idx =
      { l recipient.idx with lamports := paid.recipient_lamports } := by
  simp [paymentLedger]

theorem paymentLedger_frame (l : Ledger n) (vault recipient : Ref n) (paid : Paid)
    (data : Slice U8) (i : Fin n) (hv : i ≠ vault.idx) (hr : i ≠ recipient.idx) :
    paymentLedger l vault recipient paid data i = l i := by
  simp [paymentLedger, hv, hr]

private theorem total_put_balance (l : Ledger n) (i : Fin n) (c : Cell) :
    total (put l i c) + (l i).lamports.val = total l + c.lamports.val := by
  have old := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun j => (l j).lamports.val) (Finset.mem_univ i)
  have fresh := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun j => (put l i c j).lamports.val) (Finset.mem_univ i)
  have frame : (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (put l i c j).lamports.val) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (l j).lamports.val := by
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (fun x : Cell => x.lamports.val)
      (put_other l i j c (Finset.ne_of_mem_erase hj))
  simp only [put_here] at fresh
  unfold total
  omega

theorem paymentLedger_total (l : Ledger n) (vault recipient : Ref n) (paid : Paid)
    (data : Slice U8) (distinct : vault.idx ≠ recipient.idx)
    (balance : paid.vault.lamports.val + paid.recipient_lamports.val =
      (l vault.idx).lamports.val + (l recipient.idx).lamports.val) :
    total (paymentLedger l vault recipient paid data) = total l := by
  have first := total_put_balance l vault.idx
    { l vault.idx with data := data, lamports := paid.vault.lamports }
  change total (put l vault.idx { l vault.idx with data := data, lamports := paid.vault.lamports }) +
    (l vault.idx).lamports.val = total l + paid.vault.lamports.val at first
  have second := total_put_balance
    (put l vault.idx { l vault.idx with data := data, lamports := paid.vault.lamports })
    recipient.idx { l recipient.idx with lamports := paid.recipient_lamports }
  simp only [put_other _ _ _ _ (Ne.symm distinct)] at second
  change total (paymentLedger l vault recipient paid data) + (l recipient.idx).lamports.val =
    total (put l vault.idx { l vault.idx with data := data, lamports := paid.vault.lamports }) +
      paid.recipient_lamports.val at second
  omega

/-- Successful signed action evidence identifies Basalt ownership of its receipt and the accepted key/binding proof for the canonical message digest. -/
theorem Withdrawn.authentication (x : Withdrawn w l slot vault recipient receipt sponsor) :
    (l receipt.idx).owner = w.program ∧
      ∃ b, w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 x.message.val).val = some b ∧
        w.crypto.proves (l receipt.idx).data x.loaded.record.key b = true :=
  Basalt.Shell.signed_true x.signed_true

/-- Successful signed action evidence identifies Basalt ownership of its receipt and the accepted key/binding proof for the canonical message digest. -/
theorem Authorized.authentication (x : Authorized w l slot vault receipt sponsor) :
    (l receipt.idx).owner = w.program ∧
      ∃ b, w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 x.message.val).val = some b ∧
        w.crypto.proves (l receipt.idx).data x.loaded.record.key b = true :=
  Basalt.Shell.signed_true x.signed_true

/-- With distinct vault and recipient indices, the updated withdrawal record decodes with the new nonce and preserves its enrollment identity. -/
theorem Withdrawn.decoded (x : Withdrawn w l slot vault recipient receipt sponsor)
    (distinct : vault.idx ≠ recipient.idx) :
    decode (x.ledger vault.idx).data = .ok (some { x.loaded.record with
      nonce := x.paid.vault.nonce, extended := x.paid.vault.extended,
      head := x.paid.vault.head, expiry := x.paid.vault.expiry }) := by
  have enc : encode (storeInput (l vault.idx).data false x.paid.vault) x.paid.vault =
      .ok (true, x.data) := by simpa [storeInput] using x.encode_eq
  have read := (store_readback _ _ _ _ false x.loaded.decoded enc
    (Basalt.wallet_withdraw_base _ _ _ _ _ _ x.decision_eq)).1
  simpa only [Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ distinct] using read

/-- The installed vault decodes to the authorized nonce, head, expiry and allocation while retaining its enrollment identity. -/
theorem Authorized.decoded (x : Authorized w l slot vault receipt sponsor) :
    decode (x.ledger vault.idx).data = .ok (some { x.loaded.record with
      nonce := x.next.nonce, extended := x.next.extended,
      head := x.next.head, expiry := x.next.expiry }) := by
  have enc : encode (storeInput (l vault.idx).data true x.next) x.next =
      .ok (true, x.data) := x.encode_eq
  have read := (store_readback _ _ _ _ true x.loaded.decoded enc
    (Basalt.wallet_authorize_base _ _ _ _ _ _ _ _ x.decision_eq)).1
  simpa only [Authorized.ledger, put_here] using read

theorem Claimed.decoded (x : Claimed w l slot vault recipient)
    (distinct : vault.idx ≠ recipient.idx) :
    decode (x.ledger vault.idx).data = .ok (some { x.loaded.record with
      nonce := x.paid.vault.nonce, extended := x.paid.vault.extended,
      head := x.paid.vault.head, expiry := x.paid.vault.expiry }) := by
  have enc : encode (storeInput (l vault.idx).data false x.paid.vault) x.paid.vault =
      .ok (true, x.data) := by simpa [storeInput] using x.encode_eq
  have read := (store_readback _ _ _ _ false x.loaded.decoded enc
    (Basalt.wallet_claim_base _ _ _ _ _ _ x.decision_eq)).1
  simpa only [Claimed.ledger, paymentLedger_vault _ _ _ _ _ distinct] using read

/-- Given Withdrawn and distinct vault/recipient indices, the exit vault plus amount equals its old
balance, recipient receives that exact amount, and the vault remains positive and covers modeled
rent for its input allocation length. -/
theorem Withdrawn.balances (x : Withdrawn w l slot vault recipient receipt sponsor)
    (distinct : vault.idx ≠ recipient.idx) :
    (x.ledger vault.idx).lamports.val + x.amount.val = (l vault.idx).lamports.val ∧
    (x.ledger recipient.idx).lamports.val = (l recipient.idx).lamports.val + x.amount.val ∧
    0 < (x.ledger vault.idx).lamports.val ∧
    (w.rent (l vault.idx).data.length).val ≤ (x.ledger vault.idx).lamports.val := by
  have f := x.core.paid
  simpa only [Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ distinct,
    paymentLedger_recipient, paymentAt, Loaded.vault] using ⟨f.spent, f.credited, f.retained, f.rent⟩

/-- Given Claimed and distinct vault/recipient indices, the exit vault plus amount equals its old
balance, recipient receives that exact amount, and the vault remains positive and covers modeled
rent for its input allocation length. -/
theorem Claimed.balances (x : Claimed w l slot vault recipient)
    (distinct : vault.idx ≠ recipient.idx) :
    (x.ledger vault.idx).lamports.val + x.amount.val = (l vault.idx).lamports.val ∧
    (x.ledger recipient.idx).lamports.val = (l recipient.idx).lamports.val + x.amount.val ∧
    0 < (x.ledger vault.idx).lamports.val ∧
    (w.rent (l vault.idx).data.length).val ≤ (x.ledger vault.idx).lamports.val := by
  have f := x.core.paid
  simpa only [Claimed.ledger, paymentLedger_vault _ _ _ _ _ distinct,
    paymentLedger_recipient, paymentAt, Loaded.vault] using ⟨f.spent, f.credited, f.retained, f.rent⟩

/-- With distinct vault and recipient indices, withdrawal conserves total ledger lamports. -/
theorem Withdrawn.total (x : Withdrawn w l slot vault recipient receipt sponsor)
    (distinct : vault.idx ≠ recipient.idx) : total x.ledger = total l := by
  apply paymentLedger_total _ _ _ _ _ distinct
  exact Basalt.wallet_withdraw_conservation _ _ _ _ _ _ x.decision_eq

theorem Claimed.total (x : Claimed w l slot vault recipient)
    (distinct : vault.idx ≠ recipient.idx) : total x.ledger = total l := by
  apply paymentLedger_total _ _ _ _ _ distinct
  exact Basalt.wallet_claim_conservation _ _ _ _ _ _ x.decision_eq

/-- Successful plan authorization preserves every account balance. -/
theorem Authorized.balances (x : Authorized w l slot vault receipt sponsor) (i : Fin n) :
    (x.ledger i).lamports = (l i).lamports := by
  by_cases hi : i = vault.idx
  · subst i; simp [Authorized.ledger]
  · simp [Authorized.ledger, hi]

/-- Successful plan authorization conserves total finite-ledger lamports. -/
theorem Authorized.total (x : Authorized w l slot vault receipt sponsor) : total x.ledger = total l := by
  unfold Basalt.Shell.total
  apply Finset.sum_congr rfl
  intro i _
  rw [x.balances]

end Basalt.Shell
