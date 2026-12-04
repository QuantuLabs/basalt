/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.WalletPlans

/-! # Wallet refusal and balance consequences

Derives wrong-nonce, replay, expiry and empty-plan refusals together with arithmetic
conservation and retained rent bounds from the wallet success contracts. States the
base-allocation invariant used by generic codec readback, including the impossible base-output
branch of successful claims.
-/

open Aeneas Aeneas.Std Aeneas.Std.Result basalt_core
namespace Basalt
/-- A total Rust decision such as `withdraw` returns a refusal when success is impossible. The
runtime applies rollback. -/
theorem wallet_refusal_of_no_success {α : Type} (r : Result (core.result.Result α Refusal))
    (total : ∃ x, r = .ok x) (no : ∀ x, r ≠ .ok (.Ok x)) :
    ∃ err, r = .ok (.Err err) := by
  obtain ⟨x,h⟩ := total
  cases x with
  | Err err => exact ⟨err,h⟩
  | Ok x => exact (no x h).elim
/-- Withdraw refuses a nonce different from the vault nonce for every slot and verification answer.
-/
theorem wallet_withdraw_wrong_nonce (v : Vault) (p : Payment) (e s : U64) (b : Bool)
    (wrong : p.nonce ≠ v.nonce) : ∃ err, withdraw v p e s b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_withdraw_total ..)
  intro out h
  exact wrong (wallet_withdraw_success v p e s b out h).paid.current
/-- Authorize refuses a nonce different from the vault nonce for every slot, expansion rent, head,
and verification answer. -/
theorem wallet_authorize_wrong_nonce (v : Vault) (n e : U64) (head : Array U8 32#usize)
    (s rent : U64) (b : Bool) (wrong : n ≠ v.nonce) :
    ∃ err, authorize v n e head s rent b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_authorize_total ..)
  intro out h
  exact wrong (wallet_authorize_success v n e head s rent b out h).current
/-- Execute refuses a nonce different from the vault nonce for every slot and verification answer.
-/
theorem wallet_execute_wrong_nonce (v : Vault) (n e s : U64) (b : Bool)
    (wrong : n ≠ v.nonce) : ∃ err, execute v n e s b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_execute_total ..)
  intro out h
  exact wrong (wallet_execute_success v n e s b out h).current
/-- Claim refuses a nonce different from the vault nonce for every slot and supplied payment link.
-/
theorem wallet_claim_wrong_nonce (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (wrong : p.nonce ≠ v.nonce) :
    ∃ err, claim v p next s link = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_claim_total ..)
  intro out h
  exact wrong (wallet_claim_success v p next s link out h).paid.current
/-- After a successful withdrawal, repeating that request against its resulting vault refuses at any
slot and with either verification answer. -/
theorem wallet_withdraw_replay (v : Vault) (p : Payment) (e s : U64) (b : Bool) (out : Paid)
    (h : withdraw v p e s b = .ok (.Ok out)) (now : U64) (signed : Bool) :
    ∃ err, withdraw out.vault p e now signed = .ok (.Err err) := by
  apply wallet_withdraw_wrong_nonce
  have f := (wallet_withdraw_success v p e s b out h).paid
  intro eq
  have := congrArg (fun (x : U64) => x.val) eq
  have := congrArg (fun (x : U64) => x.val) f.current
  have := f.advanced
  omega
/-- After successful authorization, repeating that request against its resulting vault refuses at
any slot and with either verification answer. -/
theorem wallet_authorize_replay (v : Vault) (n e : U64) (head : Array U8 32#usize)
    (s rent : U64) (b : Bool) (out : Vault)
    (h : authorize v n e head s rent b = .ok (.Ok out)) (now : U64) (signed : Bool) :
    ∃ err, authorize out n e head now rent signed = .ok (.Err err) := by
  apply wallet_authorize_wrong_nonce
  have f := wallet_authorize_success v n e head s rent b out h
  intro eq
  have := congrArg (fun (x : U64) => x.val) eq
  have := congrArg (fun (x : U64) => x.val) f.current
  have := f.advanced
  omega
/-- After successful execution, repeating that request against its resulting vault refuses at any
slot and with either verification answer. -/
theorem wallet_execute_replay (v : Vault) (n e s : U64) (b : Bool) (out : Vault)
    (h : execute v n e s b = .ok (.Ok out)) (now : U64) (signed : Bool) :
    ∃ err, execute out n e now signed = .ok (.Err err) := by
  apply wallet_execute_wrong_nonce
  have f := wallet_execute_success v n e s b out h
  intro eq
  have := congrArg (fun (x : U64) => x.val) eq
  have := congrArg (fun (x : U64) => x.val) f.current
  have := f.advanced
  omega
/-- After a successful claim, repeating that request against its resulting vault refuses at any slot
and with any supplied link. -/
theorem wallet_claim_replay (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid)
    (h : claim v p next s link = .ok (.Ok out)) (now : U64) (hash : Array U8 32#usize) :
    ∃ err, claim out.vault p next now hash = .ok (.Err err) := by
  apply wallet_claim_wrong_nonce
  have f := (wallet_claim_success v p next s link out h).paid
  intro eq
  have := congrArg (fun (x : U64) => x.val) eq
  have := congrArg (fun (x : U64) => x.val) f.current
  have := f.advanced
  omega
/-- Claim refuses every payment from a vault whose head is zero. -/
theorem wallet_claim_empty (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (empty : v.head = zeroHead) :
    ∃ err, claim v p next s link = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_claim_total ..)
  intro out h
  exact (wallet_claim_success v p next s link out h).active empty
/-- Rust settle — exact conservation over natural-number balances, no modular wrap. The caller
supplies balances and rent. -/
theorem wallet_paid_conservation (v : Vault) (p : Payment) (k c n : U64)
    (f : WalletPaidFacts v p k c n) : k.val + c.val = v.lamports.val + p.recipient_lamports.val := by
  have := f.spent
  have := f.credited
  omega

/-- Withdraw refuses when the requested expiry is zero or strictly earlier than the current slot. -/
theorem wallet_withdraw_expired (v : Vault) (p : Payment) (e s : U64) (b : Bool)
    (dead : e = 0#u64 ∨ e < s) : ∃ err, withdraw v p e s b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_withdraw_total ..)
  intro out h
  have f := (wallet_withdraw_success v p e s b out h).live
  rcases dead with zero | late
  · exact f.1 zero
  · exact (not_lt_of_ge f.2 late)
/-- Authorize refuses when the requested expiry is zero or strictly earlier than the current slot.
-/
theorem wallet_authorize_expired (v : Vault) (n e : U64) (head : Array U8 32#usize) (s rent : U64) (b : Bool)
    (dead : e = 0#u64 ∨ e < s) : ∃ err, authorize v n e head s rent b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_authorize_total ..)
  intro out h
  have f := (wallet_authorize_success v n e head s rent b out h).live
  rcases dead with zero | late
  · exact f.1 zero
  · exact (not_lt_of_ge f.2 late)
/-- Execute refuses when the requested expiry is zero or strictly earlier than the current slot. -/
theorem wallet_execute_expired (v : Vault) (n e s : U64) (b : Bool)
    (dead : e = 0#u64 ∨ e < s) : ∃ err, execute v n e s b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_execute_total ..)
  intro out h
  have f := (wallet_execute_success v n e s b out h).live
  rcases dead with zero | late
  · exact f.1 zero
  · exact (not_lt_of_ge f.2 late)
/-- Claim refuses when the stored expiry is zero or strictly earlier than the current slot. -/
theorem wallet_claim_expired (v : Vault) (p : Payment) (next : Array U8 32#usize) (s : U64) (link : Array U8 32#usize)
    (dead : v.expiry = 0#u64 ∨ v.expiry < s) : ∃ err, claim v p next s link = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_claim_total ..)
  intro out h
  have f := (wallet_claim_success v p next s link out h).live
  rcases dead with zero | late
  · exact f.1 zero
  · exact (not_lt_of_ge f.2 late)
/-- Withdraw refuses a zero amount, a debit at least as large as the vault balance, an exhausted
nonce, or an overflowing recipient credit. -/
theorem wallet_withdraw_arithmetic (v : Vault) (p : Payment) (e s : U64) (b : Bool)
    (bad : v.lamports.val ≤ p.amount.val ∨ U64.max ≤ v.nonce.val ∨
      U64.max < p.recipient_lamports.val + p.amount.val ∨ p.amount.val = 0) :
    ∃ err, withdraw v p e s b = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_withdraw_total ..)
  intro out h
  have f := (wallet_withdraw_success v p e s b out h).paid
  have := f.spent
  have := f.retained
  have := f.advanced
  have := f.credited
  have := f.positive
  have nb : out.vault.nonce.val < 18446744073709551616 := out.vault.nonce.hmax
  have cb : out.recipient_lamports.val < 18446744073709551616 := out.recipient_lamports.hmax
  simp only [U64.max_eq] at bad
  rcases bad with bad | bad | bad | bad <;> omega
/-- Claim refuses a zero amount, a debit at least as large as the vault balance, an exhausted nonce,
or an overflowing recipient credit. -/
theorem wallet_claim_arithmetic (v : Vault) (p : Payment) (next : Array U8 32#usize) (s : U64) (link : Array U8 32#usize)
    (bad : v.lamports.val ≤ p.amount.val ∨ U64.max ≤ v.nonce.val ∨
      U64.max < p.recipient_lamports.val + p.amount.val ∨ p.amount.val = 0) :
    ∃ err, claim v p next s link = .ok (.Err err) := by
  apply wallet_refusal_of_no_success _ (wallet_claim_total ..)
  intro out h
  have f := (wallet_claim_success v p next s link out h).paid
  have := f.spent
  have := f.retained
  have := f.advanced
  have := f.credited
  have := f.positive
  have nb : out.vault.nonce.val < 18446744073709551616 := out.vault.nonce.hmax
  have cb : out.recipient_lamports.val < 18446744073709551616 := out.recipient_lamports.hmax
  simp only [U64.max_eq] at bad
  rcases bad with bad | bad | bad | bad <;> omega
/-- Rust Vault base allocation stores neither plan head nor expiry; wrapper initialization is separate. -/
def WalletBaseInvariant (v : Vault) : Prop :=
  v.extended = false → v.head = zeroHead ∧ v.expiry = 0#u64
/-- Every successful withdrawal leaves any base-allocated output vault with zero head and expiry. -/
theorem wallet_withdraw_base (v : Vault) (p : Payment) (e s : U64) (b : Bool) (out : Paid)
    (h : withdraw v p e s b = .ok (.Ok out)) : WalletBaseInvariant out.vault := by
  have f := wallet_withdraw_success v p e s b out h
  intro _
  exact ⟨f.head,f.expiry⟩
/-- Every successful execution leaves any base-allocated output vault with zero head and expiry. -/
theorem wallet_execute_base (v : Vault) (n e s : U64) (b : Bool) (out : Vault)
    (h : execute v n e s b = .ok (.Ok out)) : WalletBaseInvariant out := by
  have f := wallet_execute_success v n e s b out h
  intro _
  exact ⟨f.head,f.expiry⟩
/-- Every successful authorization leaves any base-allocated output vault with zero head and expiry.
-/
theorem wallet_authorize_base (v : Vault) (n e : U64) (head : Array U8 32#usize)
    (s rent : U64) (b : Bool) (out : Vault)
    (h : authorize v n e head s rent b = .ok (.Ok out)) : WalletBaseInvariant out := by
  have f := wallet_authorize_success v n e head s rent b out h
  intro base
  have hz : head = zeroHead := by
    have ext := f.extended
    by_contra hn
    simp [hn,base] at ext
  exact ⟨f.head.trans hz, by rw [f.expiry]; simp [hz]⟩
/-- A successful claim leaves the vault extended, so its output satisfies the decoder’s condition
for base storage. -/
theorem wallet_claim_base (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid)
    (h : claim v p next s link = .ok (.Ok out)) : WalletBaseInvariant out.vault := by
  have f := wallet_claim_success v p next s link out h
  intro base
  rw [f.allocation] at base
  contradiction
/-- Rust withdraw: exact two-account conservation in the pure core; wrapper writes are separate. -/
theorem wallet_withdraw_conservation (v : Vault) (p : Payment) (e s : U64) (b : Bool) (out : Paid)
    (h : withdraw v p e s b = .ok (.Ok out)) :
    out.vault.lamports.val + out.recipient_lamports.val = v.lamports.val + p.recipient_lamports.val :=
  wallet_paid_conservation v p _ _ _ (wallet_withdraw_success v p e s b out h).paid
/-- Rust claim: exact two-account conservation in the pure core; wrapper writes are separate. -/
theorem wallet_claim_conservation (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid)
    (h : claim v p next s link = .ok (.Ok out)) :
    out.vault.lamports.val + out.recipient_lamports.val = v.lamports.val + p.recipient_lamports.val :=
  wallet_paid_conservation v p _ _ _ (wallet_claim_success v p next s link out h).paid
/-- Every successful core withdraw result has a strictly positive output vault balance at least the
input payment rent floor, with no premise that the starting vault was rent safe. -/
theorem wallet_withdraw_exit_balance (v : Vault) (p : Payment) (e s : U64) (b : Bool) (out : Paid)
    (h : withdraw v p e s b = .ok (.Ok out)) :
    0 < out.vault.lamports.val ∧ p.rent_floor.val ≤ out.vault.lamports.val := by
  have f := (wallet_withdraw_success v p e s b out h).paid
  exact ⟨f.retained, f.rent⟩

/-- Every successful core claim result has a strictly positive output vault balance at least the
input payment rent floor, with no premise that the starting vault was rent safe. -/
theorem wallet_claim_exit_balance (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid)
    (h : claim v p next s link = .ok (.Ok out)) :
    0 < out.vault.lamports.val ∧ p.rent_floor.val ≤ out.vault.lamports.val := by
  have f := (wallet_claim_success v p next s link out h).paid
  exact ⟨f.retained, f.rent⟩

end Basalt
