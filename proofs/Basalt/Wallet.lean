/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import BasaltCore

/-! # Extracted wallet decision contracts

Proves totality and success conditions for extracted nonce, expiry, settlement, withdrawal and
execute decisions. Successful updates expose consumed nonce, admitted expiry, paid balances and
plan-reset fields.
-/

open Aeneas Aeneas.Std Aeneas.Std.Result

namespace Basalt
open basalt_core Aeneas.Std.WP
/-- The all-zero 32-byte head marking an inactive plan. -/
abbrev zeroHead := Array.repeat 32#usize 0#u8
/-- Array equality in Rust `authorize` and `claim` compares the complete bytes. Hashing is
external. -/
theorem wallet_array_eq (a b : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    (Slice.from a.val (by have := a.property; scalar_tac))
    (Slice.from b.val (by have := b.property; scalar_tac)) (by intro x y; simp [spec_ok])
  simp only [core.slice.cmp.PartialEqSlice.eq, Slice.length, Slice.from_val] at h
  change core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r =>
    r = true ↔ Slice.from a.val _ = Slice.from b.val _ ⦄ at h
  cases hr : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b <;>
    simp [hr] at h
  rename_i r
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [Array.eq_iff, Slice.eq_iff] using h
/-- Array inequality in Rust `authorize` and `claim` compares the complete bytes. Hashing is
external. -/
theorem wallet_array_ne (a b : Array U8 32#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, wallet_array_eq]
/-- Rust `next_nonce` returns a value for every input. The caller supplies the stored nonce. -/
theorem wallet_nonce_total (v : Vault) (n : U64) : ∃ r, next_nonce v n = .ok r := by
  simp only [next_nonce]
  split
  · exact ⟨_, rfl⟩
  · cases U64.checked_add n 1#u64 <;> simp [lift]
/-- Rust `next_nonce` requires the stored nonce and increments it exactly. The caller supplies
the vault state. -/
theorem wallet_nonce_success (v : Vault) (n out : U64)
    (h : next_nonce v n = .ok (.Ok out)) : n = v.nonce ∧ out.val = v.nonce.val + 1 := by
  have ar := U64.checked_add_bv_spec n 1#u64
  simp only [next_nonce] at h
  split at h
  · simp_all
  · rename_i hn
    cases ha : U64.checked_add n 1#u64 <;> simp_all [lift]
    scalar_tac
/-- Rust live — unconditional Rust-result totality. The shell supplies the current state and slot. -/
theorem wallet_live_total (s e : U64) : ∃ r, live s e = .ok r := by
  unfold live
  split <;> try exact ⟨_, rfl⟩
  split <;> exact ⟨_, rfl⟩
/-- Rust live — nonzero inclusive expiry. The shell supplies the current state and slot. -/
theorem wallet_live_success (s e : U64) (h : live s e = .ok (.Ok ())) :
    e ≠ 0#u64 ∧ s ≤ e := by
  unfold live at h
  split at h <;> simp_all
/-- Rust settle — unconditional return through the Rust Ok/Err sum. The caller supplies balances
and rent. -/
theorem wallet_settle_total (v : Vault) (p : Payment) : ∃ r, settle v p = .ok r := by
  obtain ⟨nr, hn⟩ := wallet_nonce_total v p.nonce
  simp only [settle, hn]
  split
  · exact ⟨_, rfl⟩
  · cases nr <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rename_i n
    cases U64.checked_sub v.lamports p.amount <;> simp [lift]
    rename_i kept
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · cases U64.checked_add p.recipient_lamports p.amount <;> exact ⟨_, rfl⟩
/-- Rust settle: exact debit, credit, nonce, positive amount and positive rent-safe balance. -/
structure WalletPaidFacts (v : Vault) (p : Payment) (kept credit n : U64) : Prop where
  current : p.nonce = v.nonce
  advanced : n.val = v.nonce.val + 1
  positive : 0 < p.amount.val
  spent : kept.val + p.amount.val = v.lamports.val
  credited : credit.val = p.recipient_lamports.val + p.amount.val
  rent : p.rent_floor.val ≤ kept.val
  retained : 0 < kept.val
/-- Successful settlement uses the current nonce, increments it once, debits and credits the same
positive amount without wrapping, and leaves a positive vault balance covering rent. -/
theorem wallet_settle_success (v : Vault) (p : Payment) (k c n : U64)
    (h : settle v p = .ok (.Ok (k,c,n))) : WalletPaidFacts v p k c n := by
  obtain ⟨nr, hn⟩ := wallet_nonce_total v p.nonce
  have sub := U64.checked_sub_bv_spec v.lamports p.amount
  have add := U64.checked_add_bv_spec p.recipient_lamports p.amount
  simp only [settle, hn] at h
  split at h
  · simp_all
  · rename_i amount
    cases nr <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    rename_i next
    have nf := wallet_nonce_success v p.nonce next hn
    cases hs : U64.checked_sub v.lamports p.amount <;> simp [hs, lift] at h
    rename_i kept
    by_cases zero : kept = 0#u64
    · simp [zero] at h
    · simp only [ite_eq_right zero] at h
      split at h
      · simp_all
      next rent =>
        cases ha : U64.checked_add p.recipient_lamports p.amount <;> simp [ha] at h
        simp only [hs] at sub
        simp only [ha] at add
        obtain ⟨rfl,rfl,rfl⟩ := h
        refine ⟨nf.1, nf.2, ?_, by omega, add.2.1, by omega, ?_⟩ <;> scalar_tac
/-- Rust withdraw: complete successful transfer and plan-clearing contract. -/
structure WalletWithdrawFacts (v : Vault) (p : Payment) (e s : U64) (signed : Bool) (out : Paid) : Prop where
  paid : WalletPaidFacts v p out.vault.lamports out.recipient_lamports out.vault.nonce
  authorized : signed = true
  live : e ≠ 0#u64 ∧ s ≤ e
  extended : out.vault.extended = v.extended
  head : out.vault.head = zeroHead
  expiry : out.vault.expiry = 0#u64
/-- Withdraw returns a normal success or refusal result for every input. -/
theorem wallet_withdraw_total (v : Vault) (p : Payment) (e s : U64) (signed : Bool) :
    ∃ r, withdraw v p e s signed = .ok r := by
  obtain ⟨lr, hl⟩ := wallet_live_total s e
  obtain ⟨pr, hp⟩ := wallet_settle_total v p
  simp only [withdraw, hl, hp]
  cases lr <;> cases pr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  all_goals rename_i u triple; rcases triple with ⟨k,c,n⟩; exact ⟨_,rfl⟩
/-- A successful withdrawal requires the supplied verification answer to be true and a nonzero
inclusive expiry, makes an exact positive rent-safe payment using and incrementing the current
nonce, preserves allocation, and clears the plan. -/
theorem wallet_withdraw_success (v : Vault) (p : Payment) (e s : U64) (signed : Bool) (out : Paid)
    (h : withdraw v p e s signed = .ok (.Ok out)) : WalletWithdrawFacts v p e s signed out := by
  obtain ⟨lr, hl⟩ := wallet_live_total s e
  obtain ⟨pr, hp⟩ := wallet_settle_total v p
  simp only [withdraw, hl, hp] at h
  cases lr with
  | Err err => simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    cases u
    cases pr with
    | Err err => simp_all [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok triple =>
      rcases triple with ⟨k,c,n⟩
      cases signed <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      cases h
      exact ⟨wallet_settle_success v p k c n hp, rfl, wallet_live_success s e hl, rfl,rfl,rfl⟩
/-- Rust execute: full core success contract (CPI and held check remain wrapper obligations). -/
structure WalletExecuteFacts (v : Vault) (n e s : U64) (signed : Bool) (out : Vault) : Prop where
  current : n = v.nonce
  advanced : out.nonce.val = v.nonce.val + 1
  authorized : signed = true
  live : e ≠ 0#u64 ∧ s ≤ e
  lamports : out.lamports = v.lamports
  extended : out.extended = v.extended
  head : out.head = zeroHead
  expiry : out.expiry = 0#u64
/-- Execute returns a normal success or refusal result for every input. -/
theorem wallet_execute_total (v : Vault) (n e s : U64) (signed : Bool) :
    ∃ r, execute v n e s signed = .ok r := by
  obtain ⟨lr, hl⟩ := wallet_live_total s e
  obtain ⟨nr, hn⟩ := wallet_nonce_total v n
  simp only [execute, hl, hn]
  cases lr <;> cases nr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
/-- Successful core execution requires the supplied verification answer to be true and a
current-nonce request with nonzero inclusive expiry, increments the nonce, preserves funds and
allocation, and clears the head and expiry. -/
theorem wallet_execute_success (v : Vault) (n e s : U64) (signed : Bool) (out : Vault)
    (h : execute v n e s signed = .ok (.Ok out)) : WalletExecuteFacts v n e s signed out := by
  obtain ⟨lr, hl⟩ := wallet_live_total s e
  obtain ⟨nr, hn⟩ := wallet_nonce_total v n
  simp only [execute, hl, hn] at h
  cases lr <;> cases nr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  cases h
  have nf := wallet_nonce_success v n _ hn
  exact ⟨nf.1,nf.2,rfl,wallet_live_success s e hl,rfl,rfl,rfl,rfl⟩
end Basalt
