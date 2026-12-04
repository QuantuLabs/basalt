/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Wallet

/-! # Plan authorization and claim contracts

Proves totality and success facts for extracted authorization and claim decisions, including
allocation, installed or cleared plan fields, matching links and refusal of claims on base
vaults.
-/

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP basalt_core

namespace Basalt
/-- Rust authorize: exact nonce, money, allocation and plan transition on success. -/
structure WalletAuthorizeFacts (v : Vault) (n e : U64) (newHead : Array U8 32#usize)
    (s rent : U64) (signed : Bool) (out : Vault) : Prop where
  current : n = v.nonce
  advanced : out.nonce.val = v.nonce.val + 1
  authorized : signed = true
  live : e ≠ 0#u64 ∧ s ≤ e
  lamports : out.lamports = v.lamports
  extended : out.extended = (v.extended || decide (newHead ≠ zeroHead))
  head : out.head = newHead
  expiry : out.expiry = if newHead = zeroHead then 0#u64 else e
  expansion_rent : v.extended = false → newHead ≠ zeroHead → rent.val ≤ v.lamports.val
/-- Authorize returns a normal success or refusal result for every input. -/
theorem wallet_authorize_total (v : Vault) (n e : U64) (newHead : Array U8 32#usize)
    (s rent : U64) (signed : Bool) : ∃ r, authorize v n e newHead s rent signed = .ok r := by
  obtain ⟨lr,hl⟩ := wallet_live_total s e
  obtain ⟨nr,hn⟩ := wallet_nonce_total v n
  simp only [authorize,hl,hn]
  cases lr <;> cases nr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, wallet_array_ne]
  by_cases hz : newHead = zeroHead <;> cases he : v.extended <;>
    simp_all [zeroHead]
  split <;> simp
/-- Successful authorization requires the supplied verification answer to be true and a live
current-nonce request, increments the nonce, preserves funds, installs or clears the requested plan,
retains any extended allocation, and requires expansion rent when activating a base vault. -/
theorem wallet_authorize_success (v : Vault) (n e : U64) (newHead : Array U8 32#usize)
    (s rent : U64) (signed : Bool) (out : Vault)
    (h : authorize v n e newHead s rent signed = .ok (.Ok out)) :
    WalletAuthorizeFacts v n e newHead s rent signed out := by
  obtain ⟨lr,hl⟩ := wallet_live_total s e
  obtain ⟨nr,hn⟩ := wallet_nonce_total v n
  simp only [authorize,hl,hn] at h
  cases lr <;> cases nr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, wallet_array_ne] at h
  have nf := wallet_nonce_success v n _ hn
  have lf := wallet_live_success s e hl
  split at h <;> cases he : v.extended <;> simp [he] at h
  all_goals try (split at h <;> simp_all)
  all_goals cases h; constructor <;> simp_all
/-- Rust claim: exact successful core effects; link hashing remains a wrapper obligation. -/
structure WalletClaimFacts (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid) : Prop where
  paid : WalletPaidFacts v p out.vault.lamports out.recipient_lamports out.vault.nonce
  extended : v.extended = true
  active : v.head ≠ zeroHead
  live : v.expiry ≠ 0#u64 ∧ s ≤ v.expiry
  committed : v.head = link
  allocation : out.vault.extended = true
  head : out.vault.head = next
  expiry : out.vault.expiry = if next = zeroHead then 0#u64 else v.expiry
/-- Claim returns a normal success or refusal result for every input. -/
theorem wallet_claim_total (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) : ∃ r, claim v p next s link = .ok r := by
  obtain ⟨lr,hl⟩ := wallet_live_total s v.expiry
  obtain ⟨pr,hp⟩ := wallet_settle_total v p
  simp only [claim, wallet_array_eq, wallet_array_ne, hl, hp]
  cases he : v.extended <;> simp
  by_cases hz : v.head = Array.repeat 32#usize 0#u8 <;> simp only [hz, ↓reduceIte]
  · exact ⟨_,rfl⟩
  by_cases hm : v.head = link <;> simp only [hm, ↓reduceIte]
  all_goals cases lr <;> cases pr <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rename_i u triple
  rcases triple with ⟨k,c,n⟩
  split <;> exact ⟨_,rfl⟩
/-- A successful claim requires a live extended vault with a nonzero head matching the supplied
link, makes an exact positive rent-safe payment with one nonce increment, and installs the successor
while clearing expiry only for a zero successor. -/
theorem wallet_claim_success (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid)
    (h : claim v p next s link = .ok (.Ok out)) : WalletClaimFacts v p next s link out := by
  obtain ⟨lr,hl⟩ := wallet_live_total s v.expiry
  obtain ⟨pr,hp⟩ := wallet_settle_total v p
  simp only [claim, wallet_array_eq, wallet_array_ne, hl, hp] at h
  cases he : v.extended <;> simp [he] at h
  split at h <;> simp_all
  cases lr with
  | Err err => simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    cases u
    cases pr with
    | Err err =>
      simp_all [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      split at h <;> simp_all
    | Ok triple =>
      rcases triple with ⟨k,c,n⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      simp at h
      split at h <;> simp_all
      split at h <;> simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h <;> cases h
      all_goals exact ⟨wallet_settle_success v p k c n hp,he,by simp_all [zeroHead],
        wallet_live_success s v.expiry hl,by simp_all,rfl,by simp_all,by simp_all [zeroHead]⟩
/-- A current-nonce request with a true supplied verification answer, nonzero inclusive expiry, and
an available next nonce installs, replaces, or cancels the exact requested plan, except that an
underfunded nonzero base expansion returns Funds. -/
theorem wallet_authorize_plan_result (v : Vault) (e s rent next : U64)
    (head : Array U8 32#usize) (nonzero : e ≠ 0#u64) (onTime : s ≤ e)
    (advance : U64.checked_add v.nonce 1#u64 = some next) :
    authorize v v.nonce e head s rent true =
      if head ≠ zeroHead ∧ v.extended = false ∧ v.lamports < rent then .ok (.Err Refusal.Funds)
      else .ok (.Ok { v with
        nonce := next
        head := head
        extended := v.extended || decide (head ≠ zeroHead)
        expiry := if head = zeroHead then 0#u64 else e }) := by
  have hl : live s e = .ok (.Ok ()) := by simp [live, nonzero, not_lt_of_ge onTime]
  have hn : next_nonce v v.nonce = .ok (.Ok next) := by simp [next_nonce, advance, lift]
  cases he : v.extended <;> by_cases hz : head = Array.repeat 32#usize 0#u8 <;>
    by_cases hr : v.lamports < rent <;>
    simp [authorize, hl, hn, core.result.Result.Insts.CoreOpsTry.branch, wallet_array_ne,
      zeroHead, he, hz, hr]

/-- Claim always returns Plan for a base-allocated vault. -/
theorem wallet_claim_base_refused (v : Vault) (p : Payment) (next link : Array U8 32#usize)
    (s : U64) (base : v.extended = false) :
    claim v p next s link = .ok (.Err Refusal.Plan) := by simp [claim, base]

end Basalt
