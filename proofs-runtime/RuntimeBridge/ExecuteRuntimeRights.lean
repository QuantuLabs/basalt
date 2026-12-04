/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteSetters

/-! # Ownership at the copied loader and CPI boundaries

Read-back traverses both ABI layouts. Nested CPI copy-in runs under the current issuer's
authority, while return synchronization preserves the exact child transaction account table.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteAuthority

/-- The guarded lamport step either leaves the table alone or applies its checked setter. -/
private theorem lam_step {p : Pubkey} {s t : TxState} {c : SetterCtx} {v : Nat}
    (outside : c.program ≠ p) (ok : lamportStep s c v = .ok t) : Protects p s t := by
  unfold lamportStep at ok
  split at ok
  · cases ok; exact Protects.of_accounts rfl
  · exact setter (r := mainnet.rent) (op := .lamports v) outside ok

/-- Either a copied data write is admitted by the setter or the existing bytes are retained. -/
private theorem data_step {p : Pubkey} {s t : TxState} {c : SetterCtx} {bs : Bytes} {n : Nat}
    (outside : c.program ≠ p) (ok : dataStepL s c bs n = .ok t) : Protects p s t := by
  unfold dataStepL at ok
  split at ok
  · exact setter (r := mainnet.rent) (op := .dataFromSlice bs) outside ok
  · split at ok
    · cases ok; exact Protects.of_accounts rfl
    · contradiction

/-- The owner step is either inert or validated by the checked owner setter. -/
private theorem owner_step {p : Pubkey} {s t : TxState} {c : SetterCtx} {o : Pubkey}
    (outside : c.program ≠ p) (ok : ownerStep s c o = .ok t) : Protects p s t := by
  unfold ownerStep at ok
  split at ok
  · cases ok; exact Protects.of_accounts rfl
  · exact setter (r := mainnet.rent) (op := .owner o) outside ok

/-- Both loader ABIs only apply the protected balance, data and optional owner steps. -/
private theorem record {p : Pubkey} {s t : TxState} {c : SetterCtx} {abi : Abi}
    {v : BufVals} {n : Nat}
    (outside : c.program ≠ p) (ok : readBackAcct abi .L s c v n = .ok t) : Protects p s t := by
  unfold readBackAcct at ok
  split at ok
  · contradiction
  · rename_i one first
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · rename_i two second
        have firstTwo := (lam_step outside first).trans (data_step outside second)
        cases abi with
        | v0 => cases ok; exact firstTwo
        | v1 => exact firstTwo.trans (owner_step outside ok)

/-- A successful foreign loader read-back protects all accounts, for either ABI and for
every layout, without assuming complete slices, unique positions, or legal writes. -/
theorem loader {p : Pubkey} {s t : TxState} {idx : Nat} {abi : Abi} {buf : Bytes}
    {lay : List SerAcct} {rel : Release} (outside : s.key idx ≠ p)
    (ok : readBack abi .L idx buf s lay rel = .ok t) : Protects p s t := by
  induction lay generalizing s with
  | nil => cases ok; exact Protects.of_accounts rfl
  | cons head rest ih =>
    cases slot : head.slot with
    | dup _ =>
      simp only [readBack,slot] at ok
      exact ih outside ok
    | acct ia =>
      simp only [readBack,slot] at ok
      split at ok
      · contradiction
      · rename_i mid first
        have next : mid.key idx ≠ p := by
          simpa only [TxState.key,(Changes.of_readBackAcct first).keys] using outside
        exact (record outside first).trans (ih next ok)

/-- One translated nested account is synchronized by its issuer's concrete checked setters. -/
private theorem sync_one {B : Pubkey} {s t : InvState} {c : InvCtx} {p : Profile} {x : Translated}
    (copied : c.cfg = .L) (outside : s.ts.key c.frame.programIdx ≠ B)
    (ok : updateCalleeOne p c s x = .ok t) : Protects B s.ts t.ts := by
  unfold updateCalleeOne at ok
  simp only [copied] at ok
  split at ok
  · contradiction
  · rename_i one first
    split at ok
    · contradiction
    · rename_i mid middle
      split at middle
      · contradiction
      · rename_i two second
        cases middle
        split at ok
        · contradiction
        · rename_i last third
          cases ok
          exact (lam_step outside first).trans ((data_step outside second).trans
            (owner_step outside third))

/-- Copied nested CPI entry uses the current issuer's authority throughout its ordered sync. -/
theorem sync {B : Pubkey} {s t : InvState} {c : InvCtx} {p : Profile} {tr : List Translated}
    (copied : c.cfg = .L) (outside : s.ts.key c.frame.programIdx ≠ B)
    (ok : updateCallee p c s tr = .ok t) : Protects B s.ts t.ts := by
  induction tr generalizing s with
  | nil => cases ok; exact Protects.of_accounts rfl
  | cons x xs ih =>
    unfold updateCallee at ok
    split at ok
    · contradiction
    · rename_i mid step
      have later : mid.ts.key c.frame.programIdx ≠ B := by
        simpa only [TxState.key,(Changes.of_updateCalleeOne step).keys] using outside
      exact (sync_one copied outside step).trans (ih later ok)

end Basalt.RuntimeBridge.ExecuteAuthority
