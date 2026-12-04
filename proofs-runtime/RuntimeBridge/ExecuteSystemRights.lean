/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteSetters

/-! # Ownership in the native System program

The System decoder's successful transfer, allocation, assignment and creation paths decompose
into the same checked account operations as the other runtime writers.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteAuthority

/-- A fixed issuer keeps its key and protects every other owner's accounts during a native step. -/
private structure Native (i : Nat) (s t : TxState) : Prop where
  keys : t.keys = s.keys
  protects : ∀ p, s.key i ≠ p → Protects p s t

/-- An unchanged native state retains the issuer and every protected record. -/
private theorem Native.refl (i : Nat) (s : TxState) : Native i s s :=
  ⟨rfl,fun _ _ => Protects.of_accounts rfl⟩

/-- Consecutive native operations check the same program identity. -/
private theorem Native.trans {i : Nat} {s m t : TxState} (first : Native i s m)
    (last : Native i m t) :
    Native i s t := by
  refine ⟨last.keys.trans first.keys,fun p outside => (first.protects p outside).trans
    (last.protects p ?_)⟩
  simpa only [TxState.key,first.keys] using outside

/-- Each System account position passes the real System-frame program key into its setter. -/
private theorem native_set {c : SysCtx} {s t : TxState} {j : Nat} (op : SetterOp)
    (ok : applySetter mainnet.rent op s (c.sc s j) = .ok t) : Native c.f.programIdx s t :=
  ⟨(applySetter_step ok).keys,fun _ outside => setter outside ok⟩

/-- Allocation checks the data-length setter after checking the address and size. -/
private theorem allocate {c : SysCtx} {s t : TxState} {j : Nat} {a : Pubkey × Option Pubkey}
    {n : Nat} (ok : sysAllocate c s j a n = .ok t) : Native c.f.programIdx s t := by
  unfold sysAllocate at ok
  dsimp only at ok
  repeat' first | split at ok | contradiction
  exact native_set (.dataLength n) ok

/-- Assignment is an unchanged state or a checked owner update. -/
private theorem assign {c : SysCtx} {s t : TxState} {j : Nat} {a : Pubkey × Option Pubkey}
    {o : Pubkey} (ok : sysAssign c s j a o = .ok t) : Native c.f.programIdx s t := by
  unfold sysAssign at ok
  split at ok
  · cases ok; exact Native.refl _ _
  · split at ok
    · contradiction
    · exact native_set (.owner o) ok

/-- Combined allocation and assignment preserves the ownership clauses across both checked steps. -/
private theorem allocate_assign {c : SysCtx} {s t : TxState} {j : Nat} {a : Pubkey × Option Pubkey}
    {n : Nat} {o : Pubkey} (ok : sysAllocateAndAssign c s j a n o = .ok t) :
    Native c.f.programIdx s t := by
  unfold sysAllocateAndAssign at ok
  split at ok
  · contradiction
  · rename_i mid first
    exact (allocate first).trans (assign ok)

/-- A verified System transfer's debit and credit run through their actual lamport setters. -/
private theorem transfer_checked {c : SysCtx} {s t : TxState} {j k n : Nat}
    (ok : sysTransferVerified c s j k n = .ok t) : Native c.f.programIdx s t := by
  unfold sysTransferVerified at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · rename_i mid debit
        unfold checkedSubLamports at debit
        unfold checkedAddLamports at ok
        split at debit
        · contradiction
        · split at ok
          · contradiction
          · exact (native_set (.lamports _) debit).trans (native_set (.lamports _) ok)

/-- A signed transfer delegates to the checked transfer. -/
private theorem transfer {c : SysCtx} {s t : TxState} {j k n : Nat}
    (ok : sysTransfer c s j k n = .ok t) : Native c.f.programIdx s t := by
  unfold sysTransfer at ok
  split at ok
  · contradiction
  · exact transfer_checked ok

/-- Creation allocates, assigns, and transfers under the same real issuer. -/
private theorem create {c : SysCtx} {s t : TxState} {a : Pubkey × Option Pubkey} {l n : Nat}
    {o : Pubkey} (ok : sysCreateAccount c s a l n o = .ok t) : Native c.f.programIdx s t := by
  unfold sysCreateAccount at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i mid first
      exact (allocate_assign first).trans (transfer ok)

/-- Every concrete native System instruction admitted by the decoder protects a different owner;
opaque nonce bodies are handled by the runtime's builtin execution rules. -/
theorem native_system {B : Pubkey} {s t : TxState} {f : Frame} {prof : Profile} {pr : Prims}
    (outside : s.key f.programIdx ≠ B) (ok : systemProcess prof pr s f = some (.ok t)) :
    Protects B s t := by
  suffices native : Native f.programIdx s t from native.protects B outside
  unfold systemProcess at ok
  split at ok
  · cases ok
  · rename_i ix _
    split at ok <;> (try cases ok) <;> (simp only [Option.some.injEq] at ok) <;>
      (repeat' split at ok) <;> (try cases ok) <;>
      first
      | exact create (c := ⟨s,f,prof.release⟩) ok
      | exact assign (c := ⟨s,f,prof.release⟩) ok
      | exact transfer (c := ⟨s,f,prof.release⟩) ok
      | exact transfer_checked (c := ⟨s,f,prof.release⟩) ok
      | exact allocate (c := ⟨s,f,prof.release⟩) ok
      | exact allocate_assign (c := ⟨s,f,prof.release⟩) ok
      | (refine Native.trans ?_ (transfer (c := ⟨s,f,prof.release⟩) ok)
         exact allocate_assign (c := ⟨s,f,prof.release⟩) (by assumption))
      | exact allocate_assign (c := ⟨s,f,prof.release⟩) (by assumption)

end Basalt.RuntimeBridge.ExecuteAuthority
