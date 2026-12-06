/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellAuth
import Basalt.Fixtures.EncodingLayout

/-! # Receipt context and action examples

Explicit constant-hash cryptography and a one-account ledger exhibit receipt acceptance,
distinct signing contexts and collision alternatives for different actions.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell


namespace AuthWitness

/-- Finite contract models exercise both alternatives; hashes and verification remain parameters. -/
def data : Slice U8 := Slice.from (List.replicate 93 1#u8) (by scalar_tac)

/-- Defines constant-hash test cryptography whose signature predicate accepts exactly the supplied
context and message with signature byte 7. -/
def crypto (context message : Bytes) : Crypto where
  sha256 := fun _ => Basalt.zeroHead
  start := fun old _ _ _ _ => if old.length = 93 then .ok data else .error .account
  step := fun _ _ => .error .argument
  start_input_length := by
    intro old k ctx msg head out h
    split at h
    · assumption
    · contradiction
  step_input_length := by intros; contradiction
  proves := fun s _ b => decide (s.val = data.val ∧ b = Basalt.zeroHead)
  binding := fun ctx msg =>
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some Basalt.zeroHead else none
  slhVerify := fun _ ctx msg sig => decide (ctx = context ∧ msg = message ∧ sig = [7#u8])

/-- The concrete test crypto satisfies receipt layout, uniqueness of accepted binding and blank-state rejection, using guarded 93-byte verifier inputs. -/
theorem layout (context message : Bytes) : ReceiptLayout (crypto context message) where
  proves_length := by
    intro s k b h
    have hs : s.val = data.val ∧ b = Basalt.zeroHead := by simpa [crypto] using h
    have hl := congrArg List.length hs.1
    simpa [data, Slice.length] using hl
  proves_binding := by
    intro s k a b ha hb
    have h1 : s.val = data.val ∧ a = Basalt.zeroHead := by simpa [crypto] using ha
    have h2 : s.val = data.val ∧ b = Basalt.zeroHead := by simpa [crypto] using hb
    exact h1.2.trans h2.2.symm
  blank_proves := by
    intro k b
    have hn : blank.val ≠ data.val := by decide
    simp [crypto, hn]
  blank_step := by intros; simp [crypto]
  start_length := by
    intro old k ctx msg head out h
    have he : data = out := by
      simp only [crypto] at h
      split at h
      · exact Except.ok.inj h
      · contradiction
    subst out
    simp [data, Slice.length]
  step_length := by intros; contradiction
  binding_bytes := by intros; rfl

theorem sound (context message : Bytes) (hc : context.length ≤ 255) (hm : message.length ≤ 256) :
    ReceiptSound (crypto context message) := by
  intro s k b _ hp
  have hb : s.val = data.val ∧ b = Basalt.zeroHead := by simpa [crypto] using hp
  refine ⟨context, message, [7#u8], ?_, ?_⟩
  · simp [crypto, hc, hm, hb.2]
  · simp [crypto]

/-- Provides a one-account world with test cryptography, no derivable PDA and zero modeled rent for
context-binding examples. -/
def world (context message : Bytes) : World 1 where
  addr := fun _ => Basalt.zeroHead
  distinct := fun _ _ _ => Subsingleton.elim _ _
  program := Aeneas.Std.Array.repeat 32#usize 1#u8
  program_distinct := by decide
  crypto := crypto context message
  findPda := fun _ _ _ => none
  derivePda := fun _ _ _ _ => none
  rentRate := some 0#u64
  minimum := fun _ => some 0#u64

/-- Places the fixed reachable test receipt in the sole program-owned, nonexecutable account with
zero lamports. -/
def ledger (context message : Bytes) : Ledger 1 := fun _ =>
  ⟨(world context message).program, 0#u64, data, false⟩

/-- The concrete fixture ledger satisfies receipt integrity under its guarded synthetic crypto. -/
theorem integrity (context message : Bytes) :
    Integrity (crypto context message) (world context message).program (ledger context message) := by
  intro i _ _
  exact Or.inr (.start (old := blank) (key := Basalt.zeroHead) (ctx := context)
    (msg := message) (head := [7#u8]) (by simp [crypto, blank, Slice.length, ledger]))

theorem accepted (context message request : Bytes) :
    signed (world context message) (ledger context message 0) Basalt.zeroHead request = .ok true := by
  simp [signed, world, ledger, crypto, fromOption, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Exact wallet-context validity is inhabited together with every receipt contract. -/
theorem exact_wallet :
    let c := crypto WALLET_CONTEXT.val Basalt.zeroHead.val
    let w := world WALLET_CONTEXT.val Basalt.zeroHead.val
    let l := ledger WALLET_CONTEXT.val Basalt.zeroHead.val
    ReceiptLayout c ∧ ReceiptSound c ∧ Integrity c w.program l ∧
    signed w (l 0) Basalt.zeroHead [] = .ok true ∧
    (∃ sig, c.slhVerify Basalt.zeroHead WALLET_CONTEXT.val (c.sha256 []).val sig = true) := by
  dsimp only
  refine ⟨layout _ _, sound _ _ (by simp) (by simp), integrity _ _, accepted _ _ _, [7#u8], ?_⟩
  simp [crypto]

/-- A distinct-context attestation can inhabit the explicit collision alternative. -/
theorem other_context_collision :
    let c := crypto [] []
    let w := world [] []
    let l := ledger [] []
    ReceiptLayout c ∧ ReceiptSound c ∧ Integrity c w.program l ∧
    signed w (l 0) Basalt.zeroHead [] = .ok true ∧
    (∀ sig, c.slhVerify Basalt.zeroHead WALLET_CONTEXT.val (c.sha256 []).val sig = false) ∧
    AttestedCollision c Basalt.zeroHead [] := by
  dsimp only
  refine ⟨layout _ _, sound _ _ (by simp) (by simp), integrity _ _, accepted _ _ _, ?_, ?_⟩
  · intro sig
    have hn : WALLET_CONTEXT.val ≠ [] := by
      intro he
      have hl := congrArg List.length he
      simp at hl
    simp [crypto, hn]
  · refine ⟨[], [], [7#u8], by simp [crypto], ?_, ?_, rfl⟩
    · simp [crypto]
    · intro he
      have hp := frame_injective (by simp : ([] : Bytes).length ≤ 255)
        (by simp : WALLET_CONTEXT.val.length ≤ 255) he
      have hl := congrArg List.length hp.1
      simp at hl

/-- Different actions use actual extracted bytes and the same accepted receipt. -/
theorem action_crossing :
    ∃ (withdrawBytes : Aeneas.Std.Array U8 233#usize)
      (planBytes : Aeneas.Std.Array U8 221#usize),
      withdraw_message Basalt.encodingScope Basalt.encodingZero Basalt.encodingZero 1#u64 0#u64 100#u64 = .ok withdrawBytes ∧
      plan_message Basalt.encodingScope Basalt.encodingZero 0#u64 100#u64 Basalt.encodingZero = .ok planBytes ∧
      CanonicalSigned (.withdraw Basalt.encodingScope Basalt.encodingZero Basalt.encodingZero 1#u64 0#u64 100#u64) withdrawBytes.val ∧
      CanonicalSigned (.plan Basalt.encodingScope Basalt.encodingZero 0#u64 100#u64 Basalt.encodingZero) planBytes.val ∧
      signed (world [] []) (ledger [] [] 0) Basalt.zeroHead withdrawBytes.val = .ok true ∧
      signed (world [] []) (ledger [] [] 0) Basalt.zeroHead planBytes.val = .ok true ∧
      HashCollision (crypto [] []) withdrawBytes.val planBytes.val := by
  obtain ⟨wb, hw⟩ := Basalt.withdraw_message_total Basalt.encodingScope Basalt.encodingZero Basalt.encodingZero 1#u64 0#u64 100#u64
  obtain ⟨pb, hp⟩ := Basalt.plan_message_total Basalt.encodingScope Basalt.encodingZero 0#u64 100#u64 Basalt.encodingZero
  refine ⟨wb, pb, hw, hp, .withdraw hw, .plan hp, accepted _ _ _, accepted _ _ _, ?_, rfl⟩
  intro he
  have hl := congrArg List.length he
  simp at hl

end AuthWitness

end Basalt.Shell
