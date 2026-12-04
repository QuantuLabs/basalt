/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellIntegrity
import Basalt.ShellIsolation
import Basalt.ShellHistory
import Basalt.ShellLedger
import Basalt.ShellWire

/-! # Raw instruction authorization and replay

Under receipt-layout and soundness assumptions, connects an observed successful
noninitialization raw instruction that changes an owned vault's data, debits it or lends its
signer to its active vault, authority and original fields. A successful wallet instruction's
consumed nonce prevents a raw retry after an intervening committed trace.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {c : Callee n} {o : Oracle w c}
  {l out : Ledger n} {slot laterSlot : U64} {refs : List (Ref n)} {data : Bytes}

/-- With conforming sound receipts, a successful non-initialization instruction changing, debiting,
or lending a reachable enrolled vault identifies that vault as active, preserves the submitted
opcode and fields, and carries wallet authority. -/
theorem reachable_instruction_authorization (history : Reachable w c l)
    (layout : ReceiptLayout w.crypto) (sound : ReceiptSound w.crypto)
    {tag : U8} {fields : Bytes} {x : Success w c l slot}
    (raw : run w c o l slot refs (tag :: fields) = .ok x) (walletOrReceipt : tag.val ≠ 0)
    (i : Fin n) (vault : OwnedVault w l i)
    (effect : (x.ledger i).data ≠ (l i).data ∨
      (x.ledger i).lamports.val < (l i).lamports.val ∨ x.lends i) :
    x.opcode = tag.val ∧ x.fieldBytes = fields ∧ x.active = some i ∧ x.authority := by
  obtain ⟨code, _, body⟩ := run_envelope raw
  exact ⟨code, body, account_authorization x i (code ▸ walletOrReceipt) vault.1 vault.2
    effect (history.integrity layout) layout sound⟩

/-- A successful instruction selects an active vault exactly for the four wallet opcodes. -/
theorem Success.active_iff_wallet_opcode (x : Success w c l slot) :
    (∃ i, x.active = some i) ↔ x.opcode ∈ [1,2,3,4] := by
  cases x with
  | receipt _ q => cases q <;> simp [Success.active, Success.opcode, ReceiptChange.kind]
  | init | withdraw | claim | authorize | execute => simp [Success.active, Success.opcode]

private theorem terms_nonce (x : Success w c l slot) :
    x.terms.map Prod.fst = x.wireNonce := by cases x <;> rfl

/-- After an actual wallet instruction succeeds, the same raw request and account list are
refused even across arbitrary committed intervening instructions and a different slot. -/
theorem raw_replay_refused {laterOracle : Oracle w c} {x : Success w c l slot} {i : Fin n}
    (first : run w c o l slot refs data = .ok x) (active : x.active = some i)
    (between : CommittedTrace w c x.ledger out) :
    (∃ before, decode (l i).data = .ok (some before) ∧
      VaultPersists w (l i) (out i) before.key (before.nonce.val + 1)) ∧
    ∃ e, dispatch w c laterOracle out laterSlot refs data = .error e := by
  obtain ⟨_, _, u, e, _, _, terms, _⟩ := x.nonce_expiry active
  obtain ⟨⟨before, read, _, persists⟩, refused⟩ := separated_replay x i active between terms
  refine ⟨⟨before, read, persists⟩, ?_⟩
  cases h : run w c laterOracle out laterSlot refs data with
  | error e => exact ⟨e, by simp [dispatch, h, Bind.bind, Except.bind]⟩
  | ok y =>
    obtain ⟨code, wire⟩ := run_same_nonce first h
    obtain ⟨j, active'⟩ := y.active_iff_wallet_opcode.2 (code ▸ x.active_iff_wallet_opcode.1 ⟨i,active⟩)
    obtain ⟨a,_,ha,ai⟩ := run_active_role first active
    obtain ⟨b,_,hb,bj⟩ := run_active_role h active'
    have ab := (List.cons.inj (ha.symm.trans hb)).1
    have ij : i = j := ai.symm.trans ((congrArg Ref.idx ab).trans bj)
    have ay : y.active = some i := active'.trans (congrArg some ij.symm)
    obtain ⟨_,_,v,f,_,_,terms',_⟩ := y.nonce_expiry active'
    rw [← terms_nonce, ← terms_nonce, terms, terms'] at wire
    have uv : u = v := Option.some.inj wire
    subst v
    exact False.elim (refused y ay terms')

end Basalt.Shell
