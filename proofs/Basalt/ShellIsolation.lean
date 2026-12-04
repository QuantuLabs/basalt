/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellReceipt
import Basalt.ShellAuth
import Basalt.ShellLoad

/-! # Vault and receipt identity separation

Proves account isolation consequences of program ownership, distinct contexts, PDA uniqueness
and sponsored receipt addresses, including explicit collision alternatives for shared
sponsorship addresses.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

/-- A receipt accepted by one program fails the owner check of every distinct program. -/
theorem other_program_refused {a : World n} {b : World m} {cell : Cell} {key : Addr} {msg : Bytes}
    (used : signed a cell key msg = .ok true) (different : a.program ≠ b.program)
    (otherKey : Addr) (otherMsg : Bytes) : signed b cell otherKey otherMsg = .ok false := by
  have wrong : cell.owner ≠ b.program := (signed_true used).1 ▸ different
  simp [signed, wrong, pure, Except.pure]

/-- A receipt attesting a different context for the same key can pass the wallet check only
with these two distinct FIPS-framed SHA-256 preimages, regardless of other signatures held by that key. -/
theorem other_context_receipt {w : World n} {cell : Cell} {key b : Addr} {ctx msg wallet : Bytes}
    (layout : ReceiptLayout w.crypto) (other : ctx ≠ WALLET_CONTEXT.val)
    (framed : w.crypto.binding ctx msg = some b) (attests : w.crypto.proves cell.data key b = true)
    (accepted : signed w cell key wallet = .ok true) :
    HashCollision w.crypto (frame ctx msg) (frame WALLET_CONTEXT.val (w.crypto.sha256 wallet).val) := by
  obtain ⟨_, wb, bound, verified⟩ := signed_true accepted
  have first := binding_some_bytes layout framed
  have second := binding_some_bytes layout bound
  exact ⟨fun h => other (frame_injective first.1 second.1 h).1,
    first.2.2.trans ((layout.proves_binding _ _ _ _ attests verified).trans second.2.2.symm)⟩

/-- Local injectivity at the address is sufficient to compare two independently loaded
seed tuples. Other account invariants use explicit address comparisons. -/
theorem enrollment_at_unique_pda {w : World n} {l t : Ledger n} {i : Fin n}
    (a : Loaded w l i) (b : Loaded w t i) (unique : PdaUniqueAt w (w.addr i)) :
    a.record.domain = b.record.domain ∧ a.record.key = b.record.key ∧ a.record.bump = b.record.bump := by
  have h := unique _ _ _ _ _ _ _ _ a.derived b.derived
  simpa only [Prod.mk.injEq, true_and] using h

/-- A decodable vault cannot be used as evidence in the wallet's receipt role. -/
theorem vault_cannot_prove {w : World n} (layout : ReceiptLayout w.crypto)
    (cell : Cell) (valid : ∃ rec, decode cell.data = .ok (some rec)) (key : Addr) (msg : Bytes) :
    signed w cell key msg ≠ .ok true := by
  intro accepted
  obtain ⟨_, b, _, used⟩ := signed_true accepted
  have h := layout.proves_length _ _ b used
  have sizes := ((Basalt.decode_accepts_iff _).mp valid).1
  omega

/-- If two sponsored receipts share an account but differ in sponsor or seed, their
sponsor-seed-program byte strings are distinct SHA-256 preimages with the same hash. -/
theorem sponsors_share_only_collision {w : World n} {l t : Ledger n}
    {s s' r : Ref n} {a b : ReceiptSeed} (one : SponsoredReceipt w l s r a)
    (two : SponsoredReceipt w t s' r b) (different : s.idx ≠ s'.idx ∨ a ≠ b) :
    HashCollision w.crypto ((w.addr s.idx).val ++ a.val ++ w.program.val)
      ((w.addr s'.idx).val ++ b.val ++ w.program.val) := by
  refine ⟨?_, one.derived.symm.trans two.derived⟩
  intro eq
  have chunks := (List.append_inj eq (by simp)).1
  obtain ⟨sponsors, seeds⟩ := List.append_inj chunks (by simp)
  have same := w.distinct (Basalt.array_val_injective sponsors)
  exact different.elim (fun h => h same) (fun h => h (Basalt.array_val_injective seeds))

/-- A receipt instruction preserves the complete vault cell. Close can credit its signing
sponsor; that one position is accounted for separately by the refund equation. -/
theorem ReceiptChange.vault_cell {w : World n} {l : Ledger n} {s r : Ref n}
    (q : ReceiptChange w l s r) (i : Fin n) (valid : ∃ rec, decode (l i).data = .ok (some rec)) :
    match q.kind with
    | .begin | .advance => q.ledger i = l i
    | .close => i ≠ s.idx → q.ledger i = l i := by
  have hr : i ≠ r.idx := by
    intro eq
    subst i
    have size := ((Basalt.decode_accepts_iff _).mp valid).1
    have len := q.receipt_input.2
    omega
  cases q with
  | begin => simp [ReceiptChange.kind, ReceiptChange.ledger, hr]
  | advance => simp [ReceiptChange.kind, ReceiptChange.ledger, hr]
  | close =>
    intro hs
    simp [ReceiptChange.ledger, hs, hr]

end Basalt.Shell
