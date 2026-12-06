/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Shell
import Basalt.ShellStorage

/-! # Reachable account origins and receipt integrity

Under the supplied receipt-layout contract, proves that reachable program-owned 93-byte receipt
accounts are blank or produced by successful verifier transitions, and that reachable
program-owned decodable vaults originate in enrollment. System allocation and receipt closure
are included in the reachability analysis.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {l : Ledger n} {slot : U64} {c : Callee n}

private theorem decoded_size {s : Slice U8} {r : Record}
    (h : decode s = .ok (some r)) : s.length = 81 ∨ s.length = 121 :=
  ((Basalt.decode_accepts_iff s).mp ⟨r, h⟩).1

private theorem decoded_not_receipt (x : Loaded w l i) : (l i).data.length ≠ 93 := by
  have h := decoded_size x.decoded
  omega

private theorem decoded_not_zero {s : Slice U8} {r : Record}
    (h : decode s = .ok (some r))
    (zero : s.val = List.replicate s.length 0#u8) : False := by
  have facts := (Basalt.decode_accepts_iff s).mp ⟨r, h⟩
  have magic := facts.2
  rw [zero] at magic
  rcases facts.1 with hlen | hlen
  all_goals
    rw [hlen] at magic
    have first := congrArg (fun bs : List U8 => bs.head?) magic
    norm_num [MAGIC] at first

private theorem zero93 {s : Slice U8} (size : s.length = 93)
    (zero : s.val = List.replicate s.length 0#u8) : s = blank := by
  apply Slice.ext
  simpa only [blank, Slice.from_val, size] using zero

/-- Credits may change the balance of a receipt recipient while retaining its owner and bytes. -/
theorem paymentLedger_receipt (v r : Ref n) (paid : Paid) (data : Slice U8)
    (loaded : Loaded w l v.idx) (i : Fin n) (size : (l i).data.length = 93) :
    (paymentLedger l v r paid data i).owner = (l i).owner ∧
    (paymentLedger l v r paid data i).data = (l i).data := by
  have hv : i ≠ v.idx := by
    intro eq
    subst i
    exact decoded_not_receipt loaded size
  by_cases hr : i = r.idx
  · subst i; simp [paymentLedger]
  · simp [paymentLedger, hv, hr]

/-- Wallet instructions retain old receipt data and owner, including CPI-visible receipts. -/
theorem Success.wallet_receipt (x : Success w c l slot)
    (wallet : 1 ≤ x.opcode ∧ x.opcode ≤ 4) (i : Fin n)
    (owned : (l i).owner = w.program) (size : (l i).data.length = 93) :
    (x.ledger i).owner = (l i).owner ∧ (x.ledger i).data = (l i).data := by
  cases x with
  | init d x => simp [Success.opcode] at wallet
  | withdraw d x => exact paymentLedger_receipt _ _ _ _ x.loaded i size
  | claim d x => exact paymentLedger_receipt _ _ _ _ x.loaded i size
  | @authorize v t sponsor x =>
    have hv : i ≠ v.idx := by
      intro eq
      subst i
      exact decoded_not_receipt x.loaded size
    simp [Success.ledger, Authorized.ledger, hv]
  | @execute v t g sponsor extras fields x =>
    apply x.basalt_other i owned
    intro eq
    subst i
    exact decoded_not_receipt x.loaded size
  | @receipt s r d x =>
    cases x <;> simp [Success.opcode, ReceiptChange.kind] at wallet

private theorem payment_integrity (v r : Ref n) (paid : Paid) (data : Slice U8)
    (different : v.idx ≠ r.idx)
    (out : ∃ record, decode data = .ok (some record)) (initial : Integrity w.crypto w.program l) :
    Integrity w.crypto w.program (paymentLedger l v r paid data) := by
  obtain ⟨record, out⟩ := out
  intro i owner size
  by_cases hv : i = v.idx
  · subst i
    rw [paymentLedger_vault _ _ _ _ _ different] at size
    have := decoded_size out
    simp only at size
    omega
  · by_cases hr : i = r.idx
    · subst i
      simp only [paymentLedger_recipient] at owner size ⊢
      exact initial r.idx owner size
    · rw [paymentLedger_frame _ _ _ _ _ i hv hr] at owner size ⊢
      exact initial i owner size

/-- Execute preserves initial receipt integrity. Permitted.reassigned supplies zero-filled data for
accounts newly assigned to Basalt. -/
theorem Executed.integrity (x : Executed w c l slot v t g sponsor extras fields)
    (initial : Integrity w.crypto w.program l) : Integrity w.crypto w.program x.ledger := by
  intro i owner size
  by_cases old : (l i).owner = w.program
  · by_cases hv : i = v.idx
    · subst i
      have := decoded_size x.decoder
      omega
    · obtain ⟨ho, hd⟩ := x.basalt_other i old hv
      rw [hd]
      exact initial i old (hd ▸ size)
  · have changed : (x.ledger i).owner ≠ (executeStored l v.idx x.stored i).owner := by
      rw [executeStored_owner, owner]
      exact Ne.symm old
    exact Or.inl (zero93 size (x.invoked.permitted.reassigned x.otherProgram i changed owner))

/-- Under ReceiptLayout, each successful handler preserves receipt integrity from its input ledger
to its output. -/
theorem Success.integrity (x : Success w c l slot) (layout : ReceiptLayout w.crypto)
    (initial : Integrity w.crypto w.program l) : Integrity w.crypto w.program x.ledger := by
  cases x with
  | @init p v s different x =>
    intro i owner size
    simp only [Success.ledger] at owner size ⊢
    by_cases hv : i = v.idx
    · subst i
      have h := x.enrollment_record.2.2.2.2.1
      omega
    · by_cases hp : i = p.idx
      · subst i
        rw [x.payer_effect different] at owner size ⊢
        exact initial _ owner size
      · rw [x.frame i hp hv] at owner size ⊢
        exact initial i owner size
  | withdraw different x =>
    apply payment_integrity _ _ _ _ different _ initial
    exact ⟨_, by simpa only [Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ different] using x.decoded different⟩
  | claim different x =>
    apply payment_integrity _ _ _ _ different _ initial
    exact ⟨_, by simpa only [Claimed.ledger, paymentLedger_vault _ _ _ _ _ different] using x.decoded different⟩
  | @authorize v t sponsor x =>
    intro i owner size
    simp only [Success.ledger] at owner size ⊢
    by_cases hv : i = v.idx
    · subst i
      have := decoded_size x.decoded
      omega
    · simp only [Authorized.ledger, put_other _ _ _ _ hv] at owner size ⊢
      exact initial i owner size
  | @execute v t g sponsor extras fields x => exact x.integrity initial
  | receipt different x => exact x.integrity layout initial

/-- Successful System allocation and assignment begin with empty System-owned data. -/
structure SystemAllocation (w : World n) (l : Ledger n) (i : Fin n) where
  empty : (l i).owner = systemId ∧ (l i).data.length = 0 ∧ (l i).executable = false
  length : Usize
  owner : Addr

/-- The zero-filled byte slice produced by the modeled allocation. -/
def SystemAllocation.data (a : SystemAllocation w l i) : Slice U8 :=
  Slice.from (List.replicate a.length.val 0#u8) (by scalar_tac)

/-- Applies the modeled System allocation to the account ledger. -/
def SystemAllocation.ledger (a : SystemAllocation w l i) : Ledger n :=
  put l i { l i with owner := a.owner, data := a.data }

/-- System allocation leaves every already program-owned account unchanged. -/
theorem SystemAllocation.owned_unchanged (a : SystemAllocation w l i) (j : Fin n)
    (owned : (l j).owner = w.program) : a.ledger j = l j := by
  apply put_other
  intro same
  subst j
  exact w.program_distinct (owned.symm.trans a.empty.1)

theorem SystemAllocation.integrity (a : SystemAllocation w l i)
    (initial : Integrity w.crypto w.program l) : Integrity w.crypto w.program a.ledger := by
  intro j owned size
  by_cases same : j = i
  · subst j
    left
    apply zero93 size
    simp [SystemAllocation.ledger, SystemAllocation.data, Slice.length]
  · simp only [SystemAllocation.ledger, put_other _ _ _ _ same] at owned size ⊢
    exact initial j owned size

/-- Reachability includes raw dispatch with failure rollback, not arbitrary success records. -/
inductive Reachable (w : World n) (c : Callee n) : Ledger n → Prop where
  | genesis (l : Ledger n) (unowned : ∀ i, (l i).owner ≠ w.program) : Reachable w c l
  | system {l : Ledger n} (before : Reachable w c l) (a : SystemAllocation w l i) :
      Reachable w c a.ledger
  | dispatch {l : Ledger n} (before : Reachable w c l) (oracle : Oracle w c)
      (slot : U64) (refs : List (Ref n)) (data : Bytes) :
      Reachable w c (commit l (Basalt.Shell.dispatch w c oracle l slot refs data))

theorem Reachable.integrity (h : Reachable w c l) (layout : ReceiptLayout w.crypto) :
    Integrity w.crypto w.program l := by
  induction h with
  | genesis l unowned => intro i owner _; exact False.elim (unowned i owner)
  | system before a ih => exact a.integrity ih
  | @dispatch l before oracle slot refs data ih =>
    cases eq : Basalt.Shell.dispatch w c oracle l slot refs data with
    | error e => simpa [commit, eq] using ih
    | ok after =>
      obtain ⟨x, _, rfl⟩ := dispatch_success eq
      simpa only [commit, eq] using x.integrity layout ih

/-- A reachable owned 93-byte cell is blank or follows actual start/step equations. -/
theorem Reachable.receipt (h : Reachable w c l) (layout : ReceiptLayout w.crypto)
    (owner : (l i).owner = w.program) (size : (l i).data.length = 93) :
    (l i).data = blank ∨ ReceiptReach w.crypto (l i).data := h.integrity layout i owner size

/-- Authorization derives from reachable receipt history and the explicit crypto contract. -/
theorem Reachable.authorization (h : Reachable w c l) (layout : ReceiptLayout w.crypto)
    (sound : ReceiptSound w.crypto)
    (accepted : signed w (l i) key msg = .ok true) :
    ∃ b ctx message signature,
      w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 msg).val = some b ∧
      w.crypto.binding ctx message = some b ∧
      w.crypto.slhVerify key ctx message signature = true := by
  obtain ⟨owner, b, binding, proved⟩ := signed_true accepted
  have history := h.receipt layout owner (layout.proves_length _ _ _ proved)
  rcases history with zero | reached
  · rw [zero, layout.blank_proves] at proved
    contradiction
  · obtain ⟨ctx, message, signature, bound, verified⟩ := sound _ _ _ reached proved
    exact ⟨b, ctx, message, signature, binding, bound, verified⟩

/-- Only program-owned decodable data counts as a vault. -/
def OwnedVault (w : World n) (l : Ledger n) (i : Fin n) : Prop :=
  (l i).owner = w.program ∧ ∃ r, decode (l i).data = .ok (some r)

private theorem payment_no_creation (v r : Ref n) (paid : Paid) (data : Slice U8)
    (loaded : Loaded w l v.idx) (i : Fin n)
    (after : OwnedVault w (paymentLedger l v r paid data) i) : OwnedVault w l i := by
  by_cases hv : i = v.idx
  · subst i; exact ⟨loaded.owned, loaded.record, loaded.decoded⟩
  · by_cases hr : i = r.idx
    · subst i; simpa only [OwnedVault, paymentLedger_recipient] using after
    · simpa only [OwnedVault, paymentLedger_frame _ _ _ _ _ i hv hr] using after

/-- A non-initialization success cannot create a new program-owned decodable vault. -/
theorem Success.only_initialization (x : Success w c l slot) (layout : ReceiptLayout w.crypto)
    (i : Fin n) (after : OwnedVault w x.ledger i) (new : ¬ OwnedVault w l i) :
    x.opcode = 0 := by
  cases x with
  | init => rfl
  | withdraw d x => exact False.elim (new (payment_no_creation _ _ _ _ x.loaded i after))
  | claim d x => exact False.elim (new (payment_no_creation _ _ _ _ x.loaded i after))
  | @authorize v t sponsor x =>
    apply False.elim
    apply new
    by_cases hv : i = v.idx
    · subst i; exact ⟨x.loaded.owned, x.loaded.record, x.loaded.decoded⟩
    · simpa only [OwnedVault, Success.ledger, Authorized.ledger, put_other _ _ _ _ hv] using after
  | @execute v t g sponsor extras fields x =>
    apply False.elim
    apply new
    by_cases old : (l i).owner = w.program
    · by_cases hv : i = v.idx
      · subst i; exact ⟨old, x.loaded.record, x.loaded.decoded⟩
      · obtain ⟨_, hd⟩ := x.basalt_other i old hv
        exact ⟨old, by simpa only [Success.ledger, hd] using after.2⟩
    · have change : (x.ledger i).owner ≠ (executeStored l v.idx x.stored i).owner := by
        have owned : (x.ledger i).owner = w.program := after.1
        rw [executeStored_owner, owned]
        exact Ne.symm old
      obtain ⟨r, decoded⟩ := after.2
      exact False.elim (decoded_not_zero decoded (x.invoked.permitted.reassigned x.otherProgram i change after.1))
  | @receipt s r d x =>
    apply False.elim
    obtain ⟨record, decoded⟩ := after.2
    have sizes := decoded_size decoded
    cases x with
    | begin fields parsed parse checks out started =>
      by_cases hr : i = r.idx
      · subst i
        have len := layout.start_length _ _ _ _ _ _ started
        simp only [Success.ledger, ReceiptChange.ledger, put_here] at sizes
        omega
      · apply new
        simpa only [OwnedVault, Success.ledger, ReceiptChange.ledger, put_other _ _ _ _ hr] using after
    | advance fields seed layers parse checks out stepped =>
      by_cases hr : i = r.idx
      · subst i
        have len := layout.step_length _ _ _ stepped
        simp only [Success.ledger, ReceiptChange.ledger, put_here] at sizes
        omega
      · apply new
        simpa only [OwnedVault, Success.ledger, ReceiptChange.ledger, put_other _ _ _ _ hr] using after
    | close fields seed parse checks writable credited refunded =>
      by_cases hr : i = r.idx
      · subst i
        have owner := after.1
        simp only [Success.ledger, ReceiptChange.ledger, put_here, closedReceipt] at owner
        exact w.program_distinct owner.symm
      · by_cases hs : i = s.idx
        · subst i
          apply new
          simpa only [OwnedVault, Success.ledger, ReceiptChange.ledger,
            put_other _ _ _ _ hr, put_here] using after
        · apply new
          simpa only [OwnedVault, Success.ledger, ReceiptChange.ledger,
            put_other _ _ _ _ hr, put_other _ _ _ _ hs] using after

/-- System allocation of any representable length does not create a decodable owned vault. -/
theorem SystemAllocation.no_vault_creation (a : SystemAllocation w l i) (j : Fin n)
    (after : OwnedVault w a.ledger j) : OwnedVault w l j := by
  by_cases same : j = i
  · subst j
    obtain ⟨r, decoded⟩ := after.2
    apply False.elim
    apply decoded_not_zero decoded
    simp [SystemAllocation.ledger, SystemAllocation.data, Slice.length]
  · simpa only [OwnedVault, SystemAllocation.ledger, put_other _ _ _ _ same] using after

/-- Every reachable owned vault has an actual successful initialization in its history. -/
theorem Reachable.vault_origin (h : Reachable w c l) (layout : ReceiptLayout w.crypto)
    (vault : OwnedVault w l i) :
    ∃ entry, Reachable w c entry ∧
      ∃ (oracle : Oracle w c) (time : U64) (refs : List (Ref n)) (data : Bytes)
        (x : Success w c entry time),
        run w c oracle entry time refs data = .ok x ∧ x.opcode = 0 ∧
        ¬ OwnedVault w entry i ∧ OwnedVault w x.ledger i := by
  revert vault
  induction h with
  | genesis l unowned =>
    intro vault
    exact False.elim (unowned i vault.1)
  | system before a ih =>
    intro vault
    exact ih (a.no_vault_creation i vault)
  | @dispatch l before oracle time refs data ih =>
    intro vault
    cases eq : Basalt.Shell.dispatch w c oracle l time refs data with
    | error e =>
      apply ih
      simpa only [commit, eq] using vault
    | ok after =>
      obtain ⟨x, raw, rfl⟩ := dispatch_success eq
      have owned : OwnedVault w x.ledger i := by simpa only [commit, eq] using vault
      by_cases prior : OwnedVault w l i
      · exact ih prior
      · exact ⟨l, before, oracle, time, refs, data, x, raw,
          x.only_initialization layout i owned prior, prior, owned⟩

/-- Concrete 93-byte System allocation produces a blank receipt cell. -/
theorem system_allocate_receipt (empty : (l i).owner = systemId ∧
    (l i).data.length = 0 ∧ (l i).executable = false) :
    ∃ a : SystemAllocation w l i,
      (a.ledger i).owner = w.program ∧ (a.ledger i).data = blank := by
  refine ⟨⟨empty, 93#usize, w.program⟩, ?_, ?_⟩
  · simp [SystemAllocation.ledger]
  · simp [SystemAllocation.ledger, SystemAllocation.data, blank]

/-- Close leaves a reusable empty System cell; allocation can install a new blank receipt. -/
theorem close_reallocate_receipt (x : ReceiptChange w l s r)
    (closed : x.kind = .close) (ordinary : (l r.idx).executable = false) :
    ∃ a : SystemAllocation w x.ledger r.idx,
      (a.ledger r.idx).owner = w.program ∧ (a.ledger r.idx).data = blank := by
  cases x with
  | begin => simp [ReceiptChange.kind] at closed
  | advance => simp [ReceiptChange.kind] at closed
  | close fields seed parse checks writable credited refunded =>
    apply system_allocate_receipt
    simp [ReceiptChange.ledger, closedReceipt, emptyReceiptData, Slice.length, ordinary]

end Basalt.Shell
