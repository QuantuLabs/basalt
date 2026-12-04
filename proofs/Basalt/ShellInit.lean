/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellBase
import Basalt.ShellStorage

/-! # Vault enrollment account model

Models canonical PDA enrollment, conditional payer top-up to the greater of rent and one
lamport, System allocation and assignment, and initial identity bytes. Successful certificates
expose funding, conservation and enrollment-record properties.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

private theorem initFromOption {v : Option α} {e : Err} {a : α}
    (h : fromOption v e = .ok a) : v = some a := by
  cases v <;> simp_all [fromOption]

/-- System transfer arithmetic, with source checks confined to a positive transfer. -/
structure InitTransfer (payer vault : Cell) (amount : U64) where
  debit : U64
  credit : U64
  spent : debit.val + amount.val = payer.lamports.val
  received : credit.val = vault.lamports.val + amount.val
  source : 0 < amount.val → payer.owner = systemId ∧ payer.data.length = 0

/-- Models the requested balance transfer from payer to vault during enrollment. -/
def initTransfer (payer vault : Cell) (amount : U64) :
    Res (InitTransfer payer vault amount) := do
  if hz : amount.val = 0 then
    return ⟨payer.lamports, vault.lamports, by omega, by omega, by omega⟩
  else
    let source ← check (payer.data.length = 0) .argument
    let debit ← observe (fromOption (U64.checked_sub payer.lamports amount) .funds)
    let credit ← observe (fromOption (U64.checked_add vault.lamports amount) .overflow)
    let owned ← check (payer.owner = systemId) .runtime
    have hs : U64.checked_sub payer.lamports amount = some debit.val := initFromOption debit.property
    have ha : U64.checked_add vault.lamports amount = some credit.val := initFromOption credit.property
    have spent : debit.val.val + amount.val = payer.lamports.val := by
      have sub := U64.checked_sub_bv_spec payer.lamports amount
      rw [hs] at sub
      omega
    have received : credit.val.val = vault.lamports.val + amount.val := by
      have add := U64.checked_add_bv_spec vault.lamports amount
      rw [ha] at add
      exact add.2.1
    return ⟨debit.val, credit.val, spent, received, fun _ => ⟨owned.down, source.down⟩⟩

/-- Initialization allocation checks the vault PDA and an empty, nonexecutable System-owned account
before replacing its data with 81 zero bytes. -/
def initAllocate (w : World n) (address domain key : Addr) (bump : U8) (v : Cell) : Res Cell := do
  let _ ← check (w.derivePda w.program domain key bump = some address) .runtime
  let _ ← check (v.owner = systemId ∧ v.data.length = 0 ∧ v.executable = false) .runtime
  return { v with data := Slice.from (List.replicate 81 0#u8) (by scalar_tac) }

/-- Successful System assign model, authorized by the same PDA signer. -/
def initAssign (w : World n) (address domain key : Addr) (bump : U8) (v : Cell) : Res Cell := do
  let _ ← check (w.derivePda w.program domain key bump = some address) .runtime
  let _ ← check (v.owner = systemId) .runtime
  return { v with owner := w.program }

/-- Parses exactly 64 enrollment payload bytes as a 32-byte domain followed by a 32-byte signing
key. -/
def initFields (fields : Bytes) : Res (Addr × Addr) := do
  let (domain, rest) ← chunk 32#usize fields
  return (domain, ← fixed 32#usize rest)

/-- Records successful enrollment checks, the top-up to at least one lamport and modeled rent,
System allocation and assignment, and the final vault bounds. -/
structure Initialized (w : World n) (l : Ledger n) (payer vault system : Ref n) where
  fields : Bytes
  domain : Addr
  key : Addr
  bump : U8
  parsed : initFields fields = .ok (domain, key)
  payer_signer : payer.signer = true
  writable : payer.writable = true ∧ vault.writable = true ∧ system.writable = false
  system_program : w.addr system.idx = systemId ∧ (l system.idx).executable = true
  empty_vault : (l vault.idx).owner = systemId ∧ (l vault.idx).data.length = 0 ∧
    (l vault.idx).executable = false
  nonzero : domain ≠ systemId ∧ key ≠ systemId
  canonical : w.findPda w.program domain key = some (w.addr vault.idx, bump)
  rent : U64
  rent_call : rent = max 1#u64 (w.rent 81)
  topup : U64
  topup_call : topup = UScalar.saturating_sub rent (l vault.idx).lamports
  transfer : InitTransfer (l payer.idx) (l vault.idx) topup
  transfer_call : initTransfer (l payer.idx) (l vault.idx) topup = .ok transfer
  allocated : Cell
  allocate_call : initAllocate w (w.addr vault.idx) domain key bump
    { l vault.idx with lamports := transfer.credit } = .ok allocated
  assigned : Cell
  assign_call : initAssign w (w.addr vault.idx) domain key bump allocated = .ok assigned
  postcheck : assigned.owner = w.program ∧ assigned.data.length = 81 ∧ rent.val ≤ assigned.lamports.val

variable {n : Nat} {w : World n} {l : Ledger n} {payer vault system : Ref n}

/-- The initialization certificate records the canonical PDA, System calls and enrollment bytes. -/
def «initialize» (w : World n) (l : Ledger n) (payer vault system : Ref n) (fields : Bytes) :
    Res (Initialized w l payer vault system) := do
  let parsed ← observe (initFields fields)
  let domain := parsed.val.1
  let key := parsed.val.2
  let signer ← check (payer.signer = true) .signer
  let flags ← check (payer.writable = true ∧ vault.writable = true ∧ system.writable = false) .argument
  let sys ← check (w.addr system.idx = systemId ∧ (l system.idx).executable = true) .program
  let empty ← check ((l vault.idx).owner = systemId ∧ (l vault.idx).data.length = 0 ∧
    (l vault.idx).executable = false) .account
  let nz ← check (domain ≠ systemId ∧ key ≠ systemId) .argument
  let found ← observe (fromOption (w.findPda w.program domain key) .seeds)
  let address ← check (w.addr vault.idx = found.val.1) .seeds
  let rent := max 1#u64 (w.rent 81)
  let topup := UScalar.saturating_sub rent (l vault.idx).lamports
  let moved ← observe (initTransfer (l payer.idx) (l vault.idx) topup)
  let allocated ← observe (initAllocate w (w.addr vault.idx) domain key found.val.2
    { l vault.idx with lamports := moved.val.credit })
  let assigned ← observe (initAssign w (w.addr vault.idx) domain key found.val.2 allocated.val)
  let post ← check (assigned.val.owner = w.program ∧ assigned.val.data.length = 81 ∧
    rent.val ≤ assigned.val.lamports.val) .account
  have canonical : w.findPda w.program domain key = some (w.addr vault.idx, found.val.2) := by
    have h : w.findPda w.program domain key = some found.val := initFromOption found.property
    simpa [address.down] using h
  return {
    fields := fields, domain := domain, key := key, bump := found.val.2, parsed := parsed.property,
    payer_signer := signer.down, writable := flags.down, system_program := sys.down,
    empty_vault := empty.down, nonzero := nz.down, canonical := canonical, rent := rent, rent_call := rfl,
    topup := topup, topup_call := rfl, transfer := moved.val, transfer_call := moved.property,
    allocated := allocated.val, allocate_call := allocated.property,
    assigned := assigned.val, assign_call := assigned.property, postcheck := post.down }

/-- The payer cell produced by the modeled enrollment transfer. -/
def Initialized.payerCell (r : Initialized w l payer vault system) : Cell :=
  { l payer.idx with lamports := r.transfer.debit }

/-- The funded, assigned, initialized vault cell. -/
def Initialized.vaultCell (r : Initialized w l payer vault system) : Cell :=
  { r.assigned with data := initialData r.domain r.key r.bump }

/-- Actual finite ledger writes; distinctness is supplied by instruction dispatch. -/
def Initialized.ledger (r : Initialized w l payer vault system) : Ledger n :=
  put (put l payer.idx r.payerCell) vault.idx r.vaultCell

theorem initAllocate_shape {w : World n} {address domain key : Addr} {bump : U8} {v out : Cell}
    (h : initAllocate w address domain key bump v = .ok out) :
    out = { v with data := Slice.from (List.replicate 81 0#u8) (by scalar_tac) } := by
  by_cases hs : w.derivePda w.program domain key bump = some address
  · by_cases hv : v.owner = systemId ∧ v.data.length = 0 ∧ v.executable = false
    · simpa only [initAllocate, check, dite_eq_left hs, dite_eq_left hv, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] using h.symm
    · simp only [initAllocate, check, dite_eq_left hs, dite_eq_right hv, Bind.bind, Except.bind, reduceCtorEq] at h
  · simp [initAllocate, check, hs, Bind.bind, Except.bind] at h

theorem initAssign_shape {w : World n} {address domain key : Addr} {bump : U8} {v out : Cell}
    (h : initAssign w address domain key bump v = .ok out) :
    out = { v with owner := w.program } := by
  by_cases hs : w.derivePda w.program domain key bump = some address
  · by_cases hv : v.owner = systemId
    · simpa [initAssign, check, hs, hv, Bind.bind, Except.bind, pure, Except.pure] using h.symm
    · simp [initAssign, check, hs, hv, Bind.bind, Except.bind] at h
  · simp [initAssign, check, hs, Bind.bind, Except.bind] at h

theorem Initialized.credit (r : Initialized w l payer vault system) :
    r.vaultCell.lamports = r.transfer.credit := by
  simp [Initialized.vaultCell, initAssign_shape r.assign_call, initAllocate_shape r.allocate_call]

theorem Initialized.frame (r : Initialized w l payer vault system) (i : Fin n)
    (hp : i ≠ payer.idx) (hv : i ≠ vault.idx) : r.ledger i = l i := by
  simp [Initialized.ledger, put_other, hp, hv]

theorem Initialized.payer_effect (r : Initialized w l payer vault system)
    (distinct : payer.idx ≠ vault.idx) : r.ledger payer.idx = r.payerCell := by
  simp [Initialized.ledger, distinct]

/-- For every Initialized certificate, its exit ledger at the vault index equals its constructed
vaultCell. -/
theorem Initialized.vault_effect (r : Initialized w l payer vault system) :
    r.ledger vault.idx = r.vaultCell := by simp [Initialized.ledger]

theorem Initialized.total (r : Initialized w l payer vault system)
    (distinct : payer.idx ≠ vault.idx) : total r.ledger = total l := by
  apply total_pair distinct
  · rw [r.payer_effect distinct, r.vault_effect, r.credit]
    change r.transfer.debit.val + r.transfer.credit.val = _
    have hs := r.transfer.spent
    have hc := r.transfer.received
    omega
  · intro i hp hv
    rw [r.frame i hp hv]

theorem Initialized.topup_exact (r : Initialized w l payer vault system) :
    r.topup.val = r.rent.val - (l vault.idx).lamports.val := by
  rw [r.topup_call]
  simp only [UScalar.saturating_sub, UScalar.val, Nat.max_eq_right (Nat.zero_le _),
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have bound := r.rent.bv.isLt
  exact lt_of_le_of_lt (Nat.sub_le _ _) bound

theorem Initialized.balance_math (r : Initialized w l payer vault system) :
    r.payerCell.lamports.val = (l payer.idx).lamports.val - r.topup.val ∧
    r.vaultCell.lamports.val = (l vault.idx).lamports.val +
      (r.rent.val - (l vault.idx).lamports.val) := by
  have hs := r.transfer.spent
  have hc := r.transfer.received
  rw [r.credit]
  change r.transfer.debit.val = _ ∧ _
  rw [r.topup_exact] at hs hc ⊢
  omega

theorem initTransfer_zero (payer vault : Cell) (amount : U64) (zero : amount.val = 0) :
    ∃ r, initTransfer payer vault amount = .ok r ∧
      r.debit = payer.lamports ∧ r.credit = vault.lamports := by
  simp [initTransfer, zero, pure, Except.pure]

/-- Successful enrollment turns an empty System-owned vault at the returned PDA into an 81-byte
program-owned record with the supplied domain, key and bump, nonce zero, base allocation, and zero
plan fields. -/
theorem Initialized.enrollment_record (r : Initialized w l payer vault system) :
    (l vault.idx).owner = systemId ∧ (l vault.idx).data.length = 0 ∧
    w.findPda w.program r.domain r.key = some (w.addr vault.idx, r.bump) ∧
    (r.ledger vault.idx).owner = w.program ∧ (r.ledger vault.idx).data.length = 81 ∧
    decode (r.ledger vault.idx).data = .ok (some
      { domain := r.domain, key := r.key, nonce := 0#u64, bump := r.bump,
        extended := false, head := Array.repeat 32#usize 0#u8, expiry := 0#u64 }) := by
  rw [r.vault_effect]
  exact ⟨r.empty_vault.1, r.empty_vault.2.1, r.canonical, r.postcheck.1,
    initialData_length _ _ _, initialized_decode _ _ _⟩

/-- The selected bump derives the vault, and no greater successful bump exists for the enrollment. -/
theorem Initialized.canonical_bump (r : Initialized w l payer vault system) (search : Canonical w) :
    w.derivePda w.program r.domain r.key r.bump = some (w.addr vault.idx) ∧
    ∀ b a, w.derivePda w.program r.domain r.key b = some a → b.val ≤ r.bump.val :=
  search _ _ _ _ _ r.canonical

end Basalt.Shell
