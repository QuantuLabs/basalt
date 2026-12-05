/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentNative

/-! # The enrollment ledger from accepted inputs and native funding

The accepted entry reads and the runtime debit and credit suffice to construct the public
initialization certificate. Its record contains the bytes of the extracted five writes.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentNative

namespace Basalt.RuntimeBridge.EnrollmentLedger

variable {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {p v sys : Shell.Ref n}

/-- Native operations update the two account records in invocation order. -/
def accounts (a b : Account) : List Operation → Account × Account
  | [] => (a, b)
  | op :: ops => accounts (op.payer a) (op.vault b) ops

/-- The funding conditions encountered along the actual native calls. -/
def funding (a b : Account) : List Operation → Prop
  | [] => True
  | op :: ops => op.Funding a b ∧ funding (op.payer a) (op.vault b) ops

/-- Exactly the initialization CPI sequence; the zero top-up emits only Allocate and Assign. -/
def programCalls (amount : U64) (owner : Pubkey) : List Operation :=
  (if amount.val = 0 then [] else [.transfer amount]) ++ [.allocate, .assign owner]

/-- Enrollment always emits allocation and assignment. -/
theorem program_calls_nonempty (amount : U64) (owner : Pubkey) :
    programCalls amount owner ≠ [] := by
  by_cases zero : amount.val = 0 <;> simp [programCalls, zero]

/-- Every issued top-up is positive, and the two vault instructions are always issued. -/
theorem program_calls_issued (amount : U64) (owner : Pubkey) :
    ∀ op ∈ programCalls amount owner, op.Issued := by
  intro op mem
  by_cases zero : amount.val = 0
  · simp only [programCalls, zero, ↓reduceIte, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · simp only [programCalls, zero, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Nat.pos_of_ne_zero zero
    all_goals trivial

/-- The native sequence leaves exactly the funded, allocated, program-owned vault and payer. -/
theorem program_accounts (a b : Account) (amount : U64) (owner : Pubkey) :
    accounts a b (programCalls amount owner) =
      ({a with lamports := a.lamports - amount.val},
       {b with lamports := b.lamports + amount.val, data := List.replicate 81 0, owner}) := by
  by_cases zero : amount.val = 0 <;>
    simp [programCalls, accounts, Operation.payer, Operation.vault, zero]

/-- Successful positive funding supplies the exact source conditions of the extracted transfer. -/
theorem program_funding {a b : Account} {amount : U64} {owner : Pubkey}
    (succeeded : funding a b (programCalls amount owner)) (positive : 0 < amount.val) :
    a.data = [] ∧ a.owner = Ids.systemProgram ∧ amount.val ≤ a.lamports ∧
      b.lamports + amount.val < U64_LIMIT := by
  have nonzero := Nat.ne_of_gt positive
  simpa only [programCalls, nonzero, ↓reduceIte, List.cons_append, List.nil_append, funding,
    Operation.Funding, and_true] using succeeded

/-- Successful input observations of the initialization branch before any effectful SDK call. -/
structure Reads (w : Shell.World n) (l : Shell.Ledger n) (p v sys : Shell.Ref n)
    (fields : Shell.Bytes) (domain key : Shell.Addr) (bump : U8) (amount : U64) : Prop where
  parse : Shell.initFields fields = .ok (domain, key)
  distinct : ([p, v, sys].map Shell.Ref.idx).Nodup
  signer : p.signer = true
  flags : p.writable = true ∧ v.writable = true
  system : w.addr sys.idx = Shell.systemId
  empty : (l v.idx).owner = Shell.systemId ∧ (l v.idx).data.length = 0
  nonzero : domain ≠ Shell.systemId ∧ key ≠ Shell.systemId
  found : w.findPda w.program domain key = some (w.addr v.idx, bump)
  topup : amount = UScalar.saturating_sub (max 1#u64 (w.rent 81)) (l v.idx).lamports

/-- The runtime funding conditions imply a successful extracted ledger transfer. -/
private theorem paid {a b : Account} (amount : U64) (rp : CellRep (l p.idx) a)
    (rv : CellRep (l v.idx) b) (funds : funding a b (programCalls amount (pubkey w.program))) :
    ∃ move, Shell.initTransfer (l p.idx) (l v.idx) amount = .ok move := by
  by_cases zero : amount.val = 0
  · obtain ⟨move, ok, _, _⟩ := Shell.initTransfer_zero (l p.idx) (l v.idx) amount zero
    exact ⟨_, ok⟩
  obtain ⟨empty, owner, enough, room⟩ := program_funding funds (Nat.pos_of_ne_zero zero)
  apply InitBridge.transfer_ok _ _ _ (rp.balance ▸ enough) (rv.balance ▸ room)
  intro _
  constructor
  · have eq := rp.owner.symm.trans (owner.trans system_pubkey.symm)
    simpa only [address_pubkey] using congrArg address eq
  · have eq := congrArg List.length (rp.data.symm.trans empty)
    simpa [Slh.bytes] using eq

/-- Source reads and actual native funding determine successful initialization and both changed
records, including every enrollment byte. -/
theorem initialized {fields : Shell.Bytes} {domain key : Shell.Addr} {bump : U8} {amount : U64}
    (reads : Reads w l p v sys fields domain key bump amount) (canonical : Shell.Canonical w)
    {a b : Account} (rp : CellRep (l p.idx) a) (rv : CellRep (l v.idx) b)
    (funds : funding a b (programCalls amount (pubkey w.program)))
    (nativeVault : b.executable = false) :
    ∃ x : Shell.Initialized w l p v sys, Shell.initialize w l p v sys fields = .ok x ∧
      CellRep x.payerCell {a with lamports := a.lamports - amount.val} ∧
      CellRep x.vaultCell {b with
        owner := pubkey w.program, lamports := b.lamports + amount.val
        data := Slh.bytes (Shell.initialData domain key bump).val} := by
  obtain ⟨move, moved⟩ := paid amount rp rv funds
  let rent := max 1#u64 (w.rent 81)
  let credited := {l v.idx with lamports := move.credit}
  let allocated := {credited with data := Slice.from (List.replicate 81 0#u8) (by scalar_tac)}
  let assigned := {allocated with owner := w.program}
  have derived := (canonical _ _ _ _ _ reads.found).1
  have plain : (l v.idx).executable = false := rv.executable.symm.trans nativeVault
  have ca : Shell.initAllocate w (w.addr v.idx) domain key bump credited = .ok allocated := by
    simp [credited, allocated, Shell.initAllocate, Shell.check, derived, reads.empty, plain,
      Bind.bind, Except.bind, pure, Except.pure]
  have cs : Shell.initAssign w (w.addr v.idx) domain key bump allocated = .ok assigned := by
    simp [allocated, credited, assigned, Shell.initAssign, Shell.check, derived, reads.empty.1,
      Bind.bind, Except.bind, pure, Except.pure]
  have topup : amount.val = rent.val - (l v.idx).lamports.val := by
    rw [reads.topup]
    simp only [UScalar.saturating_sub, UScalar.val, Nat.max_eq_right (Nat.zero_le _),
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) rent.bv.isLt)
  have spent := move.spent
  have received := move.received
  have covered : rent.val ≤ move.credit.val := by omega
  let x : Shell.Initialized w l p v sys := {
    fields, domain, key, bump, parsed := reads.parse, payer_signer := reads.signer
    writable := reads.flags, system_program := reads.system, empty_vault := reads.empty
    nonzero := reads.nonzero, canonical := reads.found, rent, rent_call := rfl
    topup := amount, topup_call := reads.topup, transfer := move, transfer_call := moved
    allocated, allocate_call := ca, assigned, assign_call := cs
    postcheck := ⟨rfl, by simp [assigned, allocated, Slice.length], covered⟩ }
  refine ⟨x, InitStages.initialize_complete x, ⟨rp.owner, ?_, rp.data, rp.executable⟩,
    ⟨rfl, ?_, rfl, rv.executable⟩⟩
  · change a.lamports - amount.val = move.debit.val
    rw [rp.balance]; omega
  · change b.lamports + amount.val = move.credit.val
    rw [rv.balance, received]

/-- An accepted public initializer on the distinct opcode-zero envelope is the dispatch result. -/
theorem dispatch_initialized (c : Shell.Callee n) (oracle : Shell.Oracle w c) (slot : U64)
    {x : Shell.Initialized w l p v sys} {fields : Shell.Bytes}
    (distinct : ([p, v, sys].map Shell.Ref.idx).Nodup)
    (started : Shell.initialize w l p v sys fields = .ok x) :
    Shell.dispatch w c oracle l slot [p, v, sys] (0#u8 :: fields) = .ok x.ledger := by
  have bound : 0 < ([p, v, sys] : List (Shell.Ref n)).length ∧
      ([p, v, sys] : List (Shell.Ref n)).length ≤ Shell.maxAccounts := by
    simp only [List.length_cons, List.length_nil]; decide
  simp only [Shell.dispatch, Shell.run, Shell.route, Shell.check, dite_eq_left bound,
    dite_eq_left distinct, show (0#u8).val = 0 from rfl, started, Shell.Success.ledger,
    Bind.bind, Except.bind, pure, Except.pure]

end Basalt.RuntimeBridge.EnrollmentLedger
