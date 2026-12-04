/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.InitBridge

/-! # Enrollment through native System stages

Composes conditional top-up, allocation and assignment into the payer and assigned vault
required by account-model initialization. The native sequence stops before the 81 enrollment
bytes are written.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge.InitStages

variable {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {p v sys : Shell.Ref n}

private theorem observed {α : Type} {m : Shell.Res α} {x : α} (h : m = .ok x) :
    Shell.observe m = .ok ⟨x, h⟩ := by cases h; rfl

/-- All the recorded source checks and public subcall equations suffice for raw initialization. -/
theorem initialize_complete (x : Shell.Initialized w l p v sys) :
    Shell.initialize w l p v sys x.fields = .ok x := by
  rcases x with ⟨fields, domain, key, bump, parsed, signer, writable, sysKey, empty, nz, canonical,
    rent, rfl, topup, rfl, payment, moved, allocated, allocate, assigned, assign, post⟩
  have found : Shell.fromOption (w.findPda w.program domain key) .seeds =
      .ok (w.addr v.idx, bump) := by rw [canonical]; rfl
  simp only [Shell.initialize, observed parsed, Shell.check, dite_eq_left signer,
    dite_eq_left writable, dite_eq_left sysKey, dite_eq_left empty, dite_eq_left nz,
    observed found, eq_self, dite_true, Bind.bind, Except.bind, observed moved,
    observed allocate, observed assign, dite_eq_left post, pure, Except.pure]

/-- The subcall contexts have the roles obtained from the two actual CPI preparations. -/
def systemContext (ts : TxState) (program : Nat) (accounts : List InstrAcct)
    (bytes : Bytes) (release : Release) : SysCtx := ⟨ts, ⟨program, accounts, bytes⟩, release⟩

/-- Valid parsed enrollment inputs, canonical PDA linkage, successful native top-up, allocation and
assignment, and a final native vault balance covering both one lamport and base rent yield
successful raw shell initialization and matching native payer and assigned vault records at the
boundary before enrollment bytes are written. -/
theorem initialize_from_subcalls {P : Prims} {ts moved alloc assigned : TxState}
    (release : Release) (fields : Shell.Bytes) (domain key : Shell.Addr) (b : U8)
    (rep : Represents w l ts) (parse : Shell.initFields fields = .ok (domain, key))
    (distinct : ([p, v, sys].map Shell.Ref.idx).Nodup) (signer : p.signer = true)
    (flags : p.writable = true ∧ v.writable = true ∧ sys.writable = false)
    (system : w.addr sys.idx = Shell.systemId ∧ (l sys.idx).executable = true)
    (initial : (l v.idx).owner = Shell.systemId ∧ (l v.idx).data.length = 0 ∧
      (l v.idx).executable = false) (nonzero : domain ≠ Shell.systemId ∧ key ≠ Shell.systemId)
    (find : w.findPda = findPda P) (derive : w.derivePda = derivePda P)
    (found : findPda P w.program domain key = some (w.addr v.idx, b))
    (c : Shell.Callee n) (o : Shell.Oracle w c) (slot : U64)
    (amount : U64) (topup : amount = UScalar.saturating_sub (max 1#u64 (w.rent 81))
      (l v.idx).lamports)
    (transfer : InitSystem.conditionalTransfer (systemContext ts sys.idx.val
      [⟨p.idx.val, true, true⟩, ⟨v.idx.val, false, true⟩] (u32le 2 ++ u64le amount.val) release)
      ts 0 1 amount.val = .ok moved)
    (allocate : sysAllocate (systemContext moved sys.idx.val [⟨v.idx.val, true, true⟩]
      (u32le 8 ++ u64le 81) release) moved 0 (pubkey (w.addr v.idx), none) 81 = .ok alloc)
    (assign : sysAssign (systemContext alloc sys.idx.val [⟨v.idx.val, true, true⟩]
      (u32le 1 ++ (pubkey w.program).bytes) release) alloc 0
      (pubkey (w.addr v.idx), none) (pubkey w.program) = .ok assigned)
    (loadedMoved : v.idx.val < moved.accts.length) (loadedAlloc : v.idx.val < alloc.accts.length)
    (systemKey : alloc.key sys.idx.val = Ids.systemProgram)
    (rentCheck : (max 1#u64 (w.rent 81)).val ≤ (assigned.acct v.idx.val).lamports) :
    ∃ x : Shell.Initialized w l p v sys,
      Shell.dispatch w c o l slot [p, v, sys] (0#u8 :: fields) = .ok x.ledger ∧
      CellRep x.payerCell (assigned.acct p.idx.val) ∧
      CellRep x.assigned (assigned.acct v.idx.val) := by
  let ct := systemContext ts sys.idx.val [⟨p.idx.val, true, true⟩, ⟨v.idx.val, false, true⟩]
    (u32le 2 ++ u64le amount.val) release
  let ca := systemContext moved sys.idx.val [⟨v.idx.val, true, true⟩]
    (u32le 8 ++ u64le 81) release
  let cs := systemContext alloc sys.idx.val [⟨v.idx.val, true, true⟩]
    (u32le 1 ++ (pubkey w.program).bytes) release
  have sep : p.idx.val ≠ v.idx.val := by
    intro eq
    exact (List.nodup_cons.mp distinct).1 (by simp [Fin.ext eq])
  have sysKey : ts.key sys.idx.val = Ids.systemProgram := by
    rw [rep.key, system.1, system_pubkey]
  obtain ⟨payment, callT, payerCell, vaultCell⟩ :=
    InitBridge.transfer_subcall (c := ct) (src := 0) (dst := 1) _ _ amount
      (rep.cell p.idx) (rep.cell v.idx)
      (rep.accountCount.symm ▸ p.idx.isLt) (rep.accountCount.symm ▸ v.idx.isLt) sep sysKey transfer
  change CellRep {l p.idx with lamports := payment.debit} (moved.acct p.idx.val) at payerCell
  change CellRep {l v.idx with lamports := payment.credit} (moved.acct v.idx.val) at vaultCell
  have plain : (moved.acct v.idx.val).executable = false := vaultCell.executable.trans initial.2.2
  obtain ⟨allocated, callA, newVault⟩ :=
    InitBridge.allocate_subcall (c := ca) (j := 0) vaultCell derive found plain loadedMoved allocate
  change CellRep allocated (alloc.acct v.idx.val) at newVault
  have shape : allocated = _ := Shell.initAllocate_shape callA
  have oldOwner : (alloc.acct v.idx.val).owner = Ids.systemProgram := by
    simpa only [shape, initial.1, system_pubkey] using newVault.owner
  have unassigned : (alloc.acct v.idx.val).owner ≠ pubkey w.program := by
    rw [oldOwner, ← system_pubkey]
    intro eq
    exact w.program_distinct (by simpa only [address_pubkey] using congrArg address eq.symm)
  obtain ⟨callS, assignedVault⟩ :=
    InitBridge.assign_subcall (c := cs) (j := 0) newVault derive found unassigned
      loadedAlloc systemKey assign
  let finalCell := {allocated with owner := w.program}
  have accepted : finalCell.owner = w.program ∧ finalCell.data.length = 81 ∧
      (max 1#u64 (w.rent 81)).val ≤ finalCell.lamports.val := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [finalCell, shape, Slice.length]
    · exact assignedVault.balance ▸ rentCheck
  let x : Shell.Initialized w l p v sys := {
    fields, domain, key, bump := b, parsed := parse, payer_signer := signer, writable := flags
    system_program := system, empty_vault := initial, nonzero, canonical := find ▸ found
    rent := max 1#u64 (w.rent 81), rent_call := rfl, topup := amount, topup_call := topup
    transfer := payment, transfer_call := callT, allocated, allocate_call := callA
    assigned := finalCell, assign_call := callS, postcheck := accepted }
  have keepsAlloc := (InitSystem.allocate_result (c := ca) (j := 0) loadedMoved
    allocate).2.2.2.2.2 p.idx.val sep
  have keepsAssign := (InitSystem.assign_result (c := cs) (j := 0) loadedAlloc systemKey
    assign).2.1 p.idx.val sep
  refine ⟨x, ?_, ?_, assignedVault⟩
  · have matchFields : x.fields = fields := rfl
    have started := initialize_complete x
    rw [matchFields] at started
    have bound : 0 < ([p, v, sys] : List (Shell.Ref n)).length ∧
        ([p, v, sys] : List (Shell.Ref n)).length ≤ Shell.maxAccounts := by
      simp only [List.length_cons, List.length_nil]; decide
    simp only [Shell.dispatch, Shell.run, Shell.route, Shell.check, dite_eq_left bound,
      dite_eq_left distinct, show (0#u8).val = 0 from rfl, started, Shell.Success.ledger,
      Bind.bind, Except.bind, pure, Except.pure]
  · change CellRep {l p.idx with lamports := payment.debit} (assigned.acct p.idx.val)
    rw [keepsAssign, keepsAlloc]
    exact payerCell

end Basalt.RuntimeBridge.InitStages
