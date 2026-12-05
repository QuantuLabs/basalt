/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.InitCpi
import RuntimeBridge.InitSystem

/-! # Initialization System-call correspondence

Connects successful native System transfer, allocate and assign operations to the account
model's enrollment effects at the actual inner-call account indices.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge.InitBridge

private theorem system_owner {cell : Shell.Cell} {a : Account}
    (rep : CellRep cell a) (owner : a.owner = Ids.systemProgram) : cell.owner = Shell.systemId := by
  have eq := rep.owner.symm.trans (owner.trans system_pubkey.symm)
  simpa only [address_pubkey] using congrArg address eq

private theorem empty_length {cell : Shell.Cell} {a : Account}
    (rep : CellRep cell a) (empty : a.data = []) : cell.data.length = 0 := by
  have len := congrArg List.length (rep.data.symm.trans empty)
  simpa [Slh.bytes] using len

private theorem observed {α : Type} {m : Shell.Res α} {x : α} (h : m = .ok x) :
    Shell.observe m = .ok ⟨x, h⟩ := by cases h; rfl

/-- Sufficient funding and the positive-transfer source checks give the public transfer result. -/
theorem transfer_ok (p v : Shell.Cell) (amount : U64)
    (enough : amount.val ≤ p.lamports.val) (fits : v.lamports.val + amount.val < U64_LIMIT)
    (source : 0 < amount.val → p.owner = Shell.systemId ∧ p.data.length = 0) :
    ∃ move, Shell.initTransfer p v amount = .ok move := by
  by_cases zero : amount.val = 0
  · simp [Shell.initTransfer, zero, pure, Except.pure]
  have ok := source (Nat.pos_of_ne_zero zero)
  have minus := U64.checked_sub_bv_spec p.lamports amount
  cases sub : U64.checked_sub p.lamports amount with
  | none => rw [sub] at minus; omega
  | some debit =>
    have plus := U64.checked_add_bv_spec v.lamports amount
    cases add : U64.checked_add v.lamports amount with
    | none =>
      rw [add] at plus
      simp only [U64.max_eq] at plus
      change v.lamports.val + amount.val < 2^64 at fits
      omega
    | some credit =>
      have debitEq : Shell.fromOption (U64.checked_sub p.lamports amount) .funds = .ok debit := by
        rw [sub]; rfl
      have creditEq : Shell.fromOption (U64.checked_add v.lamports amount) .overflow =
          .ok credit := by rw [add]; rfl
      simp only [Shell.initTransfer, dite_eq_right zero, Shell.check, dite_eq_left ok.2,
        observed debitEq, observed creditEq, dite_eq_left ok.1, Bind.bind, Except.bind,
        pure, Except.pure, Except.ok.injEq, exists_eq']

/-- For distinct valid represented payer and vault accounts, a skipped or successful native System
transfer yields the shell transfer result and exact represented debit and credit records. -/
theorem transfer_subcall {c : SysCtx} {ts out : TxState} {src dst : Nat}
    (p v : Shell.Cell) (amount : U64) (payer : CellRep p (ts.acct (c.acctAt src).txIdx))
    (vault : CellRep v (ts.acct (c.acctAt dst).txIdx))
    (s : (c.acctAt src).txIdx < ts.accts.length) (d : (c.acctAt dst).txIdx < ts.accts.length)
    (distinct : (c.acctAt src).txIdx ≠ (c.acctAt dst).txIdx)
    (system : ts.key c.f.programIdx = Ids.systemProgram)
    (run : InitSystem.conditionalTransfer c ts src dst amount.val = .ok out) :
    ∃ move, Shell.initTransfer p v amount = .ok move ∧
      CellRep {p with lamports := move.debit} (out.acct (c.acctAt src).txIdx) ∧
      CellRep {v with lamports := move.credit} (out.acct (c.acctAt dst).txIdx) := by
  by_cases zero : amount.val = 0
  · have eq : ts = out := by simpa [InitSystem.conditionalTransfer, zero] using run
    subst out
    obtain ⟨m, hm⟩ := transfer_ok p v amount (by omega)
      (by rw [zero, Nat.add_zero]; exact v.lamports.bv.isLt) (by omega)
    have spent := m.spent
    have credited := m.received
    refine ⟨m, hm, ⟨payer.owner, ?_, payer.data, payer.executable⟩,
      ⟨vault.owner, ?_, vault.data, vault.executable⟩⟩
    · change _ = m.debit.val; rw [payer.balance]; omega
    · change _ = m.credit.val; rw [vault.balance]; omega
  · have native : sysTransfer c ts src dst amount.val = .ok out := by
      simpa only [InitSystem.conditionalTransfer, zero, ite_false] using run
    obtain ⟨_, _, _, empty, owner, funds, room, debit, credit, _⟩ :=
      InitSystem.transfer_result (Nat.pos_of_ne_zero zero) s d distinct system native
    rw [payer.balance] at funds
    rw [vault.balance] at room
    obtain ⟨m, hm⟩ := transfer_ok p v amount funds room
      (fun _ => ⟨system_owner payer owner, empty_length payer empty⟩)
    have spent := m.spent
    rw [debit, credit]
    refine ⟨m, hm, ⟨payer.owner, ?_, payer.data, payer.executable⟩,
      ⟨vault.owner, ?_, vault.data, vault.executable⟩⟩
    · change (ts.acct _).lamports - amount.val = m.debit.val
      rw [payer.balance]; omega
    · change (ts.acct _).lamports + amount.val = m.credit.val
      rw [vault.balance, m.received]

variable {n : Nat} {w : Shell.World n}

/-- Given a represented vault, canonical derivation and the normalized SDK account-info premise that
the vault is nonexecutable, successful native allocation gives the matching Shell allocation and
zero-filled 81-byte record. -/
theorem allocate_subcall {c : SysCtx} {ts out : TxState} {j : Nat} {addr domain key : Shell.Addr}
    {b : U8} {cell : Shell.Cell} {P : Prims} (rep : CellRep cell (ts.acct (c.acctAt j).txIdx))
    (linked : w.derivePda = derivePda P) (found : findPda P w.program domain key = some (addr, b))
    (plain : (ts.acct (c.acctAt j).txIdx).executable = false)
    (valid : (c.acctAt j).txIdx < ts.accts.length)
    (run : sysAllocate c ts j (pubkey addr, none) 81 = .ok out) :
    ∃ allocated, Shell.initAllocate w addr domain key b cell = .ok allocated ∧
      CellRep allocated (out.acct (c.acctAt j).txIdx) := by
  obtain ⟨_, _, owner, empty, changed, _⟩ := InitSystem.allocate_result valid run
  have derived := (find_pda_canonical _ _ _ _ _ _ found).1
  have input := And.intro (system_owner rep owner)
    (And.intro (empty_length rep empty) (rep.executable.symm.trans plain))
  refine ⟨{cell with data := Slice.from (List.replicate 81 0#u8) (by scalar_tac)}, ?_, ?_⟩
  · simp [Shell.initAllocate, Shell.check, linked, derived, input,
      Bind.bind, Except.bind, pure, Except.pure]
  · rw [changed]
    exact ⟨rep.owner, rep.balance, by simp [Slh.bytes], rep.executable⟩

/-- A successful native System assignment of a valid represented vault not yet owned by the caller,
with linked canonical PDA derivation, yields the shell owner update and its runtime representation.
-/
theorem assign_subcall {c : SysCtx} {ts out : TxState} {j : Nat} {addr domain key : Shell.Addr}
    {b : U8} {cell : Shell.Cell} {P : Prims} (rep : CellRep cell (ts.acct (c.acctAt j).txIdx))
    (linked : w.derivePda = derivePda P) (found : findPda P w.program domain key = some (addr, b))
    (unassigned : (ts.acct (c.acctAt j).txIdx).owner ≠ pubkey w.program)
    (valid : (c.acctAt j).txIdx < ts.accts.length)
    (system : ts.key c.f.programIdx = Ids.systemProgram)
    (run : sysAssign c ts j (pubkey addr, none) (pubkey w.program) = .ok out) :
    Shell.initAssign w addr domain key b cell = .ok {cell with owner := w.program} ∧
      CellRep {cell with owner := w.program} (out.acct (c.acctAt j).txIdx) := by
  obtain ⟨changed, _, fast | ⟨_, _, owner, _⟩⟩ := InitSystem.assign_result valid system run
  · exact False.elim (unassigned fast.1)
  · have derived := (find_pda_canonical _ _ _ _ _ _ found).1
    refine ⟨?_, ?_⟩
    · simp [Shell.initAssign, Shell.check, linked, derived, system_owner rep owner,
        Bind.bind, Except.bind, pure, Except.pure]
    · rw [changed]
      exact ⟨rfl, rep.balance, rep.data, rep.executable⟩

end Basalt.RuntimeBridge.InitBridge
