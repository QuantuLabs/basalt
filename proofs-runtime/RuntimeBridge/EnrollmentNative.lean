/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.InitStages
import RuntimeBridge.Execution

/-! # Enrollment across a native instruction's push and pop

The three System instructions in `program/src/entry.rs` run on the account table supplied by
CPI synchronization. Push, reset and pop can change transaction metadata between native calls.
-/

open Solanalib.Runtime Aeneas.Std

namespace Basalt.RuntimeBridge.EnrollmentNative

/-- The nonzero top-up and the two signed System operations used by initialization. -/
inductive Operation where
  | transfer (amount : U64)
  | allocate
  | assign (owner : Pubkey)

/-- Prepared System instruction, including the complete ordered roles and encoded payload. -/
def Operation.frame (i j sys : Nat) : Operation → Frame
  | .transfer amount => ⟨sys, [⟨i, true, true⟩, ⟨j, false, true⟩],
      u32le 2 ++ u64le amount.val⟩
  | .allocate => ⟨sys, [⟨j, true, true⟩], u32le 8 ++ u64le 81⟩
  | .assign owner => ⟨sys, [⟨j, true, true⟩], u32le 1 ++ owner.bytes⟩

/-- Native changes to the payer record. -/
def Operation.payer (a : Account) : Operation → Account
  | .transfer amount => {a with lamports := a.lamports - amount.val}
  | _ => a

/-- Native changes to the vault record before enrollment stores. -/
def Operation.vault (a : Account) : Operation → Account
  | .transfer amount => {a with lamports := a.lamports + amount.val}
  | .allocate => {a with data := List.replicate 81 0}
  | .assign owner => {a with owner}

/-- The System transfer branch is issued only for a positive top-up. -/
def Operation.Issued : Operation → Prop
  | .transfer amount => 0 < amount.val
  | _ => True

/-- Successful System transfer bounds both balances and accepts the selected funding account. -/
def Operation.Funding (payer vault : Account) : Operation → Prop
  | .transfer amount => payer.data = [] ∧ payer.owner = Ids.systemProgram ∧
      amount.val ≤ payer.lamports ∧ vault.lamports + amount.val < U64_LIMIT
  | _ => True

/-- A successful inner instruction with native System selected executes the decoded operation.
For ordinary payer and vault indices its post-pop table gives both full account records. -/
theorem native_accounts {W : World} {ts out : TxState} {i j sys : Nat} (op : Operation)
    (issued : op.Issued) (hi : i < ts.accts.length) (hj : j < ts.accts.length) (neq : i ≠ j)
    (ordinaryP : ¬ IsIxSysvar ts.keys i) (ordinaryV : ¬ IsIxSysvar ts.keys j)
    (system : ts.key sys = Ids.systemProgram)
    (selected : ∀ pushed, push W.prof ts (op.frame i j sys) = .ok pushed →
      dispatch W (resetReturnData pushed) (op.frame i j sys) = .builtin .system)
    (run : ProcInstr W ts (op.frame i j sys) (.ok out)) :
    out.acct i = op.payer (ts.acct i) ∧ out.acct j = op.vault (ts.acct j) ∧
      op.Funding (ts.acct i) (ts.acct j) := by
  obtain ⟨pushed, body, pushOk, ran, popOk⟩ := instruction_body run
  let entry := resetReturnData pushed
  have frame := (push_spec pushOk).1
  have payer : entry.acct i = ts.acct i := frame.other i ordinaryP
  have vault : entry.acct j = ts.acct j := frame.other j ordinaryV
  have ib : i < entry.accts.length := frame.length.symm ▸ hi
  have jb : j < entry.accts.length := frame.length.symm ▸ hj
  have key : entry.key sys = Ids.systemProgram := by
    change pushed.keys.getD sys default = _
    rw [frame.keys]; exact system
  have final (k : Nat) : out.acct k = body.acct k := by
    simp only [TxState.acct, (pop_spec popOk).2.1]
  have native := selected pushed pushOk
  rw [final i, final j]
  cases op with
  | transfer amount =>
    have call := InitCpi.native_result native (InitCpi.transfer_process W.prof W.prims
      entry sys i j amount) ran
    obtain ⟨_, _, _, empty, owner, funds, room, debit, credit, _⟩ :=
      InitSystem.transfer_result (c := ⟨entry, (Operation.transfer amount).frame i j sys,
        W.prof.release⟩) (ts := entry) (src := 0) (dst := 1) issued ib jb neq key call
    change body.acct i = {entry.acct i with lamports := (entry.acct i).lamports - amount.val}
      at debit
    change body.acct j = {entry.acct j with lamports := (entry.acct j).lamports + amount.val}
      at credit
    exact ⟨payer ▸ debit, vault ▸ credit,
      by simpa only [Operation.Funding, payer, vault] using
        (show (entry.acct i).data = [] ∧ (entry.acct i).owner = Ids.systemProgram ∧
          amount.val ≤ (entry.acct i).lamports ∧
          (entry.acct j).lamports + amount.val < U64_LIMIT from ⟨empty, owner, funds, room⟩)⟩
  | allocate =>
    have call := InitCpi.native_result native (InitCpi.allocate_process W.prof W.prims
      entry sys j) ran
    obtain ⟨_, _, _, _, allocated, other⟩ := InitSystem.allocate_result
      (c := ⟨entry, Operation.allocate.frame i j sys, W.prof.release⟩)
      (ts := entry) (j := 0) jb call
    exact ⟨(other i neq).trans payer, vault ▸ allocated, trivial⟩
  | assign owner =>
    have call := InitCpi.native_result native (InitCpi.assign_process W.prof W.prims
      entry sys j owner) ran
    obtain ⟨assigned, other, _⟩ := InitSystem.assign_result
      (c := ⟨entry, (Operation.assign owner).frame i j sys, W.prof.release⟩)
      (ts := entry) (j := 0) jb key call
    exact ⟨(other i neq).trans payer, vault ▸ assigned, trivial⟩


/-- System's three possible frames make only the payer or the vault writable. -/
theorem native_writable {p v sys i : Nat} {op : Operation}
    (member : WritableTx (op.frame p v sys) i) : i = p ∨ i = v := by
  obtain ⟨ia, ha, eq, _⟩ := member
  cases op with
  | transfer =>
    simp only [Operation.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl eq.symm
    · exact Or.inr eq.symm
  | allocate | assign =>
    obtain rfl := List.mem_singleton.mp ha
    exact Or.inr eq.symm

/-- An admitted push selects the registered System builtin on the native-owned System key. -/
theorem native_selection {W : World} {ts pushed : TxState} {p v sys : Nat} {op : Operation}
    (key : ts.key sys = Ids.systemProgram) (owned : (ts.acct sys).owner = Ids.nativeLoader)
    (ordinary : ¬ IsIxSysvar ts.keys sys) (builtin : W.builtins Ids.systemProgram = some .system)
    (pushOk : push W.prof ts (op.frame p v sys) = .ok pushed) :
    dispatch W (resetReturnData pushed) (op.frame p v sys) = .builtin .system := by
  have preserve := (push_spec pushOk).1
  have pid : (resetReturnData pushed).key sys = Ids.systemProgram := by
    change pushed.keys.getD sys default = _
    rw [preserve.keys]; exact key
  have owner : ((resetReturnData pushed).acct sys).owner = Ids.nativeLoader :=
    (congrArg Account.owner (preserve.other sys ordinary)).trans owned
  have index : (op.frame p v sys).programIdx = sys := by cases op <;> rfl
  simp [dispatch, index, pid, owner, builtin]

end Basalt.RuntimeBridge.EnrollmentNative
