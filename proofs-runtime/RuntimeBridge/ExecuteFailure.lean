/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteTrace
import Basalt.Entry

/-! # Refusal of the signed external call

A refused runtime step can occur after earlier successful message instructions. The bank commits
its fee-payer and durable-nonce rollback records and keeps every other application account.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge.ExecuteTrace

/-- A successful message prefix continues at precisely its returned table and next instruction
index. -/
private theorem continue_at {W : World} {all : List Bytes} {s m : TxState} {k : Nat}
    {pre tail : List Frame} {r : Except TxError TxState} (first : ProcMessage W all s pre k (.ok m))
    (rest : ProcMessage W all m tail (k+pre.length) r) : ProcMessage W all s (pre++tail) k r := by
  generalize eq : (Except.ok m : Except TxError TxState) = output at first
  induction first with
  | nil => cases eq; simpa using rest
  | precompile selected ok _ ih =>
    refine .precompile selected ok (ih ?_ eq)
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest
  | precompileFail => cases eq
  | instr selected ok _ ih =>
    refine .instr selected ok (ih ?_ eq)
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest
  | instrFail => cases eq

/-- A specific failed instruction after an admitted prefix gives its actual message error index,
processed rollback outcome and original value for every account outside the payer and validated
nonce. No transaction-failure or final-account premise is needed. -/
theorem failed_transaction {B : BankEnv} {tx : Tx} {old : Accounts} {pay : Account}
    {nonce : Option (Pubkey × Account)} {pre rest : List Frame} {f : Frame} {s : TxState}
    {e : InstrError} (bank : tx.bankCheck = none) (validated : validateNonce B old tx = .ok nonce)
    (charged : validateFeePayer B old tx = .ok pay) (load : checkLoad B old tx = .ok ())
    (frames : tx.message.frames B.prof = pre ++ f :: rest)
    (prior : ProcMessage (B.world tx) tx.allData
      (initTxState tx.message.keys (loadedAccounts B old tx pay)) pre 0 (.ok s))
    (regular : isPrecompile (B.world tx).prof (s.key f.programIdx) = false)
    (failed : ProcInstr (B.world tx) s f (.error e)) :
    let error := TxError.InstructionError pre.length e
    let rolled := commitRollback tx old pay nonce
    ProcTx B old tx rolled (.executed (.error error)) ∧
      ∀ key, key ≠ tx.payerKey → (∀ a record, nonce = some (a,record) → key ≠ a) →
        rolled key = old key := by
  have refused : ProcMessage (B.world tx) tx.allData s (f :: rest) pre.length
      (.error (.InstructionError pre.length e)) := .instrFail regular failed
  have message := continue_at prior (by simpa using refused)
  rw [← frames] at message
  have txRun := ProcTx.executedErr bank validated charged load (Execute.fail message)
  refine ⟨txRun,?_⟩
  intro key other ordinary
  exact refusal_keeps_account txRun (by simp) key other fun a record checked =>
    ordinary a record (Except.ok.inj (validated.symm.trans checked))

/-- A decreased balance yields the extracted Funds refusal, its translated InsufficientFunds
program error, and the same Solanalib error when the SDK returns that builtin error word. -/
theorem held_refusal {W : World} (c : InvCtx) (s : InvState) {old fresh : Nat}
    (oldFits : old < U64_LIMIT) (freshFits : fresh < U64_LIMIT) (debit : fresh < old) :
    basalt_core.held (word64 old) (word64 fresh) = .ok (.Err .Funds) ∧
      basalt.entry.refuse .Funds = .ok .InsufficientFunds ∧
      Exec W (.invoke c s [] (.exit (InstrError.builtin 6)) (.error .InsufficientFunds)) := by
  refine ⟨?_,rfl,?_⟩
  · simpa only [word64_val oldFits,word64_val freshFits,ite_eq_left debit] using
      Basalt.held_result (word64 old) (word64 fresh)
  · exact Exec.exitErr (n := InstrError.builtin 6) (by decide)

end Basalt.RuntimeBridge.ExecuteTrace
