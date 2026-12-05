/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellInit
import Basalt.ShellWallet
import Basalt.ShellExecute
import Basalt.ShellReceipt

/-! # Instruction success and account commit

Defines opcode routing and successful instruction certificates for the account model and
projects each successful exit ledger. Application-account commit preserves the input ledger on
refusal.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

/-- A successful instruction carries its initialization, withdrawal, authorization, claim,
execution, or receipt result and any required pairwise account distinctness. -/
inductive Success (w : World n) (callee : Callee n) (l : Ledger n) (slot : U64) where
  | init {p v s} (distinct : p.idx ≠ v.idx) (x : Initialized w l p v s)
  | withdraw {v r t s} (distinct : v.idx ≠ r.idx) (x : Withdrawn w l slot v r t s)
  | authorize {v t s} (x : Authorized w l slot v t s)
  | claim {v r} (distinct : v.idx ≠ r.idx) (x : Claimed w l slot v r)
  | execute {v t g s extras fields} (x : Executed w callee l slot v t g s extras fields)
  | receipt {s r} (distinct : s.idx ≠ r.idx) (x : ReceiptChange w l s r)

variable {n : Nat} {w : World n} {callee : Callee n} {l : Ledger n} {slot : U64}

/-- Returns the ending ledger carried by a successful branch. -/
def Success.ledger : Success w callee l slot → Ledger n
  | .init _ x => x.ledger
  | .withdraw _ x => x.ledger
  | .authorize x => x.ledger
  | .claim _ x => x.ledger
  | .execute x => x.ledger
  | .receipt _ x => x.ledger

/-- The active account is the vault of a withdrawal, authorization, claim, or execution, and is
absent for initialization and receipt operations. -/
def Success.active : Success w callee l slot → Option (Fin n)
  | .withdraw (v := v) _ _ => some v.idx
  | .authorize (v := v) _ => some v.idx
  | .claim (v := v) _ _ => some v.idx
  | .execute (v := v) _ => some v.idx
  | .init .. | .receipt .. => none

/-- Returns the instruction tag corresponding to the successful branch. -/
def Success.opcode : Success w callee l slot → Nat
  | .init .. => 0
  | .withdraw .. => 1
  | .authorize .. => 2
  | .claim .. => 3
  | .execute .. => 4
  | .receipt _ x => match x.kind with | .begin => 5 | .advance => 6 | .close => 7

private theorem first_two {a b : Ref n} {rest : List (Ref n)}
    (distinct : ((a :: b :: rest).map Ref.idx).Nodup) : a.idx ≠ b.idx := by
  intro same
  exact (List.nodup_cons.mp distinct).1 (by simp [same])

/-- Count errors for recognized tags and unknown tags have distinct results. -/
def route (w : World n) (callee : Callee n) (oracle : Oracle w callee) (l : Ledger n)
    (slot : U64) (opcode : Nat) (fields : Bytes) (refs : List (Ref n))
    (distinct : (refs.map Ref.idx).Nodup) (bound : refs.length ≤ maxAccounts) :
    Res (Success w callee l slot) := by
  let malformed : Res (Success w callee l slot) := .error .argument
  match opcode with
  | 0 =>
    match refs with
    | [p,v,s] => exact do return .init (first_two distinct) (← Basalt.Shell.initialize w l p v s fields)
    | _ => exact malformed
  | 1 =>
    match refs with
    | [v,r,t] => exact do return .withdraw (first_two distinct) (← walletWithdraw w l slot v r t r fields)
    | [v,r,t,s] => exact do return .withdraw (first_two distinct) (← walletWithdraw w l slot v r t s fields)
    | _ => exact malformed
  | 2 =>
    match refs with
    | [v,t,s] => exact do return .authorize (← walletAuthorize w l slot v t s fields)
    | _ => exact malformed
  | 3 =>
    match refs with
    | [v,r] => exact do return .claim (first_two distinct) (← walletClaim w l slot v r fields)
    | _ => exact malformed
  | 4 =>
    match refs with
    | v :: t :: g :: s :: extras => exact do return .execute (← walletExecute w callee oracle l slot v t g s extras fields bound)
    | _ => exact malformed
  | 5 =>
    match refs with
    | [s,r] => exact do return .receipt (first_two distinct) (← beginReceipt w l s r fields)
    | _ => exact malformed
  | 6 =>
    match refs with
    | [s,r] => exact do return .receipt (first_two distinct) (← advanceReceipt w l s r fields)
    | _ => exact malformed
  | 7 =>
    match refs with
    | [s,r] => exact do return .receipt (first_two distinct) (← closeReceipt w l s r fields)
    | _ => exact malformed
  | _ => exact .error .instruction

/-- Dispatch first requires a nonempty, bounded list of distinct account positions, then reads and
routes the instruction opcode. -/
def run (w : World n) (callee : Callee n) (oracle : Oracle w callee) (l : Ledger n)
    (slot : U64) (refs : List (Ref n)) (data : Bytes) : Res (Success w callee l slot) := do
  let bound ← check (0 < refs.length ∧ refs.length ≤ maxAccounts) .argument
  let distinct ← check ((refs.map Ref.idx).Nodup) .argument
  match data with
  | [] => .error .instruction
  | opcode :: fields => route w callee oracle l slot opcode.val fields refs distinct.down bound.down.2

/-- Runs the model on the input bytes and accounts and returns the successful ledger. -/
def dispatch (w : World n) (callee : Callee n) (oracle : Oracle w callee) (l : Ledger n)
    (slot : U64) (refs : List (Ref n)) (data : Bytes) : Res (Ledger n) := do
  return (← run w callee oracle l slot refs data).ledger

/-- Solana rollback on refusal, for application-account effects of this instruction. -/
def commit (entry : Ledger n) : Res (Ledger n) → Ledger n
  | .ok after => after
  | .error _ => entry

theorem refusal_unchanged (w : World n) (c : Callee n) (o : Oracle w c) (l : Ledger n)
    (slot : U64) (refs : List (Ref n)) (data : Bytes) (e : Err)
    (refused : dispatch w c o l slot refs data = .error e) :
    commit l (dispatch w c o l slot refs data) = l := by rw [refused]; rfl

/-- Every successful raw dispatch has an account transition certificate, including its exit ledger. -/
theorem dispatch_success {w : World n} {c : Callee n} {o : Oracle w c} {l t : Ledger n}
    {slot : U64} {refs : List (Ref n)} {data : Bytes}
    (h : dispatch w c o l slot refs data = .ok t) :
    ∃ x, run w c o l slot refs data = .ok x ∧ x.ledger = t := by
  cases hr : run w c o l slot refs data with
  | error e => simp [dispatch, hr, Bind.bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, by simpa [dispatch, hr, Bind.bind, Except.bind, pure, Except.pure] using h⟩

end Basalt.Shell
