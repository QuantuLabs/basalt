/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryBytes

/-! # Entry runtime on the account ledger

Interprets entry operations as ledger reads and updates with normal clock, rent and borrow
returns and a supplied signed-invocation oracle. Loader-provided references and instruction
slices determine the represented call.
-/

open Aeneas Aeneas.Std Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat} {α : Type}

/-- Solana return code of the translated instruction. -/
abbrev Code := solana_program_error.ProgramError

/-- Return codes representing the refusal classes of the ledger model. -/
def code : Err → Code
  | .argument => .InvalidArgument
  | .instruction => .InvalidInstructionData
  | .account => .InvalidAccountData
  | .seeds => .InvalidSeeds
  | .signer => .MissingRequiredSignature
  | .program => .IncorrectProgramId
  | .funds => .InsufficientFunds
  | .overflow => .ArithmeticOverflow
  | .signature => .Custom 1#u32
  | .runtime => .AccountBorrowFailed

/-- The System transfer and the wallet signature refusal both use custom code one. -/
def errorClass (initializing : Bool) : Code → Err
  | .InvalidArgument => .argument
  | .InvalidInstructionData => .instruction
  | .InvalidAccountData => .account
  | .InvalidSeeds => .seeds
  | .MissingRequiredSignature => .signer
  | .IncorrectProgramId => .program
  | .InsufficientFunds => .funds
  | .ArithmeticOverflow => .overflow
  | .Custom i => if i = 1#u32 then (if initializing then .funds else .signature) else .runtime
  | _ => .runtime

/-- A ledger refusal keeps its class when passed through a wallet operation. -/
@[simp] theorem error_class_code (e : Err) : errorClass false (code e) = e := by
  cases e <;> rfl

/-- A successful mutable operation returns its updated value; a refusal returns the entry value. -/
def writeResult (before : α) (r : Res α) (err : Err → Code := code) :
    Result (core.result.Result Unit Code × α) :=
  .ok (match r with | .ok after => (.Ok (), after) | .error e => (.Err (err e), before))

/-- Read exactly one fixed-width seed from the slices passed to the PDA syscalls. -/
def addressSeed (s : Slice U8) : Option Addr :=
  if h : s.val.length = (32#usize).val then some (Array.from s.val h) else none

/-- Domain and key after the fixed seed in the canonical PDA search. -/
def searchSeeds : List (Slice U8) → Option (Addr × Addr)
  | [tag, d, k] => do
    guard (tag = entry.SEED)
    return (← addressSeed d, ← addressSeed k)
  | _ => none

/-- Domain, key and one-byte bump in the address derivation and signed invocations. -/
def signerSeeds : List (Slice U8) → Option (Addr × Addr × U8)
  | [tag, d, k, b] => do
    guard (tag = entry.SEED)
    let [bump] := b.val | none
    return (← addressSeed d, ← addressSeed k, bump)
  | _ => none

@[simp] theorem address_seed (a : Addr) : addressSeed a.to_slice = some a := by
  simp [addressSeed]

@[simp] theorem search_seeds (d k : Addr) :
    searchSeeds [entry.SEED, d.to_slice, k.to_slice] = some (d, k) := by
  simp [searchSeeds, guard, Bind.bind, Option.bind]

@[simp] theorem signer_seeds (d k : Addr) (b : U8) :
    signerSeeds [entry.SEED, d.to_slice, k.to_slice, (Array.make 1#usize [b]).to_slice] =
      some (d, k, b) := by
  simp [signerSeeds, guard, Bind.bind, Option.bind]

/-- The System transfer updates both account balances with its checked arithmetic. -/
def transfer (l : Ledger n) (payer vault : Ref n) (amount : U64) : Res (Ledger n) := do
  let t ← initTransfer (l payer.idx) (l vault.idx) amount
  let l := put l payer.idx { l payer.idx with lamports := t.debit }
  return put l vault.idx { l vault.idx with lamports := t.credit }

/-- Account allocation retains the prefix and zero-initializes the extension. -/
def resizeData (s : Slice U8) (size : Usize) : Slice U8 :=
  Slice.from (s.val.take size.val ++ List.replicate (size.val - s.val.length) 0#u8) (by
    have bound : size.val ≤ Usize.max := by scalar_tac
    simp only [List.length_append, List.length_take, List.length_replicate]
    omega)

/-- Pinocchio's account and invocation operations interpreted on a finite ledger. -/
def runtime (w : World n) {c : Callee n} (o : Oracle w c) (slot : U64)
    (vault : Option (Fin n)) :
    entry.Runtime (Ledger n) (Ref n) (List (CallEntry n)) U64 (Slice U8)
      (Ref n × Slice U8) where
  program_id _ := .ok w.program
  address _ a := .ok (w.addr a.idx)
  writable _ a := .ok a.writable
  executable l a := .ok (l a.idx).executable
  owned l a := .ok (decide ((l a.idx).owner = w.program))
  data_len l a := .ok (Slice.len (l a.idx).data)
  lamports l a := .ok (l a.idx).lamports
  set_lamports l a value := .ok (put l a.idx { l a.idx with lamports := value })
  borrow l a := .ok (.Ok (l a.idx).data, l)
  bytes s := .ok s
  release l _ := .ok l
  borrow_mut l a := .ok (.Ok (a, (l a.idx).data), l)
  bytes_mut g := .ok (g.2, fun s => (g.1, s))
  release_mut l g := .ok (put l g.1.idx { l g.1.idx with data := g.2 })
  clock _ := .ok (.Ok slot)
  rent _ := .ok (match w.rentRate with
    | some rate => .Ok rate
    | none => .Err .AccountBorrowFailed)
  per_byte _ rate := .ok rate
  minimum _ _ len := .ok (match w.minimum len.val with
    | some value => .Ok value
    | none => .Err .InvalidArgument)
  derive _ seeds := .ok (do
    let (d, k, b) ← signerSeeds seeds.val
    w.derivePda w.program d k b)
  hash _ parts := .ok (w.crypto.sha256 (parts.val.flatMap Slice.val))
  binding _ ctx msg := .ok (w.crypto.binding ctx.val msg.val)
  proves s k b := .ok (w.crypto.proves s k b)
  call_accounts target := .ok (List.replicate maxCpiAccounts ⟨target, false, false⟩)
  put_meta entries i a wr sign := .ok (entries.set i.val ⟨a, wr, sign⟩)
  invoke l target entries count data seeds := writeResult l (do
    let v ← fromOption vault .runtime
    let (d, k, b) ← fromOption (signerSeeds seeds.val) .runtime
    let out ← o ⟨target.idx, v, d, k, b, entries.take count.val, data.val⟩ l
    return out.ledger)
  signer _ a := .ok a.signer
  system_id _ := .ok systemId
  system_owned l a := .ok (decide ((l a.idx).owner = systemId))
  find _ seeds := .ok (do
    let (d, k) ← searchSeeds seeds.val
    w.findPda w.program d k)
  resize l a size := .ok (.Ok (),
    put l a.idx { l a.idx with data := resizeData (l a.idx).data size })
  transfer l p v amount := writeResult l (transfer l p v amount) (fun e =>
    if e = .funds then .Custom 1#u32 else code e)
  allocate l a size seeds := writeResult l (do
    let (d, k, b) ← fromOption (signerSeeds seeds.val) .runtime
    let _ ← check (size = 81#u64) .runtime
    let next ← initAllocate w (w.addr a.idx) d k b (l a.idx)
    return put l a.idx next)
  assign l a seeds := writeResult l (do
    let (d, k, b) ← fromOption (signerSeeds seeds.val) .runtime
    let next ← initAssign w (w.addr a.idx) d k b (l a.idx)
    return put l a.idx next)
  close_account l a := .ok (.Ok (), put l a.idx (closedReceipt (l a.idx)))
  receipt_start s k ctx msg head := writeResult s (w.crypto.start s k ctx.val msg.val head.val)
  receipt_step s layers := writeResult s (w.crypto.step s layers.val)

/-- Application-account outcome of a returned Rust instruction, including the refusal class. -/
def outcome (initializing : Bool) (r : Result (core.result.Result Unit Code × Ledger n)) :
    Res (Ledger n) :=
  r.cases (motive := fun _ => Res (Ledger n)) (fun (v, l) =>
    match v with | .Ok () => .ok l | .Err e => .error (errorClass initializing e))
    (fun _ _ => .error .runtime) (.error .runtime)

@[simp] theorem outcome_ok (initializing : Bool) (l : Ledger n) :
    outcome initializing (.ok (.Ok (), l)) = .ok l := by rfl

@[simp] theorem outcome_err (initializing : Bool) (l : Ledger n) (e : Code) :
    outcome initializing (.ok (.Err e, l)) = .error (errorClass initializing e) := by rfl

/-- The result of the production dispatcher on already parsed, distinct account views. -/
def dispatch (w : World n) {c : Callee n} (o : Oracle w c) (l : Ledger n) (slot : U64)
    (accounts : Slice (Ref n)) (data : Slice U8) : Res (Ledger n) :=
  outcome (data.val.head? == some 0#u8)
    (entry.dispatch (runtime w o slot (accounts.val.head?.map Ref.idx)) l accounts data)

end Basalt.EntryLedger
