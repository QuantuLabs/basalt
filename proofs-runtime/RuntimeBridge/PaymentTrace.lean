/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.PaymentBuffer
import Solanalib.Runtime

/-! # Events of the payment handlers

Input loads, PDA, SHA-256, sysvar queries and account stores in
`program/src/lib.rs::{withdraw,claim}` (2d148fe1) use the copied loader buffer.
Solanalib checks the replies and supplies the state to read-back.
-/

open Solanalib.Runtime

namespace Basalt.RuntimeBridge

/-- State-preserving syscalls used by the payment computations. -/
inductive PaymentQuery : SysReq → Prop where
  | sha (ss : List Bytes) : PaymentQuery (.hash .sha256 ss)
  | pda (ss : List Bytes) (pid : Pubkey) : PaymentQuery (.createProgramAddress ss pid)
  | typed (var : TypedSysvar) (dst : Nat) : PaymentQuery (.getSysvarTyped var dst)
  | sysvar (id : Pubkey) (off len dst : Nat) : PaymentQuery (.getSysvar id off len dst)
  | copy (dst src len : Nat) : PaymentQuery (.memcpy dst src len)

/-- A successful observed query preserves the invocation state in Solanalib's syscall model. -/
theorem payment_query_state {W : World} {c : InvCtx} {s s' : InvState}
    {req : SysReq} {answer : SysAns} (query : PaymentQuery req)
    (step : sysStep W.prof W.prims W.sysvars W.epochStake c s req = .ok (answer, s')) : s' = s := by
  cases query with
  | sha => exact (sysStep_hash step).1
  | _ =>
    unfold sysStep at step
    repeat' split at step <;> try contradiction
    all_goals cases step; rfl

/-- Payment stores in source order. The program supplies the input-region offsets and
bytes; every read and syscall reply still belongs to the actual execution. -/
inductive PaymentTrace : List (Nat × Bytes) → List (Event × Reply) → Prop where
  | done : PaymentTrace [] []
  | load {ops evs} (addr len : Nat) (bs : Bytes) : PaymentTrace ops evs →
      PaymentTrace ops ((.load addr len, .bytes bs) :: evs)
  | query {ops evs req} (kind : PaymentQuery req) (answer : SysAns) : PaymentTrace ops evs →
      PaymentTrace ops ((.sys req, .sys answer) :: evs)
  | store {ops evs} (off : Nat) (bytes : Bytes) : PaymentTrace ops evs →
      PaymentTrace ((off, bytes) :: ops) ((.store (MM_INPUT_START + off) bytes, .unit) :: evs)

/-- Successful program execution synchronizes precisely the buffer left by the stores. -/
theorem payment_trace_readback {W : World} {c : InvCtx} {st : InvState} {post : TxState}
    {ops : List (Nat × Bytes)} {evs : List (Event × Reply)} {fin : Final}
    (trace : PaymentTrace ops evs) (run : Exec W (.invoke c st evs fin (.ok post))) :
    ∃ last, PaymentBuffer.stores c st ops = .ok last ∧
      readBack c.abi c.cfg c.frame.programIdx last.buf last.ts c.layout c.release = .ok post := by
  induction trace generalizing st with
  | done =>
    cases run with
    | exit0 read => exact ⟨_, rfl, read⟩
  | load _ _ _ _ ih =>
    cases run with
    | load _ rest => exact ih rest
  | query kind _ _ ih =>
    cases kind <;> cases run with
    | sys _ step rest =>
      apply ih
      first
      | rwa [payment_query_state (.sha _) step] at rest
      | rwa [payment_query_state (.pda _ _) step] at rest
      | rwa [payment_query_state (.typed _ _) step] at rest
      | rwa [payment_query_state (.sysvar _ _ _ _) step] at rest
      | rwa [payment_query_state (.copy _ _ _) step] at rest
  | store off bytes _ ih =>
    cases run with
    | store step rest =>
      obtain ⟨last, stores, read⟩ := ih rest
      exact ⟨last, by simpa only [PaymentBuffer.stores, foldE, step] using stores, read⟩

/-- Before loader read-back, stores in copied memory leave the transaction state unchanged. -/
theorem payment_stores_state {c : InvCtx} {st last : InvState} {ops : List (Nat × Bytes)}
    (copied : c.cfg = .L) (run : PaymentBuffer.stores c st ops = .ok last) : last.ts = st.ts := by
  induction ops generalizing st with
  | nil => cases run; rfl
  | cons op ops ih =>
    simp only [PaymentBuffer.stores, foldE] at run
    split at run
    · cases run
    · rename_i mid first
      have eq := ih run
      unfold storeRegion at first
      split at first
      · cases first; exact eq
      · split at first
        · cases first
        · simp only [storeAt, copied] at first
          cases first
          exact eq

end Basalt.RuntimeBridge
