/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentTrace
import RuntimeBridge.Commit
import Basalt.Helpers

/-! # The stores and balance observations around a signed invocation

The preceding copied-buffer stores must complete before the first balance observation and
the real CPI. The second observation reads the resumed buffer after actual caller synchronization.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentTrace

namespace Basalt.RuntimeBridge.ExecuteTrace

/-- An accepted event prefix consisting of source reads, pure queries and ordered stores reaches
the remaining events at exactly the invocation state produced by those stores. -/
theorem run_prefix {W : World} {c : InvCtx} {st : InvState} {post : TxState}
    {ops : List (Nat × Bytes)} {pre rest : List (Event × Reply)} {fin : Final}
    (tr : PaymentTrace ops pre) (run : Exec W (.invoke c st (pre ++ rest) fin (.ok post))) :
    ∃ mid, PaymentBuffer.stores c st ops = .ok mid ∧
      Exec W (.invoke c mid rest fin (.ok post)) := by
  induction tr generalizing st with
  | done => exact ⟨st,rfl,run⟩
  | load _ _ _ _ ih =>
    cases run with
    | load _ tail => exact ih tail
  | query kind _ _ ih =>
    cases kind <;> cases run with
    | sys _ step tail =>
      apply ih
      first
      | rwa [payment_query_state (.sha _) step] at tail
      | rwa [payment_query_state (.pda _ _) step] at tail
      | rwa [payment_query_state (.typed _ _) step] at tail
      | rwa [payment_query_state (.sysvar _ _ _ _) step] at tail
      | rwa [payment_query_state (.copy _ _ _) step] at tail
  | store off bytes _ ih =>
    cases run with
    | store step tail =>
      obtain ⟨mid,stores,more⟩ := ih tail
      exact ⟨mid,by simpa only [PaymentBuffer.stores,foldE,step] using stores,more⟩

/-- Reading an eight-byte balance from copied input returns the slice at that offset and a
natural value that fits the extracted unsigned word exactly. -/
theorem balance_read {c : InvCtx} {st : InvState} {o : Nat} {b : Bytes} (copied : c.cfg = .L)
    (read : loadRegion c st (MM_INPUT_START + o) 8 = .ok b) :
    b = slice st.buf o 8 ∧ b.length = 8 ∧ (word64 (leNat b)).val = leNat b := by
  by_cases enough : o + 8 ≤ st.buf.length
  · have within : inRegion st (MM_INPUT_START + o) 8 = true := by simp [inRegion,enough]
    have eq : b = slice st.buf o 8 := by simpa [loadRegion,within,copied] using read.symm
    have len : b.length = 8 := eq ▸ length_slice_of_le enough
    have bound := leNat_lt b
    rw [len] at bound
    exact ⟨eq,len,word64_val bound⟩
  · have beyond : inRegion st (MM_INPUT_START + o) 8 = false := by simp [inRegion,enough]
    simp [loadRegion,beyond] at read

/-- A successful normalized execute reaches the requested CPI only after its encode stores and
first vault balance load. The child runs between actual copy-in and copy-back. The second load
comes from the returned caller buffer, and the extracted held check compares those exact words. -/
theorem ordered_call {W : World} {c : InvCtx} {st : InvState} {out : TxState} {off : Nat}
    {ops : List (Nat × Bytes)} {pre left right post : List (Event × Reply)} {fin : Final}
    {req : CpiReq} {answer : SysAns} {old fresh : Bytes} (copied : c.cfg = .L)
    (encode : PaymentTrace ops pre) (toCall : PaymentTrace [] left)
      (fromCall : PaymentTrace [] right)
    (ran : Exec W (.invoke c st (pre ++ (.load (MM_INPUT_START + off) 8,.bytes old) ::
      (left ++ (.sys (.invoke req),.sys answer) :: (right ++
        (.load (MM_INPUT_START + off) 8,.bytes fresh) :: post))) fin (.ok out))) :
    ∃ (stored : InvState) (call : Invocation W c stored req answer),
      PaymentBuffer.stores c st ops = .ok stored ∧ stored.ts = st.ts ∧
      old = slice stored.buf off 8 ∧ call.resumed.ts = call.child ∧
      fresh = slice call.resumed.buf off 8 ∧
      basalt_core.held (word64 (leNat old)) (word64 (leNat fresh)) =
        .ok (if leNat fresh < leNat old then .Err .Funds else .Ok ()) ∧
      Exec W (.invoke c call.resumed post fin (.ok out)) := by
  obtain ⟨stored,stores,beforeRead⟩ := run_prefix encode ran
  cases beforeRead with
  | load first toInvoke =>
    obtain ⟨atCall,empty,called⟩ := run_prefix toCall toInvoke
    cases empty
    obtain ⟨prep,sync,child,resumed,lens,prepare,enter,inner,leave,table,reply,more⟩ :=
      InitCpi.cpi_execution called
    obtain ⟨afterCall,nil,loaded⟩ := run_prefix fromCall more
    cases nil
    cases loaded with
    | load second tail =>
      have prior := balance_read copied first
      have later := balance_read copied second
      refine ⟨stored,⟨prep,sync,child,resumed,lens,prepare,enter,inner,leave,reply⟩,stores,
        payment_stores_state copied stores,prior.1,table,later.1,?_,tail⟩
      simpa only [prior.2.2,later.2.2] using Basalt.held_result (word64 (leNat old))
        (word64 (leNat fresh))

/-- If the child's processing fails after successful prepare and copy-in, Solanalib propagates
that error to the caller at the invoke position for every proposed reply and continuation. -/
theorem child_failure {W : World} {c : InvCtx} {st sync : InvState} {req : CpiReq}
    {prep : CpiPrep} {e : InstrError} (ready : cpiPrepare W.prof W.prims c st.ts req = .ok prep)
    (entered : updateCallee W.prof c st prep.translated = .ok sync)
    (failed : ProcInstr W sync.ts prep.callee (.error e)) (reply : Reply)
    (rest : List (Event × Reply)) (fin : Final) :
    Exec W (.invoke c st ((.sys (.invoke req),reply) :: rest) fin (.error e)) :=
  .cpiCalleeFail ready entered failed

end Basalt.RuntimeBridge.ExecuteTrace
