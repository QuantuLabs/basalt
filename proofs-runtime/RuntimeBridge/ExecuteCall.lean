/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecutePermitted
import RuntimeBridge.ExecuteTrace

/-! # The prepared child of an actual signed external call

The raw SDK request supplies the caller's ordered wire metas and seed slices. The runtime
computes the merged child frame and the public callee permission for its returned table.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.ExecuteMetas Basalt.RuntimeBridge.EnrollmentTrace

namespace Basalt.RuntimeBridge

/-- An admitted raw SDK call with the stored-bump derivation, exact ordered instruction and
represented synchronized tables satisfies the entire public callee permission. No privilege,
fund conservation, zero-data assignment, owner or framing clause is assumed. -/
theorem execute_call {n : Nat} {W : World} {ctx : InvCtx} {st : InvState} {req : CpiReq}
    {answer : SysAns}
    {w : Shell.World n} {before after : Shell.Ledger n} (call : Shell.Call n)
    (inv : Invocation W ctx st req answer) (copied : W.prof.memConfig = .L)
    (ordinary : Ids.sysvarOwner ≠ pubkey w.program) (issuer : st.ts.key ctx.frame.programIdx =
      pubkey w.program)
    (active : st.ts.currentProgram = some (pubkey w.program)) (coherent : IndexCoherent inv.sync.ts)
    (unique : st.ts.keys.Nodup) (valid : ∀ a ∈ ctx.frame.accounts, a.txIdx < st.ts.keys.length)
    (outer : ∀ e ∈ call.entries, instrAcct e.outer ∈ ctx.frame.accounts)
    (consistent : ctx.frame.FlagsConsistent) (ix : req.ix = instruction st.ts call)
    (groups : req.signers = [InitCpi.vaultSeeds call.domain call.key call.bump])
    (derivation : w.derivePda = derivePda W.prims)
    (seed : w.derivePda w.program call.domain call.key call.bump = some (w.addr call.vault))
    (input : Represents w before inv.sync.ts) (output : Represents w after inv.child) :
    let qs := call.entries.map request
    inv.prep.callee.programIdx = call.target.val ∧
      inv.prep.callee.accounts = qs.map (fun a => effective qs a.txIdx) ∧
      inv.prep.callee.data = Slh.bytes call.data ∧
      Shell.Permitted w call before after ∧ inv.resumed.ts = inv.child := by
  have shape := Changes.of_updateCallee inv.enter
  have keys (i : Nat) : st.ts.key i = inv.sync.ts.key i := by simp only [TxState.key,shape.keys]
  have count : st.ts.keys.length = n := by simpa only [shape.keys] using input.keyCount
  have pda := (InitCpi.signer_iff W.prims w.program call.domain call.key
    (w.addr call.vault) call.bump).2
    (derivation ▸ seed)
  have pdas : pdaSigners W.prims (st.ts.key ctx.frame.programIdx)
      [InitCpi.vaultSeeds call.domain call.key call.bump] = .ok [st.ts.key call.vault.val] := by
    rw [issuer,keys call.vault.val,input.key]
    exact pda
  obtain ⟨target,positions,data,privs,_⟩ :=
    call_prepared W.prof W.prims call count unique valid outer consistent ix groups pdas inv.prepare
  have parent : inv.sync.ts.currentProgram = some (pubkey w.program) := by
    simpa only [TxState.currentProgram,shape.stack,TxState.key,shape.keys] using active
  exact ⟨target,positions,data,
    execute_permitted call copied ordinary parent coherent positions target
    privs seed input output inv.inner,updateCaller_ts inv.leave⟩

end Basalt.RuntimeBridge
