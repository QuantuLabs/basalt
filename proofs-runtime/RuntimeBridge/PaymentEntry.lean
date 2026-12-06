/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Shell
import RuntimeBridge.Representation

/-! # Payment entry observations and dispatch

Shows that successful withdrawal and claim source observations determine account-model dispatch
results. Runtime wrappers bind those observations to the projected transaction accounts,
invocation payload and bank clock.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.RuntimeBridge

private theorem observe_ok {α : Type} {m : Shell.Res α} {a : α}
    (h : m = .ok a) : Shell.observe m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem extracted_ok {α : Type} {m : Aeneas.Std.Result α} {a : α}
    (h : m = .ok a) : Shell.extracted m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem decision_ok {α : Type}
    {m : Aeneas.Std.Result (core.result.Result α Refusal)} {a : α}
    (h : m = .ok (.Ok a)) : Shell.decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem store_ok {s out : Slice U8} {v : Vault}
    (h : encode s v = .ok (true, out)) : Shell.store s v = .ok ⟨out, h⟩ := by
  simp only [Shell.store, extracted_ok h, Bind.bind, Except.bind]
  rfl

/-- The individual successful source observations are sufficient for the handler,
including the actual parser, loader, message, receipt, decision and encoder calls. -/
theorem withdraw_complete {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {slot : U64} {v r t sponsor : Shell.Ref n} (x : Shell.Withdrawn w l slot v r t sponsor) :
    Shell.walletWithdraw w l slot v r t sponsor x.fields = .ok x := by
  unfold Shell.walletWithdraw
  simp only [observe_ok x.parsed, Bind.bind, Except.bind]
  simp only [Shell.check, dite_eq_left x.writable, dite_eq_left x.sponsorSigner]
  simp only [Shell.load_complete x.loaded]
  simp only [extracted_ok x.message_eq]
  simp only [observe_ok x.signed_eq]
  simp only [decision_ok x.decision_eq]
  simp only [store_ok x.encode_eq]
  rfl

/-- Claim needs no signature premise: the source observations include the exact
pay-message hash passed to the extracted claim decision. -/
theorem claim_complete {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {slot : U64} {v r : Shell.Ref n} (x : Shell.Claimed w l slot v r) :
    Shell.walletClaim w l slot v r x.fields = .ok x := by
  unfold Shell.walletClaim
  simp only [observe_ok x.parsed, Bind.bind, Except.bind]
  simp only [Shell.check, dite_eq_left x.writable]
  simp only [Shell.load_complete x.loaded]
  simp only [extracted_ok x.message_eq]
  simp only [decision_ok x.decision_eq]
  simp only [store_ok x.encode_eq]
  rfl

/-- Instruction-wide duplicate checks and the exact withdraw bytes select the
completed payment ledger through the public entry point. -/
theorem withdraw_dispatch {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {slot : U64} {v r t sponsor : Shell.Ref n} (c : Shell.Callee n) (o : Shell.Oracle w c)
    (x : Shell.Withdrawn w l slot v r t sponsor)
    (distinct : ([v, r, t, sponsor].map Shell.Ref.idx).Nodup) :
    Shell.dispatch w c o l slot [v, r, t, sponsor] (1#u8 :: x.fields) = .ok x.ledger := by
  have bound : 0 < ([v, r, t, sponsor] : List (Shell.Ref n)).length ∧
      ([v, r, t, sponsor] : List (Shell.Ref n)).length ≤ Shell.maxAccounts := by
    simp only [List.length_cons, List.length_nil]
    decide
  simp only [Shell.dispatch, Shell.run, Shell.route, Shell.check,
    dite_eq_left bound, dite_eq_left distinct, show (1#u8).val = 1 from rfl, withdraw_complete x,
    Shell.Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

/-- Three-role withdrawal dispatch uses the recipient as acting sponsor, preserving self-funded support. -/
theorem withdraw_self_dispatch {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {slot : U64} {v r t : Shell.Ref n} (c : Shell.Callee n) (o : Shell.Oracle w c)
    (x : Shell.Withdrawn w l slot v r t r)
    (distinct : ([v, r, t].map Shell.Ref.idx).Nodup) :
    Shell.dispatch w c o l slot [v, r, t] (1#u8 :: x.fields) = .ok x.ledger := by
  have bound : 0 < ([v, r, t] : List (Shell.Ref n)).length ∧
      ([v, r, t] : List (Shell.Ref n)).length ≤ Shell.maxAccounts := by
    simp only [List.length_cons, List.length_nil]
    decide
  simp only [Shell.dispatch, Shell.run, Shell.route, Shell.check,
    dite_eq_left bound, dite_eq_left distinct, show (1#u8).val = 1 from rfl, withdraw_complete x,
    Shell.Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

/-- Exact claim payload and distinct account references select the completed
claim ledger through the same public entry point. -/
theorem claim_dispatch {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {slot : U64} {v r : Shell.Ref n} (c : Shell.Callee n) (o : Shell.Oracle w c)
    (x : Shell.Claimed w l slot v r)
    (distinct : ([v, r].map Shell.Ref.idx).Nodup) :
    Shell.dispatch w c o l slot [v, r] (3#u8 :: x.fields) = .ok x.ledger := by
  have bound : 0 < ([v, r] : List (Shell.Ref n)).length ∧
      ([v, r] : List (Shell.Ref n)).length ≤ Shell.maxAccounts := by
    simp only [List.length_cons, List.length_nil]
    decide
  simp only [Shell.dispatch, Shell.run, Shell.route, Shell.check,
    dite_eq_left bound, dite_eq_left distinct, show (3#u8).val = 3 from rfl, claim_complete x,
    Shell.Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

/-- A raw transaction and frame project to the same table, references and payload
whose successful elementary withdrawal reads determine public dispatch. -/
theorem raw_withdraw_entry (rt : Solanalib.Runtime.World) (s : Solanalib.Runtime.TxState)
    (f : Solanalib.Runtime.Frame) (unique : s.keys.Nodup)
    (count : s.accts.length = s.keys.length)
    (wf : ∀ i : Fin s.keys.length, (s.acct i.val).WF)
    (programIdx : f.programIdx < s.keys.length)
    (program : s.key f.programIdx ≠ Solanalib.Runtime.Ids.systemProgram)
    (valid : ∀ a ∈ f.accounts, a.txIdx < s.keys.length)
    (v r t sponsor : Shell.Ref s.keys.length)
    (x : Shell.Withdrawn (shellWorld rt s.keys unique (s.key f.programIdx) program)
      (fun i => shellCell _ (wf i)) (word64 rt.sysvars.clock.slot) v r t sponsor)
    (refs : frameRefs _ f valid = [v, r, t, sponsor])
    (payload : shellBytes f.data = 1#u8 :: x.fields)
    (indices : (f.accounts.map Solanalib.Runtime.InstrAcct.txIdx).Nodup)
    (c : Shell.Callee s.keys.length)
    (o : Shell.Oracle (shellWorld rt s.keys unique (s.key f.programIdx) program) c) :
    Represents (shellWorld rt s.keys unique (s.key f.programIdx) program)
      (fun i => shellCell _ (wf i)) s ∧
    Shell.dispatch (shellWorld rt s.keys unique (s.key f.programIdx) program) c o
      (fun i => shellCell _ (wf i)) (word64 rt.sysvars.clock.slot)
      (frameRefs _ f valid) (shellBytes f.data) = .ok x.ledger := by
  have distinct := (frame_nodup _ f valid).mpr indices
  rw [refs] at distinct
  refine ⟨(represented_invocation rt s f unique count wf programIdx program valid).1, ?_⟩
  rw [refs, payload]
  exact withdraw_dispatch c o x distinct

/-- For the matching three-role frame, payload and withdrawal certificate, the input ledger
represents the transaction table and public dispatch returns the signing recipient’s payment ledger.
Exit representation follows from `Basalt.RuntimeBridge.payment_proc_instruction` under its execution
premises. -/
theorem raw_withdraw_self_entry (rt : Solanalib.Runtime.World) (s : Solanalib.Runtime.TxState)
    (f : Solanalib.Runtime.Frame) (unique : s.keys.Nodup)
    (count : s.accts.length = s.keys.length)
    (wf : ∀ i : Fin s.keys.length, (s.acct i.val).WF)
    (programIdx : f.programIdx < s.keys.length)
    (program : s.key f.programIdx ≠ Solanalib.Runtime.Ids.systemProgram)
    (valid : ∀ a ∈ f.accounts, a.txIdx < s.keys.length)
    (v r t : Shell.Ref s.keys.length)
    (x : Shell.Withdrawn (shellWorld rt s.keys unique (s.key f.programIdx) program)
      (fun i => shellCell _ (wf i)) (word64 rt.sysvars.clock.slot) v r t r)
    (refs : frameRefs _ f valid = [v, r, t])
    (payload : shellBytes f.data = 1#u8 :: x.fields)
    (indices : (f.accounts.map Solanalib.Runtime.InstrAcct.txIdx).Nodup)
    (c : Shell.Callee s.keys.length)
    (o : Shell.Oracle (shellWorld rt s.keys unique (s.key f.programIdx) program) c) :
    Represents (shellWorld rt s.keys unique (s.key f.programIdx) program)
      (fun i => shellCell _ (wf i)) s ∧
    Shell.dispatch (shellWorld rt s.keys unique (s.key f.programIdx) program) c o
      (fun i => shellCell _ (wf i)) (word64 rt.sysvars.clock.slot)
      (frameRefs _ f valid) (shellBytes f.data) = .ok x.ledger := by
  have distinct := (frame_nodup _ f valid).mpr indices
  rw [refs] at distinct
  refine ⟨(represented_invocation rt s f unique count wf programIdx program valid).1, ?_⟩
  rw [refs, payload]
  exact withdraw_self_dispatch c o x distinct

/-- The permissionless claim path uses the raw frame's two references and exact
payload, the projected table, and the same runtime bank clock. -/
theorem raw_claim_entry (rt : Solanalib.Runtime.World) (s : Solanalib.Runtime.TxState)
    (f : Solanalib.Runtime.Frame) (unique : s.keys.Nodup)
    (count : s.accts.length = s.keys.length)
    (wf : ∀ i : Fin s.keys.length, (s.acct i.val).WF)
    (programIdx : f.programIdx < s.keys.length)
    (program : s.key f.programIdx ≠ Solanalib.Runtime.Ids.systemProgram)
    (valid : ∀ a ∈ f.accounts, a.txIdx < s.keys.length)
    (v r : Shell.Ref s.keys.length)
    (x : Shell.Claimed (shellWorld rt s.keys unique (s.key f.programIdx) program)
      (fun i => shellCell _ (wf i)) (word64 rt.sysvars.clock.slot) v r)
    (refs : frameRefs _ f valid = [v, r])
    (payload : shellBytes f.data = 3#u8 :: x.fields)
    (indices : (f.accounts.map Solanalib.Runtime.InstrAcct.txIdx).Nodup)
    (c : Shell.Callee s.keys.length)
    (o : Shell.Oracle (shellWorld rt s.keys unique (s.key f.programIdx) program) c) :
    Represents (shellWorld rt s.keys unique (s.key f.programIdx) program)
      (fun i => shellCell _ (wf i)) s ∧
    Shell.dispatch (shellWorld rt s.keys unique (s.key f.programIdx) program) c o
      (fun i => shellCell _ (wf i)) (word64 rt.sysvars.clock.slot)
      (frameRefs _ f valid) (shellBytes f.data) = .ok x.ledger := by
  have distinct := (frame_nodup _ f valid).mpr indices
  rw [refs] at distinct
  refine ⟨(represented_invocation rt s f unique count wf programIdx program valid).1, ?_⟩
  rw [refs, payload]
  exact claim_dispatch c o x distinct

end Basalt.RuntimeBridge
