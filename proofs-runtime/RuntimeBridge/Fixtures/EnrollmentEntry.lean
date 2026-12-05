/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentLedger
import RuntimeBridge.EnrollmentBuffer
import RuntimeBridge.Fixtures.InitSign

/-! # The loaded program on an enrollment input

The three-role frame carries valid initialization inputs for `program/src/entry.rs`. A separate
fixture program returns zero without events. Loader return and pop show the role of the SBF
program binding even when the extracted initializer accepts exactly the same account data.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentLedger
open Basalt.RuntimeBridge.InitSystem.Fixtures

namespace Basalt.RuntimeBridge.EnrollmentEntryFixture

/-- The transaction signer is writable at the first instruction position. -/
def payer : Shell.Ref 4 := ⟨0, true, true⟩

/-- The unsigned outer vault obtains its inner signer privilege from the canonical seeds. -/
def vault : Shell.Ref 4 := ⟨1, true, false⟩

/-- The native System program is the read-only third role. -/
def system : Shell.Ref 4 := ⟨2, false, false⟩

/-- A valid opcode-zero payload uses two nonzero, distinct 32-byte fields. -/
def frame : Frame := ⟨3, [instrAcct payer, instrAcct vault, instrAcct system],
  0 :: (fixtureKey 4).bytes ++ (fixtureKey 5).bytes⟩

/-- The empty vault already covers the 81-byte rent minimum and the one-lamport floor. -/
def before : TxState := {InitSignFixture.input with
  stack := [], accts := InitSignFixture.input.accts.set 1
    {Account.missing with lamports := 1500000} }

/-- The actual outer push records the instruction and its trace entry. -/
def pushed : TxState := {before with stack := [frame], trace := [⟨1, frame⟩]}

/-- The SBF entry is serialized after resetting the return-data program tag. -/
def entry : TxState := resetReturnData pushed

/-- The independent loaded program admits precisely an empty run returning zero. -/
private def silent : Program := fun _ run => run.steps = [] ∧ run.final = .exit 0

/-- The fixture fixes the mainnet profile, the canonical mock vault digest and its loaded code. -/
def world (W : World) : World := {W with
  prof := mainnet, prims := InitSignFixture.mockPrims W.prims, heapSize := 32768
  sysvars := {W.sysvars with
    data := fun k => if k = Ids.sysvarRent then some mainnetRent.toSysvar.reprC
      else W.sysvars.data k}
  builtins := builtinTable fun _ => false
  programs := fun k => if k = fixtureKey 3 then .sbf silent else W.programs k }

/-- The four fixture keys are distinct. -/
private theorem unique : before.keys.Nodup := by decide

/-- The as-loaded Basalt program address differs from System. -/
private theorem program : fixtureKey 3 ≠ Ids.systemProgram := by decide

/-- All four fixture accounts fit the ledger projection. -/
private theorem wf (i : Fin 4) : (before.acct i.val).WF := by
  fin_cases i <;> unfold Account.WF <;> decide

/-- The projected ledger consists of the same four original accounts. -/
def ledger : Shell.Ledger 4 := fun i => shellCell _ (wf i)

/-- The extracted world uses exactly the runtime key order and primitives. -/
def projected (W : World) : Shell.World 4 :=
  shellWorld (world W) before.keys unique (fixtureKey 3) program

/-- The fixture's cached Rent bytes yield the computed 81-byte effective floor. -/
theorem fixture_rent (W : World) : (projected W).rent 81 = 1061720#u64 := by
  have cached : (world W).sysvars.data Ids.sysvarRent = some mainnetRent.toSysvar.reprC := by
    simp [world]
  have reply : getSysvarReply ((world W).sysvars.data Ids.sysvarRent) 0 16 =
      .ok ⟨0, [[216, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 63]]⟩ := by
    rw [cached]
    rfl
  have read : readRent (world W) = some (5080#u64, 0x3ff0000000000000) := by
    unfold readRent
    rw [reply]
    rfl
  exact rent_success (world W) before.keys unique (fixtureKey 3) program 81 5080#u64
    1061720#u64 0x3ff0000000000000 read (Or.inl rfl) (by rw [U64.max_eq]; decide)
    (sdk_threshold_one _ _ (by decide))

/-- Every checked input observation of the three-role initializer holds on this fixture. -/
theorem valid_reads (W : World) :
    Reads (projected W) ledger payer vault system (shellBytes frame.data.tail)
      (address (fixtureKey 4)) (address (fixtureKey 5)) 255#u8 0#u64 := by
  constructor
  · rfl
  · decide
  · rfl
  · exact ⟨rfl, rfl⟩
  · rfl
  · exact ⟨rfl, rfl⟩
  · decide
  · change findPda (InitSignFixture.mockPrims W.prims) (address (fixtureKey 3))
      (address (fixtureKey 4)) (address (fixtureKey 5)) = some (address (fixtureKey 2), 255#u8)
    simp only [findPda, pubkey_address, InitSignFixture.canonical_bump, Option.map_some]
    rfl
  · rw [fixture_rent]
    decide

/-- Returning the input serialization applies no changes to any of the three unowned records. -/
private theorem loader_noop :
    readBack .v1 .L 3 (serialize .v1 mainnet entry frame) entry (layout .v1 mainnet entry frame)
      mainnet.release = .ok entry := by
  let p := instrAcct payer
  let v := instrAcct vault
  let s := instrAcct system
  have refs : frame.accounts = [p, v, s] := rfl
  have fresh : (frame.accounts.map InstrAcct.txIdx).Nodup := by decide
  have recs := PaymentBuffer.records_three mainnet entry frame p v s refs fresh
  have fp := serialized_fields mainnet entry frame 0 p (by decide)
    (by simp only [recs, List.getElem_cons_zero])
  have fv := serialized_fields mainnet entry frame 1 v (by decide)
    (by simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero])
  have fs := serialized_fields mainnet entry frame 2 s (by decide)
    (by simp only [recs, List.getElem_cons_succ, List.getElem_cons_zero])
  let slotAt := PaymentBuffer.recordAt mainnet entry frame
  have pp := fp.loader (s := slotAt 0 p) (by decide) (by decide)
  have vv := fv.loader (s := slotAt 1 v) (by decide) (by decide)
  have ss := fs.loader (s := slotAt 2 s) (by decide) (by decide)
  rw [PaymentBuffer.layout_three mainnet entry frame p v s refs fresh]
  simp only [readBack]
  rw [pp, vv, ss]
  rfl

/-- A loaded zero-exit program can succeed on those valid inputs and leave the vault empty. -/
theorem unbound_program (W : World) :
    let final := {entry with stack := [], topIndex := 1}
    ProcInstr (world W) before frame (.ok final) ∧ final.acct 1 = before.acct 1 := by
  refine ⟨?_, rfl⟩
  change Exec (world W) (.procInstr before frame (afterProgram (.ok entry)))
  apply Exec.run (ts1 := pushed) (by rfl)
  have chosen : dispatch (world W) entry frame = .sbf .v1 silent := by
    simp only [dispatch, world]; rfl
  apply Exec.sbf (run := ⟨[], .exit 0⟩) chosen (by decide) ⟨rfl, rfl⟩
  exact Exec.exit0 loader_noop

/-- On the same initially empty input the public initializer succeeds and writes 81 bytes. -/
theorem source_enrolls (W : World) :
    ∃ x : Shell.Initialized (projected W) ledger payer vault system,
      Shell.initialize (projected W) ledger payer vault system (shellBytes frame.data.tail) =
        .ok x ∧
      x.vaultCell.data.length = 81 ∧ (before.acct 1).data = [] := by
  have represented := represented_entry (world W) before unique rfl wf (fixtureKey 3) program
  have reads := valid_reads W
  have canonical : Shell.Canonical (projected W) :=
    world_canonical (world W) before.keys unique (fixtureKey 3) program
  obtain ⟨x, accepted, _, _⟩ := initialized reads canonical
    (represented.cell payer.idx) (represented.cell vault.idx) (by trivial) rfl
  exact ⟨x, accepted, Shell.initialData_length .., rfl⟩

end Basalt.RuntimeBridge.EnrollmentEntryFixture
