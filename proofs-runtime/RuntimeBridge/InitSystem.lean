/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Solanalib.Runtime

/-! # Native System calls during initialization

Successful Solanalib System transfer, allocate and assign calls expose the account effects
used by `program/src/lib.rs::initialize` (8c5ef62). PDA signer construction and the enclosing
instruction execution are separate boundaries.
-/

open Solanalib.Runtime
namespace Basalt.RuntimeBridge.InitSystem

/-- The source skips the transfer CPI when no rent top-up is required. -/
def conditionalTransfer (c : SysCtx) (ts : TxState) (src dst amount : Nat) :
    Except InstrError TxState :=
  if amount = 0 then .ok ts else sysTransfer c ts src dst amount

private theorem lamports_account {ts out : TxState} {sc : SetterCtx} {value : Nat}
    (hi : sc.txIdx < ts.accts.length) (h : setLamports ts sc value = .ok out) :
    out.acct sc.txIdx = {ts.acct sc.txIdx with lamports := value} := by
  unfold setLamports at h
  simp only [hi, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i same
        cases h
        rw [same]
      · cases h
        exact TxState.acct_setAcct_self ts _ _ hi

private theorem debit_owned {ts out : TxState} {sc : SetterCtx} {value : Nat}
    (less : value < (ts.acct sc.txIdx).lamports)
    (h : setLamports ts sc value = .ok out) : sc.owned ts = true := by
  unfold setLamports at h
  split at h
  · split at h
    · cases h
    · rename_i allowed
      cases ho : sc.owned ts
      · exact False.elim (allowed ⟨ho, less⟩)
      · rfl
  · cases h

/-- A positive native transfer exposes its signature, ownership and exact account effects. -/
theorem transfer_result {c : SysCtx} {ts out : TxState} {src dst amount : Nat}
    (positive : 0 < amount)
    (source : (c.acctAt src).txIdx < ts.accts.length)
    (destination : (c.acctAt dst).txIdx < ts.accts.length)
    (distinct : (c.acctAt src).txIdx ≠ (c.acctAt dst).txIdx)
    (system : ts.key c.f.programIdx = Ids.systemProgram)
    (h : sysTransfer c ts src dst amount = .ok out) :
    (c.acctAt src).signer = true ∧
    (c.acctAt src).writable = true ∧ (c.acctAt dst).writable = true ∧
    (ts.acct (c.acctAt src).txIdx).data = [] ∧
    (ts.acct (c.acctAt src).txIdx).owner = Ids.systemProgram ∧
    amount ≤ (ts.acct (c.acctAt src).txIdx).lamports ∧
    (ts.acct (c.acctAt dst).txIdx).lamports + amount < U64_LIMIT ∧
    out.acct (c.acctAt src).txIdx =
      {ts.acct (c.acctAt src).txIdx with
        lamports := (ts.acct (c.acctAt src).txIdx).lamports - amount} ∧
    out.acct (c.acctAt dst).txIdx =
      {ts.acct (c.acctAt dst).txIdx with
        lamports := (ts.acct (c.acctAt dst).txIdx).lamports + amount} ∧
    (∀ i, i ≠ (c.acctAt src).txIdx → i ≠ (c.acctAt dst).txIdx →
      out.acct i = ts.acct i) := by
  unfold sysTransfer at h
  split at h
  · cases h
  · rename_i signer
    have signer : (c.acctAt src).signer = true := by simpa using signer
    unfold sysTransferVerified at h
    dsimp only at h
    split at h
    · cases h
    · rename_i empty
      have empty : (ts.acct (c.acctAt src).txIdx).data = [] := by simpa using empty
      split at h
      · cases h
      · rename_i enough
        have enough : amount ≤ (ts.acct (c.acctAt src).txIdx).lamports := by omega
        split at h
        · cases h
        · rename_i mid sub
          have subStep := SetterStep.of_checkedSubLamports sub
          have dstSame := subStep.other (c.acctAt dst).txIdx (Ne.symm distinct)
          have midValid : (c.acctAt dst).txIdx < mid.accts.length :=
            subStep.length.symm ▸ destination
          have subCall := sub
          unfold checkedSubLamports at subCall
          simp only [SysCtx.sc, setterCtxOf, Nat.not_lt.mpr enough, ↓reduceIte] at subCall
          have debit := lamports_account source subCall
          have decreased : (ts.acct (c.acctAt src).txIdx).lamports - amount <
              (ts.acct (c.acctAt src).txIdx).lamports := by omega
          have owned := debit_owned (sc := c.sc ts src) decreased subCall
          have owner : (ts.acct (c.acctAt src).txIdx).owner = Ids.systemProgram := by
            simpa [SysCtx.sc, setterCtxOf, SetterCtx.owned, system] using owned
          have add := h
          unfold checkedAddLamports at add
          split at add
          · cases add
          · rename_i fits
            have fits : (ts.acct (c.acctAt dst).txIdx).lamports + amount < U64_LIMIT := by
              change ¬U64_LIMIT ≤ (mid.acct (c.acctAt dst).txIdx).lamports + amount at fits
              rw [dstSame] at fits
              omega
            have credit := lamports_account midValid add
            have addStep := SetterStep.of_checkedAddLamports h
            refine ⟨signer, subStep.writable, addStep.writable, empty, owner, enough,
              fits, ?_, ?_, ?_⟩
            · exact (addStep.other _ distinct).trans debit
            · simpa only [SysCtx.sc, setterCtxOf, dstSame] using credit
            · intro i hs hd
              exact (addStep.other i hd).trans (subStep.other i hs)

/-- A skipped zero top-up retains the exact entry state and requires no System signature. -/
theorem transfer_zero (c : SysCtx) (ts : TxState) (src dst : Nat) :
    conditionalTransfer c ts src dst 0 = .ok ts := rfl

private theorem allocated_account {c : SysCtx} {ts out : TxState} {j : Nat}
    (valid : (c.acctAt j).txIdx < ts.accts.length)
    (empty : (ts.acct (c.acctAt j).txIdx).data = [])
    (h : setDataLength ts (c.sc ts j) 81 = .ok out) :
    out.acct (c.acctAt j).txIdx =
      {ts.acct (c.acctAt j).txIdx with data := List.replicate 81 0} := by
  unfold setDataLength at h
  simp only [SysCtx.sc, setterCtxOf] at h
  simp only [valid, ↓reduceIte] at h
  split at h
  · cases h
  · simp only [empty, List.length_nil, Nat.reduceEqDiff, ↓reduceIte] at h
    cases h
    simpa [TxState.acct, resizeZero, empty] using
      TxState.acct_setAcct_self ts (c.acctAt j).txIdx
        {ts.acct (c.acctAt j).txIdx with data := resizeZero [] 81} valid

/-- Successful native allocation establishes signed, empty System entry and 81 zero bytes. -/
theorem allocate_result {c : SysCtx} {ts out : TxState} {j : Nat}
    {a : Pubkey × Option Pubkey} (valid : (c.acctAt j).txIdx < ts.accts.length)
    (h : sysAllocate c ts j a 81 = .ok out) :
    addrSigned c a = true ∧ (c.acctAt j).writable = true ∧
    (ts.acct (c.acctAt j).txIdx).owner = Ids.systemProgram ∧
    (ts.acct (c.acctAt j).txIdx).data = [] ∧
    out.acct (c.acctAt j).txIdx =
      {ts.acct (c.acctAt j).txIdx with data := List.replicate 81 0} ∧
    (∀ i, i ≠ (c.acctAt j).txIdx → out.acct i = ts.acct i) := by
  unfold sysAllocate at h
  dsimp only at h
  split at h
  · cases h
  · rename_i signed
    have signed : addrSigned c a = true := by simpa using signed
    split at h
    · cases h
    · rename_i clean
      have clean : (ts.acct (c.acctAt j).txIdx).data = [] ∧
          (ts.acct (c.acctAt j).txIdx).owner = Ids.systemProgram := by
        simpa using clean
      simp only [show ¬MAX_ACCOUNT_DATA_LEN < 81 by decide, ↓reduceIte] at h
      have changed := SetterStep.of_setDataLength h
      exact ⟨signed, changed.writable, clean.2, clean.1,
        allocated_account valid clean.1 h, changed.other⟩

private theorem owner_account {ts out : TxState} {sc : SetterCtx} {owner : Pubkey}
    (valid : sc.txIdx < ts.accts.length) (h : setOwner ts sc owner = .ok out) :
    out.acct sc.txIdx = {ts.acct sc.txIdx with owner := owner} := by
  unfold setOwner at h
  simp only [valid, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i same
          cases h
          rw [← same]
        · cases h
          exact TxState.acct_setAcct_self ts _ _ valid

private theorem owner_constraints {ts out : TxState} {sc : SetterCtx} {owner : Pubkey}
    (h : setOwner ts sc owner = .ok out) :
    sc.owned ts = true ∧ isZeroed (ts.acct sc.txIdx).data = true := by
  unfold setOwner at h
  split at h
  · split at h
    · cases h
    · rename_i owned
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i zero
          exact ⟨by simpa using owned, by simpa using zero⟩
  · cases h

/-- Successful assign preserves all non-owner fields and exposes its already-owner fast path. -/
theorem assign_result {c : SysCtx} {ts out : TxState} {j : Nat}
    {a : Pubkey × Option Pubkey} {owner : Pubkey}
    (valid : (c.acctAt j).txIdx < ts.accts.length)
    (system : ts.key c.f.programIdx = Ids.systemProgram)
    (h : sysAssign c ts j a owner = .ok out) :
    out.acct (c.acctAt j).txIdx = {ts.acct (c.acctAt j).txIdx with owner := owner} ∧
    (∀ i, i ≠ (c.acctAt j).txIdx → out.acct i = ts.acct i) ∧
    (((ts.acct (c.acctAt j).txIdx).owner = owner ∧ out = ts) ∨
      (addrSigned c a = true ∧ (c.acctAt j).writable = true ∧
        (ts.acct (c.acctAt j).txIdx).owner = Ids.systemProgram ∧
        isZeroed (ts.acct (c.acctAt j).txIdx).data = true)) := by
  unfold sysAssign at h
  split at h
  · rename_i same
    cases h
    exact ⟨by rw [← same], fun _ _ => rfl, Or.inl ⟨same, rfl⟩⟩
  · split at h
    · cases h
    · rename_i signed
      have signed : addrSigned c a = true := by simpa using signed
      have changed := SetterStep.of_setOwner h
      have constraints := owner_constraints h
      have ownerSystem : (ts.acct (c.acctAt j).txIdx).owner = Ids.systemProgram := by
        simpa [SysCtx.sc, setterCtxOf, SetterCtx.owned, system] using constraints.1
      exact ⟨owner_account valid h, changed.other,
        Or.inr ⟨signed, changed.writable, ownerSystem, constraints.2⟩⟩

namespace Fixtures

/-- Repeated-byte public keys distinguish the native-call fixture addresses. -/
def fixtureKey (b : UInt8) : Pubkey := ⟨List.replicate 32 b, by simp⟩

/-- The native fixture has a 100-lamport payer and a one-lamport empty vault. -/
def fixtureEntry : TxState := {
  keys := [fixtureKey 1, fixtureKey 2, Ids.systemProgram]
  accts := [{Account.missing with lamports := 100},
    {Account.missing with lamports := 1}, Account.missing]
  lamportsDelta := 0, resizeDelta := 0, stack := [], trace := []
  returnData := (Pubkey.zero, []), topIndex := 0 }

/-- Both fixture accounts are signed and writable in their native CPI frame. -/
def fixtureContext : SysCtx := ⟨fixtureEntry,
  ⟨2, [⟨0, true, true⟩, ⟨1, true, true⟩], []⟩, .agave_4_3_2⟩

/-- The concrete transfer result preserves all fields other than the two balances. -/
def fixtureTransferred : TxState := {fixtureEntry with
  accts := [{Account.missing with lamports := 93},
    {Account.missing with lamports := 8}, Account.missing]
  touched := [1, 0] }

/-- The concrete allocation result adds exactly 81 zero bytes to the vault. -/
def fixtureAllocated : TxState := {fixtureTransferred with
  accts := [{Account.missing with lamports := 93},
    {Account.missing with lamports := 8, data := List.replicate 81 0}, Account.missing]
  resizeDelta := 81, touched := [1, 1, 0] }

/-- The concrete assign result changes only the vault owner. -/
def fixtureAssigned : TxState := {fixtureAllocated with
  accts := [{Account.missing with lamports := 93},
    {Account.missing with lamports := 8, data := List.replicate 81 0, owner := fixtureKey 3},
    Account.missing]
  touched := [1, 1, 1, 0] }

/-- The successful native transfer, allocate and assign premises share one concrete fixture. -/
theorem native_calls_witness :
    sysTransfer fixtureContext fixtureEntry 0 1 7 = .ok fixtureTransferred ∧
    sysAllocate fixtureContext fixtureTransferred 1 (fixtureKey 2, none) 81 =
      .ok fixtureAllocated ∧
    sysAssign fixtureContext fixtureAllocated 1 (fixtureKey 2, none) (fixtureKey 3) =
      .ok fixtureAssigned := by
  exact ⟨rfl, rfl, rfl⟩

/-- An unsigned address fails native allocation before its data or owner can change. -/
theorem allocate_unsigned_control :
    sysAllocate {fixtureContext with
      f := ⟨2, [⟨0, false, true⟩, ⟨1, false, true⟩], []⟩}
      fixtureTransferred 1 (fixtureKey 2, none) 81 = .error .MissingRequiredSignature := rfl

/-- The native transfer refuses a debit larger than the fixture payer balance. -/
theorem transfer_funds_control :
    sysTransfer fixtureContext fixtureEntry 0 1 101 = .error (sysErr 1) := rfl

/-- Assign's already-owner fast path succeeds even in an unsigned frame. -/
theorem assign_already_owner_control :
    sysAssign {fixtureContext with
      f := ⟨2, [⟨0, false, false⟩, ⟨1, false, false⟩], []⟩}
      fixtureAssigned 1 (fixtureKey 2, none) (fixtureKey 3) = .ok fixtureAssigned := rfl

end Fixtures

end Basalt.RuntimeBridge.InitSystem
