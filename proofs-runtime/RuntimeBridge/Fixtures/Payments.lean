/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellNomPay
import Basalt.Fixtures.ShellCases
import Basalt.ShellWire
import RuntimeBridge.PaymentEntry
import RuntimeBridge.Fixtures.Close

/-! # Concrete payment source and setter witnesses

The withdrawal and claim fixtures exhibit successful source observations. A separate ABI-v1
setter fixture checks vault debits, recipient credits, encoded-byte copying and refusal of
foreign-account debits and data writes.
-/

open Aeneas Aeneas.Std basalt_core
namespace Basalt.RuntimeBridge.PaymentFixture

/-- The exact fields in the existing nominal withdrawal payload. -/
def fields : Shell.Bytes :=
  Basalt.leBytes 3#u64 ++ Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64

/-- A real public fixture supplies the withdrawal's elementary observations,
including a stored record whose nonce advanced to one. -/
theorem withdrawal_occurs :
    ∃ x : Shell.Withdrawn (Shell.Fixture.world Shell.Fixture.withdrawBytes)
      Shell.Fixture.verifiedLedger 90#u64 Shell.Fixture.vaultRef
      Shell.Fixture.recipientRef Shell.Fixture.receiptRef Shell.Fixture.sponsorRef,
      Shell.walletWithdraw (Shell.Fixture.world Shell.Fixture.withdrawBytes)
        Shell.Fixture.verifiedLedger 90#u64 Shell.Fixture.vaultRef
        Shell.Fixture.recipientRef Shell.Fixture.receiptRef Shell.Fixture.sponsorRef fields = .ok x ∧
      ∃ rec, decode x.data = .ok (some rec) ∧ rec.nonce = 1#u64 := by
  obtain ⟨out, bytes, raw, expected, decoded⟩ := Shell.Fixture.nominal_withdraw
  cases handler : Shell.walletWithdraw (Shell.Fixture.world Shell.Fixture.withdrawBytes)
      Shell.Fixture.verifiedLedger 90#u64 Shell.Fixture.vaultRef
      Shell.Fixture.recipientRef Shell.Fixture.receiptRef Shell.Fixture.sponsorRef fields with
  | error e =>
    simp only [Shell.Fixture.vaultRef, Shell.Fixture.recipientRef,
      Shell.Fixture.receiptRef, Shell.Fixture.sponsorRef, fields, List.append_assoc] at handler
    simp [Shell.dispatch, Shell.run, Shell.route, Shell.check, Shell.Fixture.withdrawData,
      Shell.Fixture.vaultRef, Shell.Fixture.recipientRef, Shell.Fixture.receiptRef, Shell.Fixture.sponsorRef,
      handler, Bind.bind, Except.bind] at raw
  | ok x =>
    have dispatch := withdraw_dispatch Shell.Fixture.unchangedCallee
      Shell.Fixture.unusedOracle x (by decide)
    have same := Shell.withdraw_fields handler
    rw [same] at dispatch
    have ledger : x.ledger = out := Except.ok.inj (dispatch.symm.trans raw)
    have stored : x.data = bytes := by
      have h := congrArg (fun l => (l Shell.Fixture.vaultRef.idx).data)
        (ledger.trans expected)
      simpa [Shell.Withdrawn.ledger, Shell.paymentLedger, Shell.Fixture.vaultRef,
        Shell.Fixture.recipientRef] using h
    exact ⟨x, rfl, stored ▸ decoded⟩

/-- Claim's existing planned fixture supplies actual per-step observations and
pays three lamports, leaving balances 97 and 43 and nonce two. -/
theorem claim_occurs :
    ∃ x : Shell.Claimed Shell.Cases.world Shell.Cases.planned 90#u64
      Shell.Cases.vaultRef Shell.Cases.recipientRef,
      Shell.walletClaim Shell.Cases.world Shell.Cases.planned 90#u64
        Shell.Cases.vaultRef Shell.Cases.recipientRef Shell.Cases.claimFields = .ok x ∧
      x.paid.vault.lamports = 97#u64 ∧ x.paid.recipient_lamports = 43#u64 ∧
      x.paid.vault.nonce = 2#u64 := by
  obtain ⟨x, handler, paid⟩ := Shell.Cases.claim_handler
  exact ⟨x, handler, by rw [paid]; rfl, by rw [paid]; rfl, by rw [paid]; rfl⟩

/-- Application-account projection for the finite setter example. -/
def account (c : Shell.Cell) : Solanalib.Runtime.Account :=
  { Solanalib.Runtime.Account.missing with
    owner := pubkey c.owner
    lamports := c.lamports.val
    data := Slh.bytes c.data.val
    executable := c.executable }

/-- Reuse the finite runtime metadata, projecting the actual nominal vault and recipient. -/
def before : Solanalib.Runtime.TxState :=
  { CloseFixture.before with
    keys := [pubkey (Shell.Fixture.addresses 1), pubkey (Shell.Fixture.addresses 3),
      pubkey Shell.Fixture.program]
    accts := [account (Shell.Fixture.verifiedLedger 1),
      account (Shell.Fixture.verifiedLedger 3), CloseFixture.programAccount] }

/-- The current wallet program may debit the vault. -/
def vaultCtx : Solanalib.Runtime.SetterCtx := ⟨pubkey Shell.Fixture.program, 0, true, .agave_4_3_2⟩

/-- A writable foreign recipient may receive a credit. -/
def recipientCtx : Solanalib.Runtime.SetterCtx :=
  ⟨pubkey Shell.Fixture.program, 1, true, .agave_4_3_2⟩

/-- The vault after an encoded 81-byte record is copied and its balance debited. -/
def debited (data : Solanalib.Runtime.Bytes) : Solanalib.Runtime.TxState :=
  { before with
    accts :=
      [{account (Shell.Fixture.verifiedLedger 1) with lamports := 97, data := data},
        account (Shell.Fixture.verifiedLedger 3), CloseFixture.programAccount]
    lamportsDelta := -3
    touched := [0, 0] }

/-- Credit balances the actual debit; no other account or allocation changes. -/
def after (data : Solanalib.Runtime.Bytes) : Solanalib.Runtime.TxState :=
  { debited data with
    accts :=
      [{account (Shell.Fixture.verifiedLedger 1) with lamports := 97, data := data},
        {account (Shell.Fixture.verifiedLedger 3) with lamports := 43},
        CloseFixture.programAccount]
    lamportsDelta := 0
    touched := [1, 0, 0] }

/-- ABI-v1/L account read-back executes the real debit and record-copy setters. -/
theorem vault_readback (data : Solanalib.Runtime.Bytes) (length : data.length = 81) :
    Solanalib.Runtime.readBackAcct .v1 .L before vaultCtx
      ⟨97, 81, data, pubkey Shell.Fixture.program⟩ 81 = .ok (debited data) := by
  simp [Solanalib.Runtime.readBackAcct, Solanalib.Runtime.lamportStep,
    Solanalib.Runtime.dataStep, Solanalib.Runtime.dataStepL,
    Solanalib.Runtime.canDataBeResized, Solanalib.Runtime.txCanDataBeResized,
    Solanalib.Runtime.canDataBeChanged, Solanalib.Runtime.setDataFromSlice,
    Solanalib.Runtime.ownerStep, Solanalib.Runtime.setLamports,
    Solanalib.Runtime.lengthBoundOk, Solanalib.Runtime.SetterCtx.owned,
    Solanalib.Runtime.TxState.acct, Solanalib.Runtime.TxState.setAcct,
    before, vaultCtx, debited, account, CloseFixture.before,
    Shell.Fixture.verifiedLedger, Shell.Fixture.initializedLedger,
    Shell.Fixture.initial, Shell.put,
    Slh.bytes, Shell.initialData_length, length,
    Solanalib.Runtime.MAX_ACCOUNT_DATA_LEN,
    Solanalib.Runtime.MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION]

/-- ABI-v1/L permits the corresponding foreign credit with unchanged recipient data. -/
theorem recipient_readback (data : Solanalib.Runtime.Bytes) :
    Solanalib.Runtime.readBackAcct .v1 .L (debited data) recipientCtx
      ⟨43, 0, [], pubkey Shell.systemId⟩ 0 = .ok (after data) := by rfl

/-- The actual encoded withdrawal output is admitted by both copied-memory
read-backs, with its valid nonce-one record and conserved debit plus credit. -/
theorem withdrawal_record_copied :
    ∃ data : Slice U8, data.length = 81 ∧
      data ≠ (Shell.Fixture.verifiedLedger Shell.Fixture.vaultRef.idx).data ∧
      (∃ rec, decode data = .ok (some rec) ∧ rec.nonce = 1#u64) ∧
      Solanalib.Runtime.readBackAcct .v1 .L before vaultCtx
        ⟨97, 81, Slh.bytes data.val, pubkey Shell.Fixture.program⟩ 81 =
          .ok (debited (Slh.bytes data.val)) ∧
      Solanalib.Runtime.readBackAcct .v1 .L (debited (Slh.bytes data.val)) recipientCtx
        ⟨43, 0, [], pubkey Shell.systemId⟩ 0 = .ok (after (Slh.bytes data.val)) ∧
      (after (Slh.bytes data.val)).lamportsDelta = 0 ∧
      (after (Slh.bytes data.val)).resizeDelta = 0 := by
  obtain ⟨x, _, decoded⟩ := withdrawal_occurs
  have encoded :
      encode (Shell.storeInput (Shell.Fixture.verifiedLedger Shell.Fixture.vaultRef.idx).data
        false x.paid.vault) x.paid.vault = .ok (true, x.data) := by
    simpa [Shell.storeInput] using x.encode_eq
  have sameLength : x.data.length =
      (Shell.Fixture.verifiedLedger Shell.Fixture.vaultRef.idx).data.length := by
    by_contra changed
    have impossible := Shell.store_resize_only_authorize _ _ _ false encoded changed
    cases impossible.1
  have initialLength :
      (Shell.Fixture.verifiedLedger Shell.Fixture.vaultRef.idx).data.length = 81 := by
    change (Shell.initialData Shell.Fixture.domain Shell.Fixture.key 255#u8).length = 81
    exact Shell.initialData_length _ _ _
  have size := sameLength.trans initialLength
  have byteLength : (Slh.bytes x.data.val).length = 81 := by
    simpa only [Slh.bytes, List.length_map] using size
  have changed : x.data ≠
      (Shell.Fixture.verifiedLedger Shell.Fixture.vaultRef.idx).data := by
    intro equal
    obtain ⟨rec, read, nonce⟩ := decoded
    rw [equal] at read
    have readOld := Shell.initialized_decode Shell.Fixture.domain Shell.Fixture.key 255#u8
    have records := readOld.symm.trans read
    simp only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] at records
    have nonces : (0#u64) = 1#u64 := (congrArg Record.nonce records).trans nonce
    exact (by decide : (0#u64) ≠ 1#u64) nonces
  exact ⟨x.data, size, changed, decoded, vault_readback _ byteLength,
    recipient_readback _, rfl, rfl⟩

/-- A foreign debit fails the runtime's actual lamport setter. -/
theorem foreign_debit_refused :
    Solanalib.Runtime.setLamports before recipientCtx 39 =
      .error .ExternalAccountLamportSpend := by rfl

/-- A foreign record write fails the runtime's actual data setter. -/
theorem foreign_write_refused :
    Solanalib.Runtime.setDataFromSlice before recipientCtx [1] =
      .error .ExternalAccountDataModified := by rfl

end Basalt.RuntimeBridge.PaymentFixture
