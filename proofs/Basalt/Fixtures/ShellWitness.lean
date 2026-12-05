/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellFixture
import Basalt.Shell
import Basalt.ShellInit
import Basalt.ShellReceipt

/-! # Six-account instruction journey inputs

Defines account references, raw instruction bytes, parsed receipt fields and intermediate
ledgers for the nominal initialize-to-close journey. Includes payload lengths and empty-account
and unknown-opcode refusal controls.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

/-- Selects writable signing account 0 as the journey's receipt sponsor and enrollment payer. -/
def sponsorRef : Ref 6 := ⟨0, true, true⟩
/-- Selects writable nonsigning account 1 as the journey's vault. -/
def vaultRef : Ref 6 := ⟨1, true, false⟩
/-- Selects readonly nonsigning account 2 as the journey's System program. -/
def systemRef : Ref 6 := ⟨2, false, false⟩
/-- Selects writable nonsigning account 3 as the journey's payment recipient. -/
def recipientRef : Ref 6 := ⟨3, true, false⟩
/-- Selects writable nonsigning account 4 as the journey's receipt. -/
def receiptRef : Ref 6 := ⟨4, true, false⟩

/-- Prefixes the fixture domain and key with initialization opcode zero. -/
def initializeData : Bytes := 0#u8 :: (domain.val ++ key.val)
/-- Encodes the seed, key, signature head, 15-byte wallet context and fixed digest for receipt
begin. -/
def beginFields : Bytes := seed ++ key.val ++ head ++
  ((15#u8) :: (WALLET_CONTEXT.val ++ digest.val))
/-- Prefixes the nominal receipt-begin fields with opcode 5. -/
def beginData : Bytes := 5#u8 :: beginFields
/-- Prefixes the fixture seed and five-layer fragment with receipt-advance opcode 6. -/
def fiveData : Bytes := 6#u8 :: (seed ++ fiveLayers)
/-- Prefixes the fixture seed and two-layer fragment with receipt-advance opcode 6. -/
def twoData : Bytes := 6#u8 :: (seed ++ twoLayers)
/-- Encodes withdrawal opcode 1 with amount 3, nonce zero and expiry 90. -/
def withdrawData : Bytes := 1#u8 ::
  (Basalt.leBytes 3#u64 ++ Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64)
/-- Prefixes the fixture seed with receipt-close opcode 7. -/
def closeData : Bytes := 7#u8 :: seed

/-- Installs program ownership and base enrollment bytes with bump 255 at the nominal vault account.
-/
def initializedLedger : Ledger 6 :=
  put initial 1 { initial 1 with owner := program, data := initialData domain key 255#u8 }
/-- Replaces the initialized ledger's receipt data with the stage-1 test receipt. -/
def begunLedger : Ledger 6 := put initializedLedger 4 {initial 4 with data := started}
/-- Replaces the initialized ledger's receipt data with the stage-6 test receipt. -/
def intermediateLedger : Ledger 6 := put initializedLedger 4 {initial 4 with data := intermediate}
/-- Replaces the initialized ledger's receipt data with the accepted stage-8 test receipt. -/
def verifiedLedger : Ledger 6 := put initializedLedger 4 {initial 4 with data := verified}

/-- Unconditionally beginData has length 3025, fiveData 3537, twoData 1425 and closeData 17 bytes.
-/
theorem transport_lengths : beginData.length = 3025 ∧ fiveData.length = 3537 ∧
    twoData.length = 1425 ∧ closeData.length = 17 := by
  simp only [beginData, beginFields, fiveData, twoData, closeData, seed,
    List.length_cons, List.length_append, List.length_replicate,
    Array.length_eq, head, fiveLayers, twoLayers]
  decide

theorem initialize_fields : initFields (domain.val ++ key.val) = .ok (domain, key) := by
  simp [initFields, chunk_array, fixed_array, Bind.bind, Except.bind, pure, Except.pure]

@[simp] theorem initial_payer : initial 0 = ⟨systemId, 997#u64, empty, false⟩ := rfl
@[simp] theorem initial_vault : initial 1 = ⟨systemId, 100#u64, empty, false⟩ := rfl
@[simp] theorem initial_system : initial 2 = ⟨systemId, 0#u64, empty, true⟩ := rfl
@[simp] theorem initial_recipient : initial 3 = ⟨systemId, 40#u64, empty, false⟩ := rfl
@[simp] theorem initial_receipt : initial 4 = ⟨program, 10#u64, blank, false⟩ := rfl
@[simp] theorem initial_target : initial 5 = ⟨systemId, 0#u64, empty, true⟩ := rfl
@[simp] theorem address_payer : addresses 0 = address 1 := rfl
@[simp] theorem address_vault : addresses 1 = address 2 := rfl
@[simp] theorem address_system : addresses 2 = systemId := rfl
@[simp] theorem address_recipient : addresses 3 = address 3 := rfl
@[simp] theorem address_receipt : addresses 4 = address 4 := rfl
@[simp] theorem address_target : addresses 5 = address 5 := rfl

@[simp] theorem four_ne_one : (4 : Fin 6) ≠ 1 := by decide
@[simp] theorem zero_ne_one : (0 : Fin 6) ≠ 1 := by decide
@[simp] theorem one_ne_zero : (1 : Fin 6) ≠ 0 := by decide
@[simp] theorem zero_ne_four : (0 : Fin 6) ≠ 4 := by decide
@[simp] theorem four_ne_zero : (4 : Fin 6) ≠ 0 := by decide

/-- Packages the fixture's sixteen receipt-seed bytes as a fixed-size array. -/
def seedArray : Array U8 16#usize := Std.Array.from seed (by decide)
/-- Packages the fixture's 2928 signature-head bytes as a fixed-size array. -/
def headArray : Array U8 2928#usize := Std.Array.from head (by simp only [head, List.length_replicate]; rfl)
/-- Supplies the parsed nominal begin request with the fixed seed, key, signature head, wallet
context and digest. -/
def beginParsed : ReceiptBeginFields :=
  ⟨seedArray, key, headArray, WALLET_CONTEXT.val, digest.val⟩

theorem begin_parse : parseReceiptBegin beginFields = .ok beginParsed := by
  have sd : seedArray.val = seed := by simp [seedArray]
  have hd : headArray.val = head := by simp [headArray]
  unfold beginFields
  rw [← sd, ← hd]
  simp only [List.append_assoc]
  simp [parseReceiptBegin, chunk_array, check,
    beginParsed, Bind.bind, Except.bind, pure, Except.pure]

/-- Permits only invocations whose resulting ledger is unchanged in the nominal journey. -/
def unchangedCallee : Callee 6 := fun _ before after => after = before

/-- Refuses every invocation because the nominal receipt-and-withdrawal journey performs no CPI. -/
def unusedOracle : Oracle (world withdrawBytes) unchangedCallee := fun _ _ => .error .runtime

/-- Runs initialization, receipt begin, five-layer advance, two-layer advance, withdrawal and
receipt close in sequence at slot 90. -/
def nominalJourney : Res (Ledger 6) := do
  let w := world withdrawBytes
  let l ← dispatch w unchangedCallee unusedOracle initial 90#u64
    [sponsorRef, vaultRef, systemRef] initializeData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] beginData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] fiveData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] twoData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64
    [vaultRef, recipientRef, receiptRef, sponsorRef] withdrawData
  dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] closeData

theorem raw_empty_accounts_refused :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle initial 90#u64 [] initializeData =
      .error .argument := by rfl

theorem raw_unknown_opcode_refused :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle initial 90#u64
      [sponsorRef] [255#u8] = .error .instruction := by rfl

end Basalt.Shell.Fixture
