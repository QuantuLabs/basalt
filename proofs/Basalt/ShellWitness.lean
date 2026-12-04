import Basalt.ShellFixture
import Basalt.Shell
import Basalt.ShellInit
import Basalt.ShellReceipt

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sponsorRef : Ref 6 := ⟨0, true, true⟩
def vaultRef : Ref 6 := ⟨1, true, false⟩
def systemRef : Ref 6 := ⟨2, false, false⟩
def recipientRef : Ref 6 := ⟨3, true, false⟩
def receiptRef : Ref 6 := ⟨4, true, false⟩

def initializeData : Bytes := 0#u8 :: (domain.val ++ key.val)
def beginFields : Bytes := seed ++ key.val ++ head ++
  ((15#u8) :: (WALLET_CONTEXT.val ++ digest.val))
def beginData : Bytes := 5#u8 :: beginFields
def fiveData : Bytes := 6#u8 :: (seed ++ fiveLayers)
def twoData : Bytes := 6#u8 :: (seed ++ twoLayers)
def withdrawData : Bytes := 1#u8 ::
  (Basalt.leBytes 3#u64 ++ Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64)
def closeData : Bytes := 7#u8 :: seed

def initializedLedger : Ledger 6 :=
  put initial 1 { initial 1 with owner := program, data := initialData domain key 255#u8 }
def begunLedger : Ledger 6 := put initializedLedger 4 {initial 4 with data := started}
def intermediateLedger : Ledger 6 := put initializedLedger 4 {initial 4 with data := intermediate}
def verifiedLedger : Ledger 6 := put initializedLedger 4 {initial 4 with data := verified}

theorem transport_lengths : beginData.length = 3025 ∧ fiveData.length = 3537 ∧
    twoData.length = 1425 ∧ closeData.length = 17 := by
  simp only [beginData, beginFields, fiveData, twoData, closeData, seed,
    List.length_cons, List.length_append, List.length_replicate,
    Array.length_eq, head, fiveLayers, twoLayers]
  decide

theorem fixed_array (a : Array U8 size) : fixed size a.val = .ok a := by
  unfold fixed
  split
  · congr 1
    apply Std.Array.ext
    simp only [Std.Array.from_val]
  · rename_i h
    exact False.elim (h a.property)

theorem chunk_array (a : Array U8 size) (rest : Bytes) :
    chunk size (a.val ++ rest) = .ok (a, rest) := by
  have ht : (a.val ++ rest).take size.val = a.val := by
    simp [List.take_append, a.property]
  have hd : (a.val ++ rest).drop size.val = rest := by
    simp [List.drop_append, a.property]
  simp [chunk, ht, hd, fixed_array, Bind.bind, Except.bind, pure, Except.pure]

theorem initialize_fields : initFields (domain.val ++ key.val) = .ok (domain, key) := by
  simp [initFields, chunk_array, fixed_array, Bind.bind, Except.bind, pure, Except.pure]

theorem observe_of_ok {m : Res α} {a : α} (h : m = .ok a) :
    observe m = .ok ⟨a, h⟩ := by
  cases h
  rfl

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

def seedArray : Array U8 16#usize := Std.Array.from seed (by decide)
def headArray : Array U8 2928#usize := Std.Array.from head (by simp only [head, List.length_replicate]; rfl)
def beginParsed : ReceiptBeginFields :=
  ⟨seedArray, key, headArray, WALLET_CONTEXT.val, digest.val⟩

theorem begin_parse : parseReceiptBegin beginFields = .ok beginParsed := by
  have sd : seedArray.val = seed := by simp [seedArray]
  have hd : headArray.val = head := by simp [headArray]
  unfold beginFields
  rw [← sd, ← hd]
  simp only [List.append_assoc]
  simp [parseReceiptBegin, chunk_array, check, List.take_append, List.drop_append,
    beginParsed, Bind.bind, Except.bind, pure, Except.pure]

def unchangedCallee : Callee 6 := fun _ before after => after = before

def unusedOracle : Oracle (world withdrawBytes) unchangedCallee := fun _ _ => .error .runtime

def nominalJourney : Res (Ledger 6) := do
  let w := world withdrawBytes
  let l ← dispatch w unchangedCallee unusedOracle initial 90#u64
    [sponsorRef, vaultRef, systemRef] initializeData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] beginData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] fiveData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] twoData
  let l ← dispatch w unchangedCallee unusedOracle l 90#u64
    [vaultRef, recipientRef, receiptRef] withdrawData
  dispatch w unchangedCallee unusedOracle l 90#u64 [sponsorRef, receiptRef] closeData

theorem raw_empty_accounts_refused :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle initial 90#u64 [] initializeData =
      .error .argument := by rfl

theorem raw_unknown_opcode_refused :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle initial 90#u64
      [sponsorRef] [255#u8] = .error .instruction := by rfl

end Basalt.Shell.Fixture
