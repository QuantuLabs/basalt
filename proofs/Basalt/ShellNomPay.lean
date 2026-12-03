import Basalt.ShellWitness
import Basalt.ShellStorage

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def withdrawRecord : Record :=
  ⟨domain, key, 0#u64, 255#u8, false, Array.repeat 32#usize 0#u8, 0#u64⟩

private def withdrawLoaded : Loaded (world withdrawBytes) verifiedLedger 1 where
  record := withdrawRecord
  owned := rfl
  nonExecutable := rfl
  decoded := initialized_decode domain key 255#u8
  derived := by decide

private def withdrawPaid : Paid :=
  ⟨⟨97#u64, 1#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, 43#u64⟩

private def withdrawFieldsBytes : Bytes :=
  Basalt.leBytes 3#u64 ++ Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64

private theorem word_readback (v : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes v) = v := by
  have bytes : (core.num.U64.to_le_bytes v).val.map U8.bv = v.bv.toLEBytes := by
    have le := core.num.U64.to_le_bytes.step_spec v
    simp only [lift, WP.spec_ok] at le
    rw [le, List.map_map]
    simp
  have value := core.num.U64.from_le_bytes.step_spec (core.num.U64.to_le_bytes v)
  simp only [lift, WP.spec_ok] at value
  have bits := congrArg BitVec.toNat value
  simp only [BitVec.toNat_cast] at bits
  rw [bytes, BitVec.fromLEBytes_toLEBytes (by decide : 64 % 8 = 0)] at bits
  exact UScalar.eq_imp _ _ bits

private theorem word_le (v : U64) (rest : Bytes) :
    Basalt.Shell.word (Basalt.leBytes v ++ rest) = .ok (v, rest) := by
  have le : (core.num.U64.to_le_bytes v).val = Basalt.leBytes v := by
    simp [core.num.U64.to_le_bytes, Basalt.leBytes]
  rw [← le]
  simp [Basalt.Shell.word, chunk_array, word_readback, Bind.bind, Except.bind, pure, Except.pure]

private theorem withdraw_parse :
    withdrawFields withdrawFieldsBytes = .ok (3#u64, 0#u64, 90#u64) := by
  have last : word (Basalt.leBytes 90#u64) = .ok (90#u64, []) := by
    simpa only [List.append_nil] using word_le 90#u64 []
  simp [withdrawFields, withdrawFieldsBytes, List.append_assoc, word_le, last, check,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem withdraw_core :
    withdraw withdrawLoaded.vault
      (paymentAt (world withdrawBytes) verifiedLedger vaultRef recipientRef 3#u64 0#u64)
      90#u64 90#u64 true = .ok (.Ok withdrawPaid) := by
  have hn : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hd : U64.checked_sub 100#u64 3#u64 = some 97#u64 := by decide
  have hc : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
  simp [withdraw, live, settle, next_nonce, paymentAt, Loaded.vault,
    withdrawLoaded, withdrawRecord, withdrawPaid, verifiedLedger, initializedLedger,
    vaultRef, recipientRef, world, initial, lift,
    core.result.Result.Insts.CoreOpsTry.branch, hn, hd, hc]

private theorem extracted_ok {m : Aeneas.Std.Result α} {a : α} (h : m = .ok a) :
    extracted m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem decision_ok {m : Aeneas.Std.Result (core.result.Result α Refusal)} {a : α}
    (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem store_ok {s out : Slice U8} {v : Vault} (h : encode s v = .ok (true, out)) :
    store s v = .ok ⟨out, h⟩ := by
  simp only [store, extracted_ok h, Bind.bind, Except.bind]
  rfl

private theorem withdraw_handler :
    ∃ x : Withdrawn (world withdrawBytes) verifiedLedger 90#u64 vaultRef recipientRef receiptRef,
      walletWithdraw (world withdrawBytes) verifiedLedger 90#u64
        vaultRef recipientRef receiptRef withdrawFieldsBytes = .ok x ∧
      x.paid = withdrawPaid ∧
      ∃ rec, decode x.data = .ok (some rec) ∧ rec.nonce = 1#u64 := by
  obtain ⟨msg, hm, hb⟩ := withdraw_message_result
  have message : withdraw_message withdrawLoaded.scope
      ((world withdrawBytes).addr recipientRef.idx) 3#u64 0#u64 90#u64 = .ok msg := hm
  have signature : signed (world withdrawBytes) (verifiedLedger receiptRef.idx)
      withdrawLoaded.record.key msg.val = .ok true := by
    rw [hb]
    exact nominal_signature
  have base : Basalt.WalletBaseInvariant withdrawPaid.vault := by
    intro _
    exact ⟨rfl, rfl⟩
  obtain ⟨bytes, encoded, readback⟩ := Basalt.vault_roundtrip_written
    (verifiedLedger 1).data withdrawPaid.vault withdrawRecord withdrawLoaded.decoded
    (by change (initialData domain key 255#u8).length = 81
        exact initialData_length domain key 255#u8) base
  have writable : vaultRef.writable = true ∧ recipientRef.writable = true ∧
      (verifiedLedger recipientRef.idx).executable = false := by decide
  have loaded : load (world withdrawBytes) verifiedLedger vaultRef.idx = .ok withdrawLoaded :=
    load_complete withdrawLoaded
  have stored : store (verifiedLedger vaultRef.idx).data withdrawPaid.vault =
      .ok ⟨bytes, encoded⟩ := store_ok encoded
  unfold walletWithdraw
  simp only [observe_of_ok withdraw_parse, Bind.bind, Except.bind]
  simp only [check, dite_eq_left writable, Bind.bind, Except.bind]
  simp only [loaded, Bind.bind, Except.bind]
  simp only [extracted_ok message, Bind.bind, Except.bind]
  simp only [observe_of_ok signature, Bind.bind, Except.bind]
  simp only [decision_ok withdraw_core, Bind.bind, Except.bind]
  simp only [stored, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, { withdrawRecord with nonce := 1#u64, extended := false, head := Array.repeat 32#usize 0#u8, expiry := 0#u64 }, readback, rfl⟩

theorem nominal_withdraw : ∃ (out : Ledger 6) (bytes : Slice U8),
    dispatch (world withdrawBytes) unchangedCallee unusedOracle verifiedLedger 90#u64
      [vaultRef,recipientRef,receiptRef] withdrawData = .ok out ∧
    out = put (put verifiedLedger 1 {verifiedLedger 1 with lamports := 97#u64, data := bytes})
      3 {verifiedLedger 3 with lamports := 43#u64} ∧
    ∃ rec, decode bytes = .ok (some rec) ∧ rec.nonce = 1#u64 := by
  obtain ⟨x, handler, paid, readback⟩ := withdraw_handler
  refine ⟨x.ledger, x.data, ?_, ?_, readback⟩
  · simp only [vaultRef, recipientRef, receiptRef, withdrawFieldsBytes, List.append_assoc] at handler
    simp [dispatch, run, route, check, withdrawData, withdrawFieldsBytes,
      vaultRef, recipientRef, receiptRef, handler, Success.ledger,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp only [Withdrawn.ledger, paymentLedger, paid, withdrawPaid, vaultRef, recipientRef]


end Basalt.Shell.Fixture
