/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellWitness

/-! # Nominal receipt lifecycle transitions

Proves sponsored begin, five-layer and two-layer advances and close on the nominal account
fixture, including the resulting receipt ledgers.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

/-- The concrete signed sponsor and derived target satisfy the shared sponsorship check. -/
private theorem sponsored_ok {w : World n} {l : Ledger n} {s r : Ref n} {sd : Bytes}
    (q : SponsoredReceipt w l s r sd) : sponsoredReceipt w l s r sd = .ok q := by
  simp only [sponsoredReceipt, check, dite_eq_left q.signer, dite_eq_left q.writable,
    dite_eq_left q.owner, dite_eq_left q.derived, Bind.bind, Except.bind, pure, Except.pure]

private def sponsorChecks (l : Ledger 6) (d : Slice U8)
    (cell : l 4 = {initial 4 with data := d}) (_length : d.length = 93) :
    SponsoredReceipt (world withdrawBytes) l sponsorRef receiptRef seedArray.val where
  signer := rfl
  writable := rfl
  owner := by change (l 4).owner = program; rw [cell]; rfl
  derived := by
    change address 4 = hash withdrawBytes ((address 1).val ++ seed ++ program.val)
    simp [hash]

private theorem begin_raw (l : Ledger 6) (f : Bytes)
    (q : ReceiptChange (world withdrawBytes) l sponsorRef receiptRef)
    (h : beginReceipt (world withdrawBytes) l sponsorRef receiptRef f = .ok q) :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle l 90#u64
      [sponsorRef,receiptRef] (5#u8 :: f) = .ok q.ledger := by
  simp only [sponsorRef, receiptRef] at h
  simp [dispatch, run, route, check, sponsorRef, receiptRef, h, Success.ledger,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem advance_raw (l : Ledger 6) (f : Bytes)
    (q : ReceiptChange (world withdrawBytes) l sponsorRef receiptRef)
    (h : advanceReceipt (world withdrawBytes) l sponsorRef receiptRef f = .ok q) :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle l 90#u64
      [sponsorRef,receiptRef] (6#u8 :: f) = .ok q.ledger := by
  simp only [sponsorRef, receiptRef] at h
  simp [dispatch, run, route, check, sponsorRef, receiptRef, h, Success.ledger,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem close_raw (l : Ledger 6) (f : Bytes)
    (q : ReceiptChange (world withdrawBytes) l sponsorRef receiptRef)
    (h : closeReceipt (world withdrawBytes) l sponsorRef receiptRef f = .ok q) :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle l 90#u64
      [sponsorRef,receiptRef] (7#u8 :: f) = .ok q.ledger := by
  simp only [sponsorRef, receiptRef] at h
  simp [dispatch, run, route, check, sponsorRef, receiptRef, h, Success.ledger,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem repeat_put (l : Ledger n) (i : Fin n) (a b : Cell) :
    put (put l i a) i b = put l i b := by
  funext j
  by_cases eq : j = i
  · subst j; simp
  · simp [eq]

/-- The raw nominal sponsored begin installs the concrete started receipt state. -/
theorem nominal_begin :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle initializedLedger 90#u64
      [sponsorRef,receiptRef] beginData = .ok begunLedger := by
  have cell : initializedLedger 4 = initial 4 := by simp [initializedLedger]
  let q := sponsorChecks initializedLedger blank (by rw [cell]; rfl) (by decide)
  have st : (world withdrawBytes).crypto.start (initializedLedger receiptRef.idx).data
      beginParsed.key beginParsed.context beginParsed.message beginParsed.head.val = .ok started := by
    have st0 := (stages withdrawBytes).1
    have old : (initializedLedger receiptRef.idx).data = blank := by
      change (initializedLedger 4).data = blank
      rw [cell]
      rfl
    have hh : beginParsed.head.val = head := by simp only [beginParsed, headArray, Std.Array.from_val]
    rw [old, hh]
    exact st0
  let change := ReceiptChange.begin beginFields beginParsed begin_parse q started st
  have h : beginReceipt (world withdrawBytes) initializedLedger sponsorRef receiptRef beginFields =
      .ok change := by
    simp only [beginReceipt, observe_of_ok begin_parse, Bind.bind, Except.bind]
    have chk : sponsoredReceipt (world withdrawBytes) initializedLedger sponsorRef receiptRef beginParsed.seed.val = .ok q := sponsored_ok q
    rw [chk]
    simp only [observe_of_ok st, pure, Except.pure, change]
  have hraw := begin_raw _ _ _ h
  change _ = (Except.ok (ε := Err) (put initializedLedger 4 {initializedLedger 4 with data := started})) at hraw
  rw [cell] at hraw
  exact hraw

private theorem nominal_advance (l : Ledger 6) (d out : Slice U8) (layers : Bytes)
    (cell : l 4 = {initial 4 with data := d}) (length : d.length = 93)
    (st : (crypto withdrawBytes).step d layers = .ok out) :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle l 90#u64 [sponsorRef,receiptRef]
      (6#u8 :: (seed ++ layers)) = .ok (put l 4 {initial 4 with data := out}) := by
  let q := sponsorChecks l d cell length
  have parsed : chunk 16#usize (seed ++ layers) = .ok (seedArray,layers) := chunk_array seedArray layers
  have step : (world withdrawBytes).crypto.step (l receiptRef.idx).data layers = .ok out := by
    change (crypto withdrawBytes).step (l 4).data layers = .ok out
    rw [cell]
    exact st
  let change := ReceiptChange.advance (seed ++ layers) seedArray layers parsed q out step
  have h : advanceReceipt (world withdrawBytes) l sponsorRef receiptRef (seed ++ layers) = .ok change := by
    simp only [advanceReceipt, observe_of_ok parsed, Bind.bind, Except.bind]
    rw [sponsored_ok q]
    simp only [observe_of_ok step, pure, Except.pure, change]
  have hraw := advance_raw _ _ _ h
  change _ = (Except.ok (ε := Err) (put l 4 {l 4 with data := out})) at hraw
  rw [cell] at hraw
  exact hraw

theorem nominal_five :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle begunLedger 90#u64
      [sponsorRef,receiptRef] fiveData = .ok intermediateLedger := by
  have h := nominal_advance begunLedger started intermediate fiveLayers
    (by simp [begunLedger]) (receipt_length _) (stages withdrawBytes).2.1
  simpa only [begunLedger, repeat_put, intermediateLedger, fiveData] using h

theorem nominal_two :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle intermediateLedger 90#u64
      [sponsorRef,receiptRef] twoData = .ok verifiedLedger := by
  have h := nominal_advance intermediateLedger intermediate verified twoLayers
    (by simp [intermediateLedger]) (receipt_length _) (stages withdrawBytes).2.2
  simpa only [intermediateLedger, repeat_put, verifiedLedger, twoData] using h

/-- Given the stated sponsor/verified-receipt cells, raw close credits sponsor 1007 and clears the receipt. -/
theorem nominal_close (l : Ledger 6) (s : l 0 = initial 0)
    (r : l 4 = {initial 4 with data := verified}) :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle l 90#u64 [sponsorRef,receiptRef]
      closeData = .ok (put (put l 0 {initial 0 with lamports := 1007#u64}) 4 (closedReceipt (l 4))) := by
  let q := sponsorChecks l verified r (receipt_length _)
  have parsed : fixed 16#usize seed = .ok seedArray := fixed_array seedArray
  have refunded : refund (l sponsorRef.idx).lamports (l receiptRef.idx).lamports = .ok (.Ok 1007#u64) := by
    change refund (l 0).lamports (l 4).lamports = _
    rw [s,r]
    change refund 997#u64 10#u64 = .ok (.Ok 1007#u64)
    rcases Basalt.refund_result 997#u64 10#u64 with ⟨v,h,hv⟩ | ⟨_,bad⟩
    · have eq : v = 1007#u64 := UScalar.eq_imp _ _ (by simpa using hv)
      simpa only [eq] using h
    · simp at bad
  have dec : decision (refund (l sponsorRef.idx).lamports (l receiptRef.idx).lamports) =
      .ok ⟨1007#u64,refunded⟩ := by
    generalize he : refund (l sponsorRef.idx).lamports (l receiptRef.idx).lamports = m at refunded ⊢
    cases refunded
    rfl
  have noWallet : ¬ (((l receiptRef.idx).data.length = 81 ∨
      (l receiptRef.idx).data.length = 121) ∧
      (l receiptRef.idx).data.val.take 8 = MAGIC.val) := by
    rw [show receiptRef.idx = 4 from rfl, r]
    simp [verified, receipt, Slice.length, key, address]
  let change := ReceiptChange.close seed (by decide) q rfl noWallet 1007#u64 refunded
  have h : closeReceipt (world withdrawBytes) l sponsorRef receiptRef seed = .ok change := by
    simp only [closeReceipt, check, dite_eq_left (show seed.length ≤ 32 from by decide), Bind.bind, Except.bind]
    have chk : sponsoredReceipt (world withdrawBytes) l sponsorRef receiptRef seed = .ok q := sponsored_ok q
    rw [chk]
    simp only [dite_eq_left (show sponsorRef.writable = true from rfl),
      dite_eq_left noWallet, dec, pure, Except.pure, change]
  have hraw := close_raw _ _ _ h
  change _ = (Except.ok (ε := Err) (put (put l 0 {l 0 with lamports := 1007#u64}) 4 (closedReceipt (l 4)))) at hraw
  rw [s] at hraw
  exact hraw

end Basalt.Shell.Fixture
