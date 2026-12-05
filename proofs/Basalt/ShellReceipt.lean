/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellBase
import Basalt.Helpers
import Basalt.CodecDecode

/-! # Sponsored receipt lifecycle

Sponsorship, derived addresses, account ownership and length constrain receipt begin, advance
and close. The supplied verifier controls fragment and stage admission. The lifecycle results
track verification data and the sponsor refund.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {l : Ledger n} {sponsor receipt : Ref n}



/-- The sixteen-byte seed used by begin and advance. -/
abbrev ReceiptSeed := Aeneas.Std.Array U8 16#usize

/-- Requires the signing sponsor, writable program-owned target and the derived address. -/
structure SponsoredReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : Bytes) : Type where
  signer : sponsor.signer = true
  writable : receipt.writable = true
  owner : (l receipt.idx).owner = w.program
  derived : w.addr receipt.idx =
    w.crypto.sha256 ((w.addr sponsor.idx).val ++ seed ++ w.program.val)

/-- Retains the checks in the order used by sponsored. -/
def sponsoredReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : Bytes) : Res (SponsoredReceipt w l sponsor receipt seed) := do
  let hs ← check (sponsor.signer = true) .signer
  let hw ← check (receipt.writable = true) .argument
  let ha ← check ((l receipt.idx).owner = w.program) .account
  let hd ← check (w.addr receipt.idx =
    w.crypto.sha256 ((w.addr sponsor.idx).val ++ seed ++ w.program.val)) .seeds
  return ⟨hs.down, hw.down, ha.down, hd.down⟩

/-- Carries a sixteen-byte sponsorship seed, 32-byte key, 2928-byte signature head, context bytes
and message bytes for receipt begin. -/
structure ReceiptBeginFields where
  seed : ReceiptSeed
  key : Addr
  head : Aeneas.Std.Array U8 2928#usize
  context : Bytes
  message : Bytes

/-- Parses the sponsor seed, public key and signature-head/context/message fields supplied to begin.
-/
def parseReceiptBegin (fields : Bytes) : Res ReceiptBeginFields := do
  let (seed, rest) ← chunk 16#usize fields
  let (key, rest) ← chunk 32#usize rest
  let (head, rest) ← chunk 2928#usize rest
  match rest with
  | [] => .error .instruction
  | count :: rest =>
    let _ ← check (count.val ≤ rest.length) .instruction
    return ⟨seed, key, head, rest.take count.val, rest.drop count.val⟩

/-- Distinguishes receipt begin, fragment advance and close transitions. -/
inductive ReceiptKind where
  | begin | advance | close
  deriving DecidableEq

/-- Successful records retain actual parser, sponsorship and delegated call results. -/
inductive ReceiptChange (w : World n) (l : Ledger n) (sponsor receipt : Ref n) where
  | begin (fields : Bytes) (parsed : ReceiptBeginFields)
      (parse : parseReceiptBegin fields = .ok parsed)
      (checks : SponsoredReceipt w l sponsor receipt parsed.seed.val)
      (out : Slice U8)
      (started : w.crypto.start (l receipt.idx).data parsed.key parsed.context parsed.message
        parsed.head.val = .ok out)
  | advance (fields : Bytes) (seed : ReceiptSeed) (layers : Bytes)
      (parse : chunk 16#usize fields = .ok (seed, layers))
      (checks : SponsoredReceipt w l sponsor receipt seed.val)
      (out : Slice U8)
      (stepped : w.crypto.step (l receipt.idx).data layers = .ok out)
  | close (fields : Bytes) (bound : fields.length ≤ 32)
      (checks : SponsoredReceipt w l sponsor receipt fields)
      (sponsorWritable : sponsor.writable = true)
      (noWallet : ¬ (((l receipt.idx).data.length = 81 ∨
        (l receipt.idx).data.length = 121) ∧
        (l receipt.idx).data.val.take 8 = basalt_core.MAGIC.val))
      (credited : U64)
      (refunded : basalt_core.refund (l sponsor.idx).lamports (l receipt.idx).lamports =
        .ok (.Ok credited))

/-- The begin, advance or close tag of a receipt change. -/
def ReceiptChange.kind : ReceiptChange w l sponsor receipt → ReceiptKind
  | .begin .. => .begin
  | .advance .. => .advance
  | .close .. => .close

/-- The empty account data installed in the modeled close path. -/
def emptyReceiptData : Slice U8 := Slice.from [] (by scalar_tac)

/-- Resets a closed receipt's owner to the System program, balance to zero and data to empty while
preserving its executable flag. -/
def closedReceipt (c : Cell) : Cell :=
  { c with owner := systemId, lamports := 0#u64, data := emptyReceiptData }

/-- Applies the prescribed receipt or sponsor update to the ledger. -/
def ReceiptChange.ledger : ReceiptChange w l sponsor receipt → Ledger n
  | .begin _ _ _ _ out _ => put l receipt.idx { l receipt.idx with data := out }
  | .advance _ _ _ _ _ out _ => put l receipt.idx { l receipt.idx with data := out }
  | .close _ _ _ _ _ credited _ =>
    put (put l sponsor.idx { l sponsor.idx with lamports := credited }) receipt.idx
      (closedReceipt (l receipt.idx))

/-- A begin certificate records the sponsor and the verifier’s initial receipt bytes. -/
def beginReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Bytes) : Res (ReceiptChange w l sponsor receipt) := do
  let p ← observe (parseReceiptBegin fields)
  let checks ← sponsoredReceipt w l sponsor receipt p.val.seed.val
  let out ← observe (w.crypto.start (l receipt.idx).data p.val.key p.val.context p.val.message
    p.val.head.val)
  return .begin fields p.val p.property checks out.val out.property

/-- An advance certificate records the sponsored receipt and its verifier transition. -/
def advanceReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Bytes) : Res (ReceiptChange w l sponsor receipt) := do
  let p ← observe (chunk 16#usize fields)
  let checks ← sponsoredReceipt w l sponsor receipt p.val.1.val
  let out ← observe (w.crypto.step (l receipt.idx).data p.val.2)
  return .advance fields p.val.1 p.val.2 p.property checks out.val out.property

/-- A close certificate records the checked refund and the closed receipt. -/
def closeReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Bytes) : Res (ReceiptChange w l sponsor receipt) := do
  let bound ← check (fields.length ≤ 32) .instruction
  let checks ← sponsoredReceipt w l sponsor receipt fields
  let hw ← check (sponsor.writable = true) .argument
  let noWallet ← check (¬ (((l receipt.idx).data.length = 81 ∨
    (l receipt.idx).data.length = 121) ∧
    (l receipt.idx).data.val.take 8 = basalt_core.MAGIC.val)) .account
  let out ← decision (basalt_core.refund (l sponsor.idx).lamports (l receipt.idx).lamports)
  return .close fields bound.down checks hw.down noWallet.down out.val out.property

/-- Addresses outside the two handler positions retain their complete cell. -/
theorem ReceiptChange.others (change : ReceiptChange w l sponsor receipt)
    (i : Fin n) (hs : i ≠ sponsor.idx) (hr : i ≠ receipt.idx) :
    change.ledger i = l i := by
  cases change <;> simp [ReceiptChange.ledger, hr, hs]

/-- Successful receipt writes retain the program-owner check. -/
theorem ReceiptChange.receipt_input (change : ReceiptChange w l sponsor receipt) :
    (l receipt.idx).owner = w.program := by
  cases change with
  | begin _ _ _ checks _ _ => exact checks.owner
  | advance _ _ _ _ checks _ _ => exact checks.owner
  | close _ _ checks _ _ _ _ => exact checks.owner

/-- Neither verifier input nor a close target can decode as a wallet. -/
theorem ReceiptChange.target_not_decodable (change : ReceiptChange w l sponsor receipt) :
    ¬ (∃ rec, decode (l receipt.idx).data = .ok (some rec)) := by
  intro valid
  have facts := (Basalt.decode_accepts_iff _).mp valid
  cases change with
  | begin _ _ _ _ _ started =>
    have len := w.crypto.start_input_length _ _ _ _ _ _ started
    omega
  | advance _ _ _ _ _ _ stepped =>
    have len := w.crypto.step_input_length _ _ _ stepped
    omega
  | close _ _ _ _ noWallet _ _ => exact noWallet facts

/-- Decoded wallets keep owner and data, including a sponsor receiving a refund. -/
theorem ReceiptChange.vault_unchanged (change : ReceiptChange w l sponsor receipt)
    (i : Fin n) (valid : ∃ rec, decode (l i).data = .ok (some rec)) :
    (change.ledger i).owner = (l i).owner ∧ (change.ledger i).data = (l i).data := by
  have hr : i ≠ receipt.idx := by
    intro h
    subst i
    exact change.target_not_decodable valid
  cases change with
  | begin => simp [ReceiptChange.ledger, hr]
  | advance => simp [ReceiptChange.ledger, hr]
  | close =>
    by_cases hs : i = sponsor.idx
    · subst i; simp [ReceiptChange.ledger, hr]
    · simp [ReceiptChange.ledger, hr, hs]

/-- For distinct sponsor and receipt positions, begin and advance preserve both balances, while
close refunds the entire receipt balance to the sponsor and leaves the receipt at zero. -/
theorem ReceiptChange.balances (change : ReceiptChange w l sponsor receipt)
    (distinct : sponsor.idx ≠ receipt.idx) :
    match change.kind with
    | .begin | .advance =>
      (change.ledger sponsor.idx).lamports = (l sponsor.idx).lamports ∧
      (change.ledger receipt.idx).lamports = (l receipt.idx).lamports
    | .close =>
      (change.ledger sponsor.idx).lamports.val =
        (l sponsor.idx).lamports.val + (l receipt.idx).lamports.val ∧
      (change.ledger receipt.idx).lamports = 0#u64 := by
  cases change with
  | begin => simp [ReceiptChange.kind, ReceiptChange.ledger, distinct]
  | advance => simp [ReceiptChange.kind, ReceiptChange.ledger, distinct]
  | close _ _ _ _ _ credited refunded =>
    simpa [ReceiptChange.kind, ReceiptChange.ledger, distinct, closedReceipt] using
      Basalt.refund_exact refunded

/-- Given ReceiptLayout and initial receipt integrity, begin, advance and close preserve integrity.
`Basalt.Shell.ReceiptChange.transition` gives the System owner after close for distinct sponsor and
target indices. -/
theorem ReceiptChange.integrity (change : ReceiptChange w l sponsor receipt)
    (layout : ReceiptLayout w.crypto) (initial : Integrity w.crypto w.program l) :
    Integrity w.crypto w.program change.ledger := by
  intro i owner size
  cases change with
  | begin fields parsed parse checks out started =>
    by_cases hr : i = receipt.idx
    · subst i
      right
      simpa [ReceiptChange.ledger] using ReceiptReach.start started
    · simp only [ReceiptChange.ledger, put_other _ _ _ _ hr] at owner size ⊢
      exact initial i owner size
  | advance fields seed layers parse checks out stepped =>
    have reachable : ReceiptReach w.crypto (l receipt.idx).data := by
      rcases initial receipt.idx checks.owner (w.crypto.step_input_length _ _ _ stepped) with blanked | reached
      · exact False.elim (layout.blank_step layers out (blanked ▸ stepped))
      · exact reached
    by_cases hr : i = receipt.idx
    · subst i
      right
      simpa [ReceiptChange.ledger] using ReceiptReach.step reachable stepped
    · simp only [ReceiptChange.ledger, put_other _ _ _ _ hr] at owner size ⊢
      exact initial i owner size
  | close fields bound checks writable noWallet credited refunded =>
    by_cases hr : i = receipt.idx
    · subst i
      have impossible : systemId = w.program := by
        simpa [ReceiptChange.ledger, closedReceipt] using owner
      exact False.elim (w.program_distinct impossible.symm)
    · by_cases hs : i = sponsor.idx
      · subst i
        simp [ReceiptChange.ledger, hr] at owner size ⊢
        exact initial sponsor.idx owner size
      · simp only [ReceiptChange.ledger, put_other _ _ _ _ hr,
          put_other _ _ _ _ hs] at owner size ⊢
        exact initial i owner size

/-- A receipt operation conserves the total balance of the ledger. -/
theorem ReceiptChange.conservation (change : ReceiptChange w l sponsor receipt)
    (distinct : sponsor.idx ≠ receipt.idx) : total change.ledger = total l := by
  apply total_pair distinct
  · have pair := change.balances distinct
    cases hk : change.kind <;> simp only [hk] at pair
    · rw [pair.1, pair.2]
    · rw [pair.1, pair.2]
    · rw [pair.1, pair.2]
      simp
  · intro i hs hr
    rw [change.others i hs hr]

/-- Common seed and sponsorship projections used by dispatch. -/
def ReceiptChange.seed : ReceiptChange w l sponsor receipt → Bytes
  | .begin _ p .. => p.seed.val
  | .advance _ seed .. => seed.val
  | .close fields .. => fields

/-- Projects the sponsorship certificate already carried by a successful receipt change. -/
def ReceiptChange.sponsored (change : ReceiptChange w l sponsor receipt) :
    SponsoredReceipt w l sponsor receipt change.seed :=
  match change with
  | .begin _ _ _ checks .. => checks
  | .advance _ _ _ _ checks .. => checks
  | .close _ _ checks .. => checks

/-- A successful begin handler can only return the begin constructor. -/
theorem beginReceipt_kind (h : beginReceipt w l sponsor receipt fields = .ok change) :
    change.kind = .begin := by
  unfold beginReceipt at h
  obtain ⟨p, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨checks, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨out, _, h⟩ := exists_ok_of_bind_ok h
  have same : ReceiptChange.begin fields p.val p.property checks out.val out.property = change :=
    Except.ok.inj h
  rw [← same]
  rfl

/-- A successful advance handler can only return the advance constructor. -/
theorem advanceReceipt_kind (h : advanceReceipt w l sponsor receipt fields = .ok change) :
    change.kind = .advance := by
  unfold advanceReceipt at h
  obtain ⟨p, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨checks, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨out, _, h⟩ := exists_ok_of_bind_ok h
  have same : ReceiptChange.advance fields p.val.1 p.val.2 p.property checks out.val out.property =
      change := Except.ok.inj h
  rw [← same]
  rfl

/-- A successful close handler can only return the close constructor. -/
theorem closeReceipt_kind (h : closeReceipt w l sponsor receipt fields = .ok change) :
    change.kind = .close := by
  unfold closeReceipt at h
  obtain ⟨bound, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨checks, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨hw, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨noWallet, _, h⟩ := exists_ok_of_bind_ok h
  obtain ⟨out, _, h⟩ := exists_ok_of_bind_ok h
  have same : ReceiptChange.close fields bound.down checks hw.down noWallet.down
      out.val out.property = change := Except.ok.inj h
  rw [← same]
  rfl

/-- For distinct sponsor and receipt indices, begin and advance install the bytes returned by start
or step. Close gives the checked sponsor refund, an empty System-owned target and sponsor
writability. -/
theorem ReceiptChange.transition (change : ReceiptChange w l sponsor receipt)
    (distinct : sponsor.idx ≠ receipt.idx) :
    match change.kind with
    | .begin => ∃ p : ReceiptBeginFields,
        w.crypto.start (l receipt.idx).data p.key p.context p.message p.head.val =
          .ok (change.ledger receipt.idx).data
    | .advance => ∃ layers : Bytes,
        w.crypto.step (l receipt.idx).data layers = .ok (change.ledger receipt.idx).data
    | .close =>
        basalt_core.refund (l sponsor.idx).lamports (l receipt.idx).lamports =
          .ok (.Ok (change.ledger sponsor.idx).lamports) ∧
        (change.ledger receipt.idx).owner = systemId ∧
        (change.ledger receipt.idx).data = emptyReceiptData ∧ sponsor.writable = true := by
  cases change with
  | begin fields parsed parse checks out started =>
    exact ⟨parsed, by simpa [ReceiptChange.ledger] using started⟩
  | advance fields seed layers parse checks out stepped =>
    exact ⟨layers, by simpa [ReceiptChange.ledger] using stepped⟩
  | close fields bound checks writable noWallet credited refunded =>
    simpa [ReceiptChange.kind, ReceiptChange.ledger, distinct, closedReceipt] using
      And.intro refunded writable

/-- Empty begin data is refused before any account or cryptographic call. -/
theorem beginReceipt_empty : beginReceipt w l sponsor receipt [] = .error .instruction := by
  simp [beginReceipt, parseReceiptBegin, observe, chunk, fixed, Bind.bind, Except.bind]

/-- Empty advance data cannot supply the 16-byte seed. -/
theorem advanceReceipt_empty : advanceReceipt w l sponsor receipt [] = .error .instruction := by
  simp [advanceReceipt, observe, chunk, fixed, Bind.bind, Except.bind]

/-- Close refuses seeds exceeding Solana's 32-byte bound before account access. -/
theorem closeReceipt_overlength (fields : Bytes) (over : 32 < fields.length) :
    closeReceipt w l sponsor receipt fields = .error .instruction := by
  simp [closeReceipt, check, Nat.not_le.mpr over, Bind.bind, Except.bind]

/-- Every successful receipt change uses a seed within Solana's bound. -/
theorem ReceiptChange.seed_length (change : ReceiptChange w l sponsor receipt) :
    change.seed.length ≤ 32 := by
  cases change with
  | begin => simp [ReceiptChange.seed]
  | advance => simp [ReceiptChange.seed]
  | close _ bound _ _ _ _ _ => exact bound

end Basalt.Shell
