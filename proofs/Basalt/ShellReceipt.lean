import Basalt.ShellBase
import Basalt.Helpers

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {l : Ledger n} {sponsor receipt : Ref n}

/-! Hand-written receipt lifecycle from `program/src/lib.rs`. The verifier owns fragment and stage checks. -/

abbrev ReceiptSeed := Aeneas.Std.Array U8 16#usize

structure SponsoredReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : ReceiptSeed) : Type where
  signer : sponsor.signer = true
  writable : receipt.writable = true
  owner : (l receipt.idx).owner = w.program
  length : (l receipt.idx).data.length = 93
  nonexec : (l receipt.idx).executable = false
  derived : w.addr receipt.idx =
    w.crypto.sha256 ((w.addr sponsor.idx).val ++ seed.val ++ w.program.val)

/-- Retains the checks in the order used by sponsored. -/
def sponsoredReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (seed : ReceiptSeed) : Res (SponsoredReceipt w l sponsor receipt seed) := do
  let hs ← check (sponsor.signer = true) .signer
  let hw ← check (receipt.writable = true) .argument
  let ha ← check ((l receipt.idx).owner = w.program ∧
    (l receipt.idx).data.length = 93 ∧ (l receipt.idx).executable = false) .account
  let hd ← check (w.addr receipt.idx =
    w.crypto.sha256 ((w.addr sponsor.idx).val ++ seed.val ++ w.program.val)) .seeds
  return ⟨hs.down, hw.down, ha.down.1, ha.down.2.1, ha.down.2.2, hd.down⟩

structure ReceiptBeginFields where
  seed : ReceiptSeed
  key : Addr
  head : Aeneas.Std.Array U8 2928#usize
  context : Bytes
  message : Bytes

def parseReceiptBegin (fields : Bytes) : Res ReceiptBeginFields := do
  let (seed, rest) ← chunk 16#usize fields
  let (key, rest) ← chunk 32#usize rest
  let (head, rest) ← chunk 2928#usize rest
  match rest with
  | [] => .error .instruction
  | count :: rest =>
    let _ ← check (count.val ≤ rest.length) .instruction
    return ⟨seed, key, head, rest.take count.val, rest.drop count.val⟩

inductive ReceiptKind where
  | begin | advance | close
  deriving DecidableEq

/-- Successful records retain actual parser, sponsorship and delegated call results. -/
inductive ReceiptChange (w : World n) (l : Ledger n) (sponsor receipt : Ref n) where
  | begin (fields : Bytes) (parsed : ReceiptBeginFields)
      (parse : parseReceiptBegin fields = .ok parsed)
      (checks : SponsoredReceipt w l sponsor receipt parsed.seed)
      (out : Slice U8)
      (started : w.crypto.start (l receipt.idx).data parsed.key parsed.context parsed.message
        parsed.head.val = .ok out)
  | advance (fields : Bytes) (seed : ReceiptSeed) (layers : Bytes)
      (parse : chunk 16#usize fields = .ok (seed, layers))
      (checks : SponsoredReceipt w l sponsor receipt seed)
      (out : Slice U8)
      (stepped : w.crypto.step (l receipt.idx).data layers = .ok out)
  | close (fields : Bytes) (seed : ReceiptSeed)
      (parse : fixed 16#usize fields = .ok seed)
      (checks : SponsoredReceipt w l sponsor receipt seed)
      (sponsorWritable : sponsor.writable = true)
      (credited : U64)
      (refunded : basalt_core.refund (l sponsor.idx).lamports (l receipt.idx).lamports =
        .ok (.Ok credited))

def ReceiptChange.kind : ReceiptChange w l sponsor receipt → ReceiptKind
  | .begin .. => .begin
  | .advance .. => .advance
  | .close .. => .close

def emptyReceiptData : Slice U8 := Slice.from [] (by scalar_tac)

def closedReceipt (c : Cell) : Cell :=
  { c with owner := systemId, lamports := 0#u64, data := emptyReceiptData }

def ReceiptChange.ledger : ReceiptChange w l sponsor receipt → Ledger n
  | .begin _ _ _ _ out _ => put l receipt.idx { l receipt.idx with data := out }
  | .advance _ _ _ _ _ out _ => put l receipt.idx { l receipt.idx with data := out }
  | .close _ _ _ _ _ credited _ =>
    put (put l sponsor.idx { l sponsor.idx with lamports := credited }) receipt.idx
      (closedReceipt (l receipt.idx))

/-! Begin correspondence.

| Rust lines | Model operation |
| --- | --- |
| 522–531 | Read 16 seed bytes, 32 key bytes, the 2,928-byte head, the context-length byte, context and remaining message. |
| 532, 500–513 | Require signer, writable receipt, program owner, size 93, non-executable receipt, then compare the SHA-256 seeded address. |
| 533 | Pass the borrowed state, key, context, message and head to start and retain its successful state. |
-/
def beginReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Bytes) : Res (ReceiptChange w l sponsor receipt) := do
  let p ← observe (parseReceiptBegin fields)
  let checks ← sponsoredReceipt w l sponsor receipt p.val.seed
  let out ← observe (w.crypto.start (l receipt.idx).data p.val.key p.val.context p.val.message
    p.val.head.val)
  return .begin fields p.val p.property checks out.val out.property

/-! Advance correspondence.

| Rust lines | Model operation |
| --- | --- |
| 542–544 | Split the 16-byte seed and layer bytes. |
| 545, 500–513 | Run the sponsor and receipt checks in order. |
| 546 | Pass the remaining bytes to step and retain its successful state. |
-/
def advanceReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Bytes) : Res (ReceiptChange w l sponsor receipt) := do
  let p ← observe (chunk 16#usize fields)
  let checks ← sponsoredReceipt w l sponsor receipt p.val.1
  let out ← observe (w.crypto.step (l receipt.idx).data p.val.2)
  return .advance fields p.val.1 p.val.2 p.property checks out.val out.property

/-! Close correspondence.

| Rust lines | Model operation |
| --- | --- |
| 555–557 | Require exactly 16 seed bytes. |
| 558–561 | Run the sponsor and receipt checks, then require a writable sponsor. |
| 562–563 | Use the extracted checked refund, credit the sponsor, and close to zero balance, zero length and System ownership. |
-/
def closeReceipt (w : World n) (l : Ledger n) (sponsor receipt : Ref n)
    (fields : Bytes) : Res (ReceiptChange w l sponsor receipt) := do
  let seed ← observe (fixed 16#usize fields)
  let checks ← sponsoredReceipt w l sponsor receipt seed.val
  let hw ← check (sponsor.writable = true) .argument
  let out ← decision (basalt_core.refund (l sponsor.idx).lamports (l receipt.idx).lamports)
  return .close fields seed.val seed.property checks hw.down out.val out.property

/-- Addresses outside the two handler positions retain their complete cell. -/
theorem ReceiptChange.others (change : ReceiptChange w l sponsor receipt)
    (i : Fin n) (hs : i ≠ sponsor.idx) (hr : i ≠ receipt.idx) :
    change.ledger i = l i := by
  cases change <;> simp [ReceiptChange.ledger, hr, hs]

/-- Successful receipt writes always carry the original receipt owner and size checks. -/
theorem ReceiptChange.receipt_input (change : ReceiptChange w l sponsor receipt) :
    (l receipt.idx).owner = w.program ∧ (l receipt.idx).data.length = 93 := by
  cases change with
  | begin _ _ _ checks _ _ => exact ⟨checks.owner, checks.length⟩
  | advance _ _ _ _ checks _ _ => exact ⟨checks.owner, checks.length⟩
  | close _ _ _ checks _ _ _ => exact ⟨checks.owner, checks.length⟩

/-- Existing 81/121-byte vaults keep owner and data, including a sponsor receiving a refund. -/
theorem ReceiptChange.vault_unchanged (change : ReceiptChange w l sponsor receipt)
    (i : Fin n) (size : (l i).data.length = 81 ∨ (l i).data.length = 121) :
    (change.ledger i).owner = (l i).owner ∧ (change.ledger i).data = (l i).data := by
  have hr : i ≠ receipt.idx := by
    intro h
    subst i
    have := change.receipt_input.2
    omega
  cases change with
  | begin => simp [ReceiptChange.ledger, hr]
  | advance => simp [ReceiptChange.ledger, hr]
  | close =>
    by_cases hs : i = sponsor.idx
    · subst i; simp [ReceiptChange.ledger, hr]
    · simp [ReceiptChange.ledger, hr, hs]

/-- P5: exact pair balances. The instruction-wide account check supplies the distinct ledger positions. -/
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

/-- Integrity follows actual start/step equations; close removes the receipt owner. -/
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
      rcases initial receipt.idx checks.owner checks.length with blanked | reached
      · exact False.elim (layout.blank_step layers out (blanked ▸ stepped))
      · exact reached
    by_cases hr : i = receipt.idx
    · subst i
      right
      simpa [ReceiptChange.ledger] using ReceiptReach.step reachable stepped
    · simp only [ReceiptChange.ledger, put_other _ _ _ _ hr] at owner size ⊢
      exact initial i owner size
  | close fields seed parse checks writable credited refunded =>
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

/-- P5: conservation over the complete finite ledger. -/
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
def ReceiptChange.seed : ReceiptChange w l sponsor receipt → ReceiptSeed
  | .begin _ p .. => p.seed
  | .advance _ seed .. => seed
  | .close _ seed .. => seed

def ReceiptChange.sponsored (change : ReceiptChange w l sponsor receipt) :
    SponsoredReceipt w l sponsor receipt change.seed :=
  match change with
  | .begin _ _ _ checks .. => checks
  | .advance _ _ _ _ checks .. => checks
  | .close _ _ _ checks .. => checks

private theorem receipt_bind_ok {α β : Type} {m : Res α} {f : α → Res β} {out : β}
    (h : (m >>= f) = .ok out) : ∃ a, m = .ok a ∧ f a = .ok out := by
  cases hm : m with
  | error e => simp [hm, Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [hm, Bind.bind, Except.bind] using h⟩

/-- A successful begin handler can only return the begin constructor. -/
theorem beginReceipt_kind (h : beginReceipt w l sponsor receipt fields = .ok change) :
    change.kind = .begin := by
  unfold beginReceipt at h
  obtain ⟨p, _, h⟩ := receipt_bind_ok h
  obtain ⟨checks, _, h⟩ := receipt_bind_ok h
  obtain ⟨out, _, h⟩ := receipt_bind_ok h
  have same : ReceiptChange.begin fields p.val p.property checks out.val out.property = change :=
    Except.ok.inj h
  rw [← same]
  rfl

/-- A successful advance handler can only return the advance constructor. -/
theorem advanceReceipt_kind (h : advanceReceipt w l sponsor receipt fields = .ok change) :
    change.kind = .advance := by
  unfold advanceReceipt at h
  obtain ⟨p, _, h⟩ := receipt_bind_ok h
  obtain ⟨checks, _, h⟩ := receipt_bind_ok h
  obtain ⟨out, _, h⟩ := receipt_bind_ok h
  have same : ReceiptChange.advance fields p.val.1 p.val.2 p.property checks out.val out.property =
      change := Except.ok.inj h
  rw [← same]
  rfl

/-- A successful close handler can only return the close constructor. -/
theorem closeReceipt_kind (h : closeReceipt w l sponsor receipt fields = .ok change) :
    change.kind = .close := by
  unfold closeReceipt at h
  obtain ⟨seed, _, h⟩ := receipt_bind_ok h
  obtain ⟨checks, _, h⟩ := receipt_bind_ok h
  obtain ⟨hw, _, h⟩ := receipt_bind_ok h
  obtain ⟨out, _, h⟩ := receipt_bind_ok h
  have same : ReceiptChange.close fields seed.val seed.property checks hw.down out.val out.property =
      change := Except.ok.inj h
  rw [← same]
  rfl

/-- The state installed by the handler is the output of its actual delegated operation. -/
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
  | close fields seed parse checks writable credited refunded =>
    simpa [ReceiptChange.kind, ReceiptChange.ledger, distinct, closedReceipt] using
      And.intro refunded writable

/-- Empty begin data is refused before any account or cryptographic call. -/
theorem beginReceipt_empty : beginReceipt w l sponsor receipt [] = .error .instruction := by
  simp [beginReceipt, parseReceiptBegin, observe, chunk, fixed, Bind.bind, Except.bind]

/-- Empty advance data cannot supply the 16-byte seed. -/
theorem advanceReceipt_empty : advanceReceipt w l sponsor receipt [] = .error .instruction := by
  simp [advanceReceipt, observe, chunk, fixed, Bind.bind, Except.bind]

/-- Empty close data cannot supply the exact 16-byte seed. -/
theorem closeReceipt_empty : closeReceipt w l sponsor receipt [] = .error .instruction := by
  simp [closeReceipt, observe, fixed, Bind.bind, Except.bind]

/-- Concrete full refund and overflow cases use the extracted Rust decision. -/
theorem receipt_refund_values :
    basalt_core.refund 5#u64 7#u64 = .ok (.Ok 12#u64) ∧
    basalt_core.refund 18446744073709551615#u64 1#u64 = .ok (.Err .Overflow) := by
  exact Basalt.balances_witness.2.2

/-- A 16-byte all-zero seed is accepted by the exact array parser. -/
theorem receipt_seed_value : ∃ seed : ReceiptSeed,
    fixed 16#usize (List.replicate 16 0#u8) = .ok seed ∧ seed.val = List.replicate 16 0#u8 := by
  exact ⟨Aeneas.Std.Array.from (List.replicate 16 0#u8) (by scalar_tac), rfl, rfl⟩

end Basalt.Shell
