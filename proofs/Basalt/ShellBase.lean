/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Sequence
import Basalt.EncodingLayout
import Basalt.CodecRoundTrip

/-! # Account ledger and receipt assumptions

Defines finite account cells with immutable distinct addresses, instruction privileges, refusal
classes, runtime parameters and the cryptographic interface. Receipt layout, reachability and
soundness expose the assumptions used by wallet authorization. The runtime supplies one position
per account, including empty System accounts.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

/-- The 32-byte address used for account identity in the entry model. -/
abbrev Addr := Aeneas.Std.Array U8 32#usize
/-- A list of Rust-model bytes used to represent input data. -/
abbrev Bytes := List U8
/-- The all-zero address used for the System program in this model. -/
abbrev systemId : Addr := Basalt.zeroHead

/-- Error classes exposed by the modeled dispatcher. -/
inductive Err where
  | argument | instruction | account | seeds | signer | program | funds | overflow | signature
  | runtime
  deriving DecidableEq, Repr

/-- An account-model result with an explicit refusal class. -/
abbrev Res := Except Err

/-- A ledger operation either returns its error or supplies its successful value. -/
theorem error_or_ok {α : Type} (r : Res α) :
    (∃ e, r = .error e) ∨ ∃ a, r = .ok a := by
  cases r with
  | error e => exact .inl ⟨e, rfl⟩
  | ok a => exact .inr ⟨a, rfl⟩

theorem exists_ok_of_bind_ok {α β : Type} {m : Res α} {f : α → Res β} {out : β}
    (h : (m >>= f) = .ok out) : ∃ a, m = .ok a ∧ f a = .ok out := by
  cases hm : m with
  | error e => simp [hm, Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [hm, Bind.bind, Except.bind] using h⟩


/-- Refusal classes for the extracted core decisions. -/
def refuse : Refusal → Err
  | .Amount | .Expired | .Plan | .Meta => .argument
  | .Nonce => .account
  | .NonceExhausted | .Overflow => .overflow
  | .Funds => .funds
  | .Signature => .signature

/-- Returns evidence of the decidable guard when it holds and the given refusal otherwise. -/
def check (p : Prop) [Decidable p] (e : Err) : Res (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e

/-- Turns a missing optional result into the supplied account error. -/
def fromOption (v : Option α) (e : Err) : Res α := v.elim (.error e) .ok

/-- Retain the successful call equation without adding a test or a premise. -/
def observe (m : Res α) : Res {a // m = .ok a} :=
  match m with
  | .ok a => .ok ⟨a, rfl⟩
  | .error e => .error e

/-- Retains the equation witnessing a normal return from an extracted Rust call. -/
def extracted {α : Type} (m : Aeneas.Std.Result α) : Res {a // m = .ok a} :=
  m.cases (motive := fun x => Res {a // x = .ok a})
    (fun a => .ok ⟨a, rfl⟩) (fun _ _ => .error .runtime) (.error .runtime)

/-- Retains the successful wallet decision and its return equation. -/
def decision {α : Type} (m : Aeneas.Std.Result (core.result.Result α Refusal)) :
    Res {a // m = .ok (.Ok a)} :=
  do
    let ⟨r, hr⟩ ← extracted m
    match r, hr with
    | .Ok a, h => return ⟨a, h⟩
    | .Err e, _ => throw (refuse e)

/-- Rust instruction-data chunks and little-endian u64 conversion. -/
def fixed (n : Usize) (bs : Bytes) : Res (Aeneas.Std.Array U8 n) :=
  if h : bs.length = n.val then .ok (Aeneas.Std.Array.from bs h) else .error .instruction

/-- Reads a fixed-size prefix and returns the remainder when the bytes fit. -/
def chunk (n : Usize) (bs : Bytes) : Res (Aeneas.Std.Array U8 n × Bytes) := do
  let a ← fixed n (bs.take n.val)
  return (a, bs.drop n.val)

/-- Reads a little-endian 64-bit word and the remaining instruction data. -/
def word (bs : Bytes) : Res (U64 × Bytes) := do
  let (a, rest) ← chunk 8#usize bs
  return (core.num.U64.from_le_bytes a, rest)

/-- Parses two little-endian 64-bit words followed by exactly one 32-byte head. -/
def planFields (bs : Bytes) : Res (U64 × U64 × Addr) := do
  let (a, rest) ← word bs
  let (b, rest) ← word rest
  return (a, b, ← fixed 32#usize rest)

/-- Provides the 93 zero bytes used for an unstarted receipt account. -/
def blank : Slice U8 := Slice.from (List.replicate 93 0#u8) (by scalar_tac)

/-- The cryptographic interface supplies SHA-256, receipt start, step, proof and binding operations,
and SLH signature verification. -/
structure Crypto where
  sha256 : Bytes → Addr
  start : Slice U8 → Addr → Bytes → Bytes → Bytes → Res (Slice U8)
  step : Slice U8 → Bytes → Res (Slice U8)
  start_input_length : ∀ old k ctx msg head out,
    start old k ctx msg head = .ok out → old.length = 93
  step_input_length : ∀ old layers out, step old layers = .ok out → old.length = 93
  proves : Slice U8 → Addr → Addr → Bool
  binding : Bytes → Bytes → Option Addr
  slhVerify : Addr → Bytes → Bytes → Bytes → Bool

/-- The states produced by successful start and step calls of the supplied crypto interface. -/
inductive ReceiptReach (c : Crypto) : Slice U8 → Prop where
  | start (h : c.start old key ctx msg head = .ok out) : ReceiptReach c out
  | step (before : ReceiptReach c old) (h : c.step old layers = .ok out) : ReceiptReach c out

/-- The sole cryptographic soundness hypothesis, stated on receipts reachable through start/step. -/
def ReceiptSound (c : Crypto) : Prop :=
  ∀ s k b, ReceiptReach c s → c.proves s k b = true →
    ∃ ctx msg sig, c.binding ctx msg = some b ∧ c.slhVerify k ctx msg sig = true

/-- Prefixes context and message bytes with zero and the context length reduced to one byte for
receipt binding. -/
def frame (ctx msg : Bytes) : Bytes :=
  0#u8 :: (⟨BitVec.ofNat 8 ctx.length⟩ : U8) :: (ctx ++ msg)

/-- Receipt layout requires 93-byte successful receipts, unique proved bindings, rejection of blank
receipts by proof and step operations, and framed hash binding exactly for contexts up to 255 bytes
and messages up to 256 bytes. -/
structure ReceiptLayout (c : Crypto) : Prop where
  proves_length : ∀ s k b, c.proves s k b = true → s.length = 93
  proves_binding : ∀ s k a b, c.proves s k a = true → c.proves s k b = true → a = b
  blank_proves : ∀ k b, c.proves blank k b = false
  blank_step : ∀ layers out, c.step blank layers ≠ .ok out
  start_length : ∀ old k ctx msg head out, c.start old k ctx msg head = .ok out → out.length = 93
  step_length : ∀ old layers out, c.step old layers = .ok out → out.length = 93
  binding_bytes : ∀ ctx msg, c.binding ctx msg =
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some (c.sha256 (frame ctx msg)) else none

/-- Supplies the program, account identities, runtime parameters and crypto interpretation. -/
structure World (n : Nat) where
  addr : Fin n → Addr
  distinct : Function.Injective addr
  program : Addr
  program_distinct : program ≠ systemId
  crypto : Crypto
  findPda : Addr → Addr → Addr → Option (Addr × U8)
  derivePda : Addr → Addr → Addr → U8 → Option Addr
  rentRate : Option U64
  minimum : Nat → Option U64

/-- Effective rent floor after reading Rent, checking the byte product, and querying the SDK. -/
def World.rent (w : World n) (size : Nat) : U64 :=
  match w.rentRate with
  | none => 0#u64
  | some rate =>
    if (128 + size) * rate.val ≤ U64.max then (w.minimum size).getD 0#u64 else 0#u64

/-- A successful PDA search is canonical when its returned bump derives the returned address and is
at least every other successful bump for the same inputs. -/
def Canonical (w : World n) : Prop := ∀ p d k a b,
  w.findPda p d k = some (a,b) →
    w.derivePda p d k b = some a ∧
    ∀ b' a', w.derivePda p d k b' = some a' → b'.val ≤ b.val

/-- Requires equality of both derivation tuples whenever they produce the specified address. -/
def PdaUniqueAt (w : World n) (a : Addr) : Prop := ∀ p d k b p' d' k' b',
  w.derivePda p d k b = some a → w.derivePda p' d' k' b' = some a →
  (p,d,k,b) = (p',d',k',b')

/-- Stores an account's owner, lamport balance, byte data and executable flag at a ledger index. -/
structure Cell where
  owner : Addr
  lamports : U64
  data : Slice U8
  executable : Bool

/-- An addressed view of a ledger cell. -/
structure Account extends Cell where
  address : Addr

/-- A finite-index function returning each account cell. -/
abbrev Ledger (n : Nat) := Fin n → Cell

/-- Pairs the indexed cell with the address supplied by the world. -/
def accountAt (w : World n) (l : Ledger n) (i : Fin n) : Account := ⟨l i, w.addr i⟩

/-- Identifies one ledger position with the privileges of this instruction. -/
structure Ref (n : Nat) where
  idx : Fin n
  writable : Bool
  signer : Bool
  deriving DecidableEq

/-- Updates one ledger position. -/
def put (l : Ledger n) (i : Fin n) (c : Cell) : Ledger n := Function.update l i c

@[simp] theorem put_here (l : Ledger n) (i : Fin n) (c : Cell) : put l i c i = c :=
  Function.update_self ..

@[simp] theorem put_other (l : Ledger n) (i j : Fin n) (c : Cell) (h : j ≠ i) :
    put l i c j = l j := Function.update_of_ne h ..

/-- Sums lamports over all indices of the account ledger. -/
def total (l : Ledger n) : Nat := ∑ i : Fin n, (l i).lamports.val

/-- Changing only two distinct positions with conserved combined balance preserves the finite sum. -/
theorem total_pair {l t : Ledger n} {i j : Fin n} (different : i ≠ j)
    (pair : (t i).lamports.val + (t j).lamports.val = (l i).lamports.val + (l j).lamports.val)
    (other : ∀ k, k ≠ i → k ≠ j → (t k).lamports = (l k).lamports) : total t = total l := by
  let f (z : Ledger n) (k : Fin n) := (z k).lamports.val
  have splitSum (z : Ledger n) : total z =
      (∑ k ∈ (Finset.univ.erase i).erase j, f z k) + f z j + f z i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rfl
  have rest : (∑ k ∈ (Finset.univ.erase i).erase j, f t k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, f l k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase] at hk
    exact congrArg UScalar.val (other k hk.2.1 hk.1)
  rw [splitSum t, splitSum l, rest]
  dsimp [f]
  omega

/-- Requires every program-owned 93-byte account to be blank or reachable through successful receipt
start and step calls. -/
def Integrity (c : Crypto) (program : Addr) (l : Ledger n) : Prop :=
  ∀ i, (l i).owner = program → (l i).data.length = 93 →
    (l i).data = blank ∨ ReceiptReach c (l i).data

/-- The owner check precedes the binding and the receipt call. -/
def signed (w : World n) (r : Cell) (key : Addr) (msg : Bytes) : Res Bool := do
  if r.owner ≠ w.program then return false
  let b ← fromOption (w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 msg).val) .argument
  return w.crypto.proves r.data key b

/-- Successful extraction of both membership and the exact proved binding from the Rust-shaped check. -/
theorem signed_true {w : World n} {r : Cell} {key : Addr} {msg : Bytes}
    (h : signed w r key msg = .ok true) :
    r.owner = w.program ∧ ∃ b, w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 msg).val = some b ∧
      w.crypto.proves r.data key b = true := by
  by_cases ho : r.owner = w.program
  · cases hb : w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 msg).val with
    | none => simp [signed, ho, hb, fromOption, Bind.bind, Except.bind] at h
    | some b =>
      exact ⟨ho, b, rfl, by simpa [signed, ho, hb, fromOption, Bind.bind, Except.bind, pure, Except.pure] using h⟩
  · simp [signed, ho, pure, Except.pure] at h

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
    simp [a.property]
  have hd : (a.val ++ rest).drop size.val = rest := by
    simp [a.property]
  simp [chunk, ht, hd, fixed_array, Bind.bind, Except.bind, pure, Except.pure]

theorem observe_of_ok {m : Res α} {a : α} (h : m = .ok a) :
    observe m = .ok ⟨a, h⟩ := by
  cases h
  rfl

theorem word_le (v : U64) (rest : Bytes) :
    Basalt.Shell.word (Basalt.leBytes v ++ rest) = .ok (v, rest) := by
  have le : (core.num.U64.to_le_bytes v).val = Basalt.leBytes v := by
    simp [core.num.U64.to_le_bytes, Basalt.leBytes]
  rw [← le]
  simp [Basalt.Shell.word, chunk_array, Basalt.word_readback, Bind.bind, Except.bind, pure, Except.pure]

theorem extracted_ok {m : Aeneas.Std.Result α} {a : α} (h : m = .ok a) :
    extracted m = .ok ⟨a, h⟩ := by cases h; rfl

theorem decision_ok {m : Aeneas.Std.Result (core.result.Result α Refusal)} {a : α}
    (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl


theorem observe_error {α : Type} {m : Res α} {e : Err} (h : m = .error e) :
    observe m = .error e := by cases h; rfl

theorem decision_error {α : Type}
    {m : Aeneas.Std.Result (core.result.Result α Refusal)} {e : Refusal}
    (h : m = .ok (.Err e)) : decision m = .error (refuse e) := by cases h; rfl

end Basalt.Shell
