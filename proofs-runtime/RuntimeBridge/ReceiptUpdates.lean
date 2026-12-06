/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.UpdateInstruction
import Slh.History

/-! # Sponsored receipt begin and advance

The linked verifier produces the receipt image. Its six source fields are written at the
original receipt offset. The loader installs the bytes and leaves every other account alone.
-/

open Solanalib.Runtime Aeneas Aeneas.Std
open Basalt.RuntimeBridge.UpdateBytes

namespace Basalt.RuntimeBridge.ReceiptUpdates

/-- Partitions a byte string at the exact field widths of a Rust copy schedule. -/
private def cut : List Nat → Bytes → List Bytes
  | [], _ => []
  | n :: ns, b => b.take n :: cut ns (b.drop n)

/-- Concatenation of successive field slices is the requested prefix. -/
private theorem join_cut (ns : List Nat) (b : Bytes) : (cut ns b).flatten = b.take ns.sum := by
  induction ns generalizing b with
  | nil => rfl
  | cons n ns ih => simp only [cut,List.flatten_cons,ih,List.sum_cons,List.take_add]

/-- Receipt writes appear as stage, key, binding, node, little-endian tree, and little-endian
leaf. -/
def parts (out : Slice U8) : List Bytes := cut [1,32,32,16,8,4] (Slh.bytes out.val)

/-- At the codec's canonical output, the six VM payloads are exactly the extracted field values. -/
theorem codec_parts (key binding : Shell.Addr) (p : basalt_slh.Progress) :
    parts (Slh.Receipt.Codec.encoded key binding p) =
      [Slh.bytes [(⟨BitVec.ofNat 8 (p.layers.val+1)⟩ : U8)], (pubkey key).bytes,
       (pubkey binding).bytes, Slh.bytes p.node.val,
         Slh.bytes (core.num.U64.to_le_bytes p.tree).val,
       Slh.bytes (core.num.U32.to_le_bytes p.leaf).val] := by
  simp [parts,cut,Slh.Receipt.Codec.encode,Slh.bytes,pubkey,List.take_append,List.drop_append,
    List.append_assoc]

/-- Every successful 93-byte result has the six specified widths and the field stores reproduce
all verifier bytes in order, independently of the previous receipt contents. -/
theorem receipt_edits (old out : Slice U8) (before : old.length = 93) (size : out.length = 93) :
    let a := Slh.bytes old.val
    let es := [Edit.put 0 (parts out)]
    (parts out).map List.length = [1,32,32,16,8,4] ∧
      Admitted (a.length + MAX_PERMITTED_DATA_INCREASE) a es ∧
      es.foldl Edit.apply a = Slh.bytes out.val := by
  have hw : (Slh.bytes out.val).length = 93 := by simpa [Slh.bytes,Slice.length] using size
  have ha : (Slh.bytes old.val).length = 93 := by simpa [Slh.bytes,Slice.length] using before
  have full : (parts out).flatten = Slh.bytes out.val := by
    rw [parts,join_cut]
    change (Slh.bytes out.val).take 93 = _
    rw [← hw,List.take_length]
  refine ⟨?_,?_,?_⟩
  · simp [parts,cut,hw,List.length_take,List.length_drop]
  · simp [Admitted,Edit.Fits,full,ha,hw]
  · simp [Edit.apply,full,writeAt,hw,List.drop_eq_nil_of_le (Nat.le_of_eq ha)]

/-- The signer, derived address, account owner and writable checks suffice
for the exact public sponsored-receipt routine. -/
private theorem sponsored {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {s r : Shell.Ref n}
    {seed : Shell.Bytes} (h : Shell.SponsoredReceipt w l s r seed) :
    Shell.sponsoredReceipt w l s r seed = .ok h := by
  simp only [Shell.sponsoredReceipt,Shell.check,dite_eq_left h.signer,dite_eq_left h.writable,
    dite_eq_left h.owner,dite_eq_left h.derived,
    Bind.bind,Except.bind,pure,Except.pure]

/-- Both receipt operations return a linked verifier image, with the six field writes addressed
to the second account. A writable sponsor is preserved along with every other peer. -/
structure Outcome {n : Nat} (w : Shell.World n) {c : Shell.Callee n} (o : Shell.Oracle w c)
    (l : Shell.Ledger n) (slot : U64) (refs : Slice (Shell.Ref n)) (wire : Slice U8)
    (r : Shell.Ref n) (out : Slice U8) (before after : TxState) : Prop where
  entry : Returned w o l (Shell.put l r.idx {l r.idx with data := out}) slot refs wire
  represented : Represents w (Shell.put l r.idx {l r.idx with data := out}) after
  receipt : after.acct r.idx.val = {before.acct r.idx.val with data := Slh.bytes out.val}
  others : ∀ i, i ≠ r.idx.val → after.acct i = before.acct i
  length : out.length = 93
  stage : 1 ≤ out.val[0]!.val ∧ out.val[0]!.val ≤ 8

/-- Common loader and pop step after the verifier has successfully supplied its field bytes. -/
private theorem finish {n : Nat} {W : World} {before after : TxState} {f : Frame}
    {w : Shell.World n} {c : Shell.Callee n} {o : Shell.Oracle w c} {l : Shell.Ledger n}
    {slot : U64} {refs : Slice (Shell.Ref n)} {wire : Slice U8} {out : Slice U8}
    (s r : Shell.Ref n) (frame : f.accounts = [instrAcct s,instrAcct r]) (different : s.idx ≠ r.idx)
    (rep : Represents w l before) (coherent : IndexCoherent before) (copied : W.prof.memConfig = .L)
    (size : (l r.idx).data.length = 93)
    (shape : out.length = 93 ∧ 1 ≤ out.val[0]!.val ∧ out.val[0]!.val ≤ 8)
    (events : Emits W before f .second [.put 0 (parts out)])
    (ran : ProcInstr W before f (.ok after))
    (h : Shell.dispatch w c o l slot refs.val wire.val = .ok (Shell.put l r.idx
      {l r.idx with data := out})) :
    Outcome w o l slot refs wire r out before after := by
  obtain ⟨_,safe,bytes⟩ := receipt_edits _ out size shape.1
  obtain ⟨rep',target,others⟩ := proc_records .second r s frame (Ne.symm different) rep coherent
    copied _ _ safe bytes events ran
  exact ⟨from_dispatch h,rep',target,others,shape.1,shape.2⟩

/-- The ordered sponsor and receipt positions pass the two generic public dispatch bounds. -/
private theorem count {n : Nat} (s r : Shell.Ref n) :
    0 < [s,r].length ∧ [s,r].length ≤ Shell.maxAccounts := by
  simp only [List.length_cons,List.length_nil]
  decide

/-- Successful linked receipt start, field parsing and sponsorship checks yield the public begin
result, extracted entry result and exact runtime ledger on a successful opcode-five invocation. -/
theorem begin_proc_instruction {W : World} {before after : TxState} {f : Frame}
    (unique : before.keys.Nodup) (program : before.key f.programIdx ≠ Ids.systemProgram)
    {l : Shell.Ledger before.keys.length} (s r : Shell.Ref before.keys.length)
    (refs : Slice (Shell.Ref before.keys.length)) (wire : Slice U8) (fields : Shell.Bytes)
    (roles : refs.val = [s,r]) (wireEq : wire.val = shellBytes f.data)
    (tag : shellBytes f.data = 5#u8 :: fields)
    (frame : f.accounts = [instrAcct s,instrAcct r]) (different : s.idx ≠ r.idx)
    (parsed : Shell.ReceiptBeginFields) (parse : Shell.parseReceiptBegin fields = .ok parsed)
    (checks : Shell.SponsoredReceipt (shellWorld W before.keys unique
      (before.key f.programIdx) program)
      l s r parsed.seed.val) (out : Slice U8)
    (start : @Link.start (hashModel W.prims) (l r.idx).data parsed.key parsed.context parsed.message
      parsed.head.val = .ok out)
    (rep : Represents (shellWorld W before.keys unique (before.key f.programIdx) program) l
      (instructionEntry before))
    (copied : W.prof.memConfig = .L)
    (events : Emits W before f .second [.put 0 (parts out)])
    (ran : ProcInstr W before f (.ok after)) (callee : Shell.Callee before.keys.length)
    (oracle : Shell.Oracle (shellWorld W before.keys unique
      (before.key f.programIdx) program) callee) :
    let w := shellWorld W before.keys unique (before.key f.programIdx) program
    Shell.beginReceipt w l s r fields = .ok (.begin fields parsed parse checks out start) ∧
      Outcome w oracle l (word64 W.sysvars.clock.slot) refs wire r out
        (instructionEntry before) after := by
  let w := shellWorld W before.keys unique (before.key f.programIdx) program
  change Shell.SponsoredReceipt w l s r parsed.seed.val at checks
  have source : w.crypto.start (l r.idx).data parsed.key parsed.context parsed.message
      parsed.head.val = .ok out := start
  have handler : Shell.beginReceipt w l s r fields = .ok
    (.begin fields parsed parse checks out source) := by
    simp only [Shell.beginReceipt,Shell.observe_of_ok parse,Bind.bind,Except.bind,sponsored checks,
      Shell.observe_of_ok source,pure,Except.pure]
  obtain ⟨ctx,msg,head,actual⟩ := @Link.start_ok (hashModel W.prims) _ _ _ _ _ _ start
  have shape := @Slh.Public.start_total (hashModel W.prims) (l r.idx).data parsed.key ctx msg head
  simp only [actual, WP.spec_ok] at shape
  have distinct : ([s,r].map Shell.Ref.idx).Nodup := by simpa using different
  obtain ⟨written, runEntry⟩ := instruction_entry ran
  refine ⟨handler, finish s r frame different rep (writeIxSysvarIndex_coherent written) copied
    (w.crypto.start_input_length _ _ _ _ _ _ source) shape
    (by simpa only [Emits, push_instructionEntry] using events) runEntry ?_⟩
  change Shell.dispatch w callee oracle l (word64 W.sysvars.clock.slot) refs.val wire.val = .ok _
  rw [roles,wireEq,tag]
  simp only [Shell.dispatch,Shell.run,Shell.route,Shell.check,dite_eq_left (count s r),
    dite_eq_left distinct,show (5#u8).val = 5 from rfl,handler,Shell.Success.ledger,
    Shell.ReceiptChange.ledger,Bind.bind,Except.bind,pure,Except.pure]

/-- Successful linked receipt step, seed parsing and sponsorship checks yield the public advance
result, extracted entry result and exact runtime ledger on a successful opcode-six invocation. -/
theorem advance_proc_instruction {W : World} {before after : TxState} {f : Frame}
    (unique : before.keys.Nodup) (program : before.key f.programIdx ≠ Ids.systemProgram)
    {l : Shell.Ledger before.keys.length} (s r : Shell.Ref before.keys.length)
    (refs : Slice (Shell.Ref before.keys.length)) (wire : Slice U8) (fields : Shell.Bytes)
    (roles : refs.val = [s,r]) (wireEq : wire.val = shellBytes f.data)
    (tag : shellBytes f.data = 6#u8 :: fields)
    (frame : f.accounts = [instrAcct s,instrAcct r]) (different : s.idx ≠ r.idx)
    (seed : Shell.ReceiptSeed) (layers : Shell.Bytes)
    (parse : Shell.chunk 16#usize fields = .ok (seed,layers))
    (checks : Shell.SponsoredReceipt (shellWorld W before.keys unique
      (before.key f.programIdx) program)
      l s r seed.val) (out : Slice U8)
    (step : @Link.step (hashModel W.prims) (l r.idx).data layers = .ok out)
    (rep : Represents (shellWorld W before.keys unique (before.key f.programIdx) program) l
      (instructionEntry before))
    (copied : W.prof.memConfig = .L)
    (events : Emits W before f .second [.put 0 (parts out)])
    (ran : ProcInstr W before f (.ok after)) (callee : Shell.Callee before.keys.length)
    (oracle : Shell.Oracle (shellWorld W before.keys unique
      (before.key f.programIdx) program) callee) :
    let w := shellWorld W before.keys unique (before.key f.programIdx) program
    Shell.advanceReceipt w l s r fields = .ok (.advance fields seed layers parse checks out step) ∧
      Outcome w oracle l (word64 W.sysvars.clock.slot) refs wire r out
        (instructionEntry before) after := by
  let w := shellWorld W before.keys unique (before.key f.programIdx) program
  change Shell.SponsoredReceipt w l s r seed.val at checks
  have source : w.crypto.step (l r.idx).data layers = .ok out := step
  have handler : Shell.advanceReceipt w l s r fields =
      .ok (.advance fields seed layers parse checks out source) := by
    simp only [Shell.advanceReceipt,Shell.observe_of_ok parse,Bind.bind,Except.bind,
      sponsored checks,
      Shell.observe_of_ok source,pure,Except.pure]
  obtain ⟨chunk,actual⟩ := @Link.step_ok (hashModel W.prims) _ _ _ step
  have shape := @Slh.Public.step_total (hashModel W.prims) (l r.idx).data chunk
  simp only [actual, WP.spec_ok] at shape
  have distinct : ([s,r].map Shell.Ref.idx).Nodup := by simpa using different
  obtain ⟨written, runEntry⟩ := instruction_entry ran
  refine ⟨handler, finish s r frame different rep (writeIxSysvarIndex_coherent written) copied
    (w.crypto.step_input_length _ _ _ source) shape
    (by simpa only [Emits, push_instructionEntry] using events) runEntry ?_⟩
  change Shell.dispatch w callee oracle l (word64 W.sysvars.clock.slot) refs.val wire.val = .ok _
  rw [roles,wireEq,tag]
  simp only [Shell.dispatch,Shell.run,Shell.route,Shell.check,dite_eq_left (count s r),
    dite_eq_left distinct,show (6#u8).val = 6 from rfl,handler,Shell.Success.ledger,
    Shell.ReceiptChange.ledger,Bind.bind,Except.bind,pure,Except.pure]

end Basalt.RuntimeBridge.ReceiptUpdates
