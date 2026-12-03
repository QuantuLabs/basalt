import Slh.Digits

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result ControlFlow WP
namespace Slh.Wots

/-- Sum of the message nibbles processed by the extracted loop. -/
def nibbleSum (message : Array U8 16#usize) : Nat → Nat
  | 0 => 0
  | i+1 => nibbleSum message i + message.val[i]!.val / 16 + message.val[i]!.val % 16

/-- Exact bytes already written, together with the running checksum equation. -/
def LengthsInv (message : Array U8 16#usize) (lengths : Array U8 35#usize)
    (checksum : U16) (i : Usize) : Prop :=
  i.val ≤ 16 ∧ checksum.val + nibbleSum message i.val = 30*i.val ∧
  ∀ k < i.val,
    lengths.val[2*k]!.val = message.val[k]!.val / 16 ∧
    lengths.val[2*k+1]!.val = message.val[k]!.val % 16

theorem nibble_bounds (byte : U8) :
    byte.val / 16 ≤ 15 ∧ byte.val % 16 ≤ 15 := by
  have h : byte.val < 256 := byte.hmax
  omega

theorem nibbleSum_bound (message : Array U8 16#usize) (i : Nat) :
    nibbleSum message i ≤ 30*i := by
  induction i with
  | zero => simp [nibbleSum]
  | succ i ih =>
    have hb := nibble_bounds (message.val[i]!)
    simp only [nibbleSum]
    omega

theorem checksum_bound (message : Array U8 16#usize)
    (lengths : Array U8 35#usize) (checksum : U16) (i : Usize)
    (h : LengthsInv message lengths checksum i) : checksum.val ≤ 480 := by
  obtain ⟨hi, hs, _⟩ := h
  omega

/-- The complement checksum and the ordinary sum add to 15 per digit. -/
theorem checksum_symmetry (digits : List Nat) (seed : Nat)
    (h : ∀ d ∈ digits, d ≤ 15) :
    digits.foldl (fun s d => s+15-d) seed + digits.sum = seed + 15*digits.length := by
  induction digits generalizing seed with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht : ∀ x ∈ ds, x ≤ 15 := by
      intro x hx
      exact h x (by simp [hx])
    simp only [List.foldl_cons, List.sum_cons, List.length_cons]
    have hi := ih (seed+15-d) ht
    omega

/-- The implementation stores the high, middle, and low hexadecimal checksum digits. -/
theorem checksum_base2b (checksum : Nat) (h : checksum ≤ 480) :
    Slh.Spec.base2b (Slh.Spec.toByte (checksum*16) 2) 4 3 =
      [checksum / 256, checksum / 16 % 16, checksum % 16] := by
  norm_num [Slh.Spec.base2b, Slh.Spec.toByte, Slh.Spec.toInt,
    Slh.Sha256.be, Slh.Sha256.integer, List.range_succ]
  omega

/-- Appending a byte extends the actual big-endian fold by that byte. -/
theorem integer_snoc (xs : List UInt8) (byte : UInt8) :
    Slh.Sha256.integer (xs ++ [byte]) = Slh.Sha256.integer xs * 256 + byte.toNat := by
  simp [Slh.Sha256.integer, List.foldl_append]

/-- A byte below the divisor cannot affect an earlier complete byte-width digit. -/
theorem div_snoc_byte (a b e : Nat) (hb : b < 256) :
    (a*256+b) / 2^(e+8) = a / 2^e := by
  rw [Nat.pow_add]
  norm_num
  rw [Nat.mul_comm (2^e) 256, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

/-- The two nibbles per byte are exactly the even-width FIPS base2b expansion. -/
theorem base2b_snoc (xs : List UInt8) (byte : UInt8) :
    Slh.Spec.base2b (xs ++ [byte]) 4 (2*(xs.length+1)) =
      Slh.Spec.base2b xs 4 (2*xs.length) ++ [byte.toNat / 16, byte.toNat % 16] := by
  unfold Slh.Spec.base2b
  simp only [List.length_append, List.length_singleton]
  rw [show 2*(xs.length+1) = 2*xs.length+2 by omega, List.range_add, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    have he : 8*(xs.length+1)-4*(i+1) = (8*xs.length-4*(i+1))+8 := by omega
    simp only [Slh.Spec.toInt, integer_snoc, he]
    rw [div_snoc_byte _ _ _ byte.toNat_lt_size]
  · simp only [List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, Nat.add_zero]
    have he0 : 8*(xs.length+1)-4*(2*xs.length+1) = 4 := by omega
    have he1 : 8*(xs.length+1)-4*(2*xs.length+1+1) = 0 := by omega
    rw [he0, he1]
    norm_num [Slh.Spec.toInt, integer_snoc]
    have hb : byte.toNat < 256 := byte.toNat_lt_size
    omega


theorem base2b_even (xs : List UInt8) :
    Slh.Spec.base2b xs 4 (2*xs.length) =
      xs.flatMap (fun byte => [byte.toNat / 16, byte.toNat % 16]) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => simp [Slh.Spec.base2b]
  | cons byte ys ih =>
    simp only [List.reverse_cons]
    simpa only [List.length_append, List.length_singleton, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ih] using base2b_snoc ys.reverse byte

theorem message_base2b (message : Array U8 16#usize) :
    Slh.Spec.base2b (Slh.bytes message.val) 4 32 =
      message.val.flatMap (fun byte => [byte.val / 16, byte.val % 16]) := by
  have hlen : message.val.length = 16 := by scalar_tac
  have h := base2b_even (Slh.bytes message.val)
  simp only [Slh.bytes, List.length_map, hlen, List.flatMap_map] at h
  exact h

theorem nibbleSum_sum (message : Array U8 16#usize) (i : Nat) (hi : i ≤ 16) :
    nibbleSum message i =
      ((message.val.take i).flatMap (fun byte => [byte.val / 16, byte.val % 16])).sum := by
  induction i with
  | zero => simp [nibbleSum]
  | succ i ih =>
    have hb : i < message.val.length := by scalar_tac
    rw [List.take_succ_eq_append_getElem hb, List.flatMap_append, List.sum_append,
      ← ih (by omega)]
    simp [nibbleSum, _root_.getElem!_pos message.val i hb, Nat.add_assoc]

theorem message_checksum (message : Array U8 16#usize) :
    (Slh.Spec.base2b (Slh.bytes message.val) 4 32).foldl (fun s d => s+15-d) 0 =
      480 - nibbleSum message 16 := by
  have hlen : message.val.length = 16 := by scalar_tac
  have hs : (Slh.Spec.base2b (Slh.bytes message.val) 4 32).sum = nibbleSum message 16 := by
    rw [message_base2b, nibbleSum_sum message 16 (by omega)]
    rw [List.take_of_length_le (show message.val.length ≤ 16 by omega)]
  have hb : ∀ d ∈ Slh.Spec.base2b (Slh.bytes message.val) 4 32, d ≤ 15 := by
    intro d hd
    simp only [Slh.Spec.base2b, List.mem_map] at hd
    obtain ⟨i,_,rfl⟩ := hd
    omega
  have hc := checksum_symmetry (Slh.Spec.base2b (Slh.bytes message.val) 4 32) 0 hb
  have hdigitslen : (Slh.Spec.base2b (Slh.bytes message.val) 4 32).length = 32 := by
    simp [Slh.Spec.base2b]
  rw [hs, hdigitslen] at hc
  omega

theorem pair_getElem (xs : List U8) (k : Nat) (hk : k < xs.length) :
    (xs.flatMap (fun byte => [byte.val / 16, byte.val % 16]))[2*k]! = xs[k]!.val / 16 ∧
    (xs.flatMap (fun byte => [byte.val / 16, byte.val % 16]))[2*k+1]! = xs[k]!.val % 16 := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons byte xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ht := ih k (by simpa using hk)
      simpa [List.flatMap_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm] using ht


theorem lengths_list_content (message : Array U8 16#usize) (out : Array U8 35#usize)
    (c0 c1 c2 : Nat)
    (hp : ∀ k < 16,
      out.val[2*k]!.val = message.val[k]!.val / 16 ∧
      out.val[2*k+1]!.val = message.val[k]!.val % 16)
    (hc0 : out.val[32]!.val = c0) (hc1 : out.val[33]!.val = c1)
    (hc2 : out.val[34]!.val = c2) :
    out.val.map (fun x => x.val) =
      message.val.flatMap (fun byte => [byte.val/16, byte.val%16]) ++ [c0,c1,c2] := by
  have hm : message.val.length = 16 := by scalar_tac
  have ho : out.val.length = 35 := by scalar_tac
  have hd : (message.val.flatMap (fun byte => [byte.val/16, byte.val%16])).length = 32 := by
    rw [← message_base2b]
    simp [Slh.Spec.base2b]
  apply List.ext_getElem
  · simp [ho, hd]
  · intro n hn hn'
    have hn35 : n < 35 := by simpa [ho] using hn
    have hnout : n < out.val.length := by omega
    rw [List.getElem_map]
    rw [← _root_.getElem!_pos out.val n hnout]
    by_cases hmsg : n < 32
    · have hds : n < (message.val.flatMap (fun byte => [byte.val/16,byte.val%16])).length := by omega
      rw [List.getElem_append_left hds,
        ← _root_.getElem!_pos (message.val.flatMap (fun byte => [byte.val/16,byte.val%16])) n hds]
      have hk : n/2 < 16 := by omega
      have hkp := hp (n/2) hk
      have hpair := pair_getElem message.val (n/2) (by omega)
      by_cases he : n%2 = 0
      · have heq : n = 2*(n/2) := by omega
        simpa only [← heq] using hkp.1.trans hpair.1.symm
      · have heq : n = 2*(n/2)+1 := by omega
        simpa only [← heq] using hkp.2.trans hpair.2.symm
    · have hcases : n=32 ∨ n=33 ∨ n=34 := by omega
      rcases hcases with rfl | rfl | rfl
      · simpa [List.getElem_append, hd] using hc0
      · simpa [List.getElem_append, hd] using hc1
      · simpa [List.getElem_append, hd] using hc2


/-- Exact one-iteration writes and arithmetic, before packaging the prefix invariant. -/
theorem lengths_body_content (message : Array U8 16#usize)
    (lengths : Array U8 35#usize) (checksum : U16) (i : Usize)
    (hi : i.val < 16) (hc : checksum.val ≤ 480) :
    basalt_slh.wots_lengths_loop.body message lengths checksum i ⦃ r =>
      match r with
      | .done _ => False
      | .cont (out,cs,next) =>
        next.val = i.val+1 ∧
        cs.val + message.val[i.val]!.val / 16 + message.val[i.val]!.val % 16 = checksum.val+30 ∧
        out.val[2*i.val]!.val = message.val[i.val]!.val / 16 ∧
        out.val[2*i.val+1]!.val = message.val[i.val]!.val % 16 ∧
        ∀ k, k ≠ 2*i.val → k ≠ 2*i.val+1 → out.val[k]! = lengths.val[k]! ⦄ := by
  unfold basalt_slh.wots_lengths_loop.body
  have h : i < 16#usize := by scalar_tac
  simp only [h, ite_true]
  step as ⟨byte,hbyte⟩
  step with Slh.Digits.nibbles_spec as ⟨high,low,hh,hl⟩
  step as ⟨offset,hoff⟩
  step as ⟨ls1,hls1⟩
  step as ⟨offset1,hoff1⟩
  step as ⟨ls2,hls2⟩
  step as ⟨high16,hh16⟩
  step as ⟨diff,hdiff,hsub⟩
  step as ⟨low16,hl16⟩
  step as ⟨diff2,hdiff2,hsub2⟩
  step as ⟨cs1,hcs1⟩
  step as ⟨next,hnext⟩
  have him : i.val < message.val.length := by scalar_tac
  have hm : message.val[i.val]! = message.val[i.val] := _root_.getElem!_pos message.val i.val him
  have hb : byte.val < 256 := byte.hmax
  have hlshi : 2*i.val < lengths.length := by scalar_tac
  have hlslo : 2*i.val+1 < lengths.length := by scalar_tac
  have hneq : offset1.val ≠ 2*i.val := by omega
  have hoff1' : offset1.val = 2*i.val+1 := by omega
  refine ⟨hnext, ?_, ?_, ?_, ?_⟩
  · simp only [hh16, hl16, U8.cast_U16_val_eq] at hdiff hdiff2 hsub hsub2
    rw [hbyte] at hh hl hb
    rw [hm]
    omega
  · rw [hls2, hls1, ← Array.getElem!_Nat_eq,
      Array.getElem!_Nat_set_ne _ _ _ _ hneq,
      Array.getElem!_Nat_set_eq _ _ _ _ ⟨hoff,hlshi⟩]
    rw [hm, ← hbyte]
    exact hh
  · rw [hls2, ← Array.getElem!_Nat_eq,
      Array.getElem!_Nat_set_eq ls1 offset1 (2*i.val+1) low ⟨hoff1',by scalar_tac⟩]
    rw [hm, ← hbyte]
    exact hl
  · intro k hk hk1
    rw [hls2, hls1, ← Array.getElem!_Nat_eq,
      Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
      Array.getElem!_Nat_set_ne _ _ _ _ (by omega), Array.getElem!_Nat_eq]


set_option maxHeartbeats 1000000 in
theorem lengths_loop_content (message : Array U8 16#usize)
    (lengths : Array U8 35#usize) (checksum : U16) (i : Usize)
    (hinv : LengthsInv message lengths checksum i) :
    basalt_slh.wots_lengths_loop message lengths checksum i ⦃ r =>
      r.2.val + nibbleSum message 16 = 480 ∧
      ∀ k < 16,
        r.1.val[2*k]!.val = message.val[k]!.val / 16 ∧
        r.1.val[2*k+1]!.val = message.val[k]!.val % 16 ⦄ := by
  unfold basalt_slh.wots_lengths_loop
  apply loop.spec_decr_nat (fun p : Array U8 35#usize × U16 × Usize => 16-p.2.2.val)
    (fun p => LengthsInv message p.1 p.2.1 p.2.2)
    (fun r : Array U8 35#usize × U16 => r.2.val + nibbleSum message 16 = 480 ∧
      ∀ k < 16,
        r.1.val[2*k]!.val = message.val[k]!.val / 16 ∧
        r.1.val[2*k+1]!.val = message.val[k]!.val % 16) _ _ ?_ hinv
  rintro ⟨ls,cs,j⟩ hj
  change LengthsInv message ls cs j at hj
  by_cases hjlt : j.val < 16
  · apply WP.spec_mono (lengths_body_content message ls cs j hjlt
      (checksum_bound message ls cs j hj))
    intro r hr
    cases r with
    | done p => exact False.elim hr
    | cont p =>
      obtain ⟨out,cs',next⟩ := p
      obtain ⟨hn,hcs,hh,hl,hpres⟩ := hr
      obtain ⟨hjbound,hjcs,hjprefix⟩ := hj
      refine ⟨?_, ?_⟩
      · refine ⟨by dsimp only; omega, ?_, ?_⟩
        · dsimp only
          rw [hn, nibbleSum]
          omega
        · intro k hk
          dsimp only at hk ⊢
          by_cases he : k = j.val
          · subst k
            exact ⟨hh,hl⟩
          · have hk' : k < j.val := by omega
            obtain ⟨hp0,hp1⟩ := hjprefix k hk'
            rw [hpres (2*k) (by omega) (by omega),
              hpres (2*k+1) (by omega) (by omega)]
            exact ⟨hp0,hp1⟩
      · dsimp only
        omega
  · unfold basalt_slh.wots_lengths_loop.body
    have htest : ¬ j < 16#usize := by scalar_tac
    have hj16 : j.val = 16 := by obtain ⟨h,_,_⟩ := hj; omega
    simp only [htest, ite_false, spec_ok]
    obtain ⟨_,hs,hp⟩ := hj
    simpa only [hj16] using And.intro hs hp


theorem wots_lengths_content (message : Array U8 16#usize) :
    basalt_slh.wots_lengths message ⦃ r =>
      (∀ k < 16,
        r.val[2*k]!.val = message.val[k]!.val / 16 ∧
        r.val[2*k+1]!.val = message.val[k]!.val % 16) ∧
      r.val[32]!.val = (480-nibbleSum message 16) / 256 ∧
      r.val[33]!.val = (480-nibbleSum message 16) / 16 % 16 ∧
      r.val[34]!.val = (480-nibbleSum message 16) % 16 ⦄ := by
  unfold basalt_slh.wots_lengths
  have hinit : LengthsInv message (Array.repeat 35#usize 0#u8) 0#u16 0#usize := by
    simp [LengthsInv, nibbleSum]
  step with lengths_loop_content message (Array.repeat 35#usize 0#u8) 0#u16 0#usize hinit
    as ⟨lengths, checksum, hcs, hp⟩
  have hc : checksum.val ≤ 480 := by omega
  step as ⟨shifted,hshifted⟩
  step as ⟨top,htop⟩
  step as ⟨ls2,hls2⟩
  step as ⟨lastByte,hlastByte⟩
  step with Slh.Digits.nibbles_spec as ⟨middle,low,hmiddle,hlow⟩
  step as ⟨ls3,hls3⟩
  step as ⟨out,hout⟩
  have heq : checksum.val = 480-nibbleSum message 16 := by omega
  have hshift : shifted.val = checksum.val/256 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshifted
  have htopval : top.val = checksum.val/256 := by
    rw [htop, UScalar.cast_val_eq]
    change shifted.val % 256 = checksum.val/256
    rw [hshift]
    omega
  have hbyteval : lastByte.val = checksum.val%256 := by
    rw [hlastByte, UScalar.cast_val_eq]
    rfl
  have hmval : middle.val = checksum.val/16%16 := by
    rw [hmiddle,hbyteval]
    omega
  have hlval : low.val = checksum.val%16 := by
    rw [hlow,hbyteval]
    omega
  constructor
  · intro k hk
    obtain ⟨hp0,hp1⟩ := hp k hk
    constructor
    · rw [hout,hls3,hls2, ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac), Array.getElem!_Nat_eq]
      exact hp0
    · rw [hout,hls3,hls2, ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac), Array.getElem!_Nat_eq]
      exact hp1
  · refine ⟨?_,?_,?_⟩
    · rw [hout,hls3,hls2, ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨by scalar_tac,by scalar_tac⟩]
      simpa only [heq] using htopval
    · rw [hout,hls3, ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac),
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨by scalar_tac,by scalar_tac⟩]
      simpa only [heq] using hmval
    · rw [hout, ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨by scalar_tac,by scalar_tac⟩]
      simpa only [heq] using hlval

/-- The actual extracted routine produces the 32 message digits and 3 checksum digits of FIPS 205. -/
theorem wots_lengths_base2b (message : Array U8 16#usize) :
    basalt_slh.wots_lengths message ⦃ out =>
      let digits := Slh.Spec.base2b (Slh.bytes message.val) 4 32
      let checksum := digits.foldl (fun s d => s+15-d) 0
      out.val.map (fun x => x.val) = digits ++
        Slh.Spec.base2b (Slh.Spec.toByte (checksum*16) 2) 4 3 ⦄ := by
  apply WP.spec_mono (wots_lengths_content message)
  intro out hout
  obtain ⟨hp,h0,h1,h2⟩ := hout
  dsimp only
  rw [message_checksum, checksum_base2b _ (by omega), message_base2b]
  exact lengths_list_content message out _ _ _ hp h0 h1 h2
