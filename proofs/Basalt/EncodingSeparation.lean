import Basalt.EncodingLayout
open Aeneas Aeneas.Std Result
namespace Basalt
/-- Rust `WITHDRAW_TAG` and `PLAN_TAG` differ for every pair of suffixes. The comparison precedes
hashing. -/
theorem withdraw_plan_tag_separation (xs ys : List U8) :
    basalt_core.WITHDRAW_TAG.val ++ xs ≠ basalt_core.PLAN_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.WITHDRAW_TAG, basalt_core.PLAN_TAG] at he

/-- Rust `WITHDRAW_TAG` and `PAY_TAG` differ for every pair of suffixes. The comparison precedes
hashing. -/
theorem withdraw_pay_tag_separation (xs ys : List U8) :
    basalt_core.WITHDRAW_TAG.val ++ xs ≠ basalt_core.PAY_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.WITHDRAW_TAG, basalt_core.PAY_TAG] at he

/-- Rust `WITHDRAW_TAG` and `EXECUTE_TAG` differ for every pair of suffixes. The comparison
precedes hashing. -/
theorem withdraw_execute_tag_separation (xs ys : List U8) :
    basalt_core.WITHDRAW_TAG.val ++ xs ≠ basalt_core.EXECUTE_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.WITHDRAW_TAG, basalt_core.EXECUTE_TAG] at he

/-- Rust `PLAN_TAG` and `PAY_TAG` differ for every pair of suffixes. The comparison precedes
hashing. -/
theorem plan_pay_tag_separation (xs ys : List U8) :
    basalt_core.PLAN_TAG.val ++ xs ≠ basalt_core.PAY_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[8]?) h
  simp [basalt_core.PLAN_TAG, basalt_core.PAY_TAG] at he

/-- Rust `PLAN_TAG` and `EXECUTE_TAG` differ for every pair of suffixes. The comparison precedes
hashing. -/
theorem plan_execute_tag_separation (xs ys : List U8) :
    basalt_core.PLAN_TAG.val ++ xs ≠ basalt_core.EXECUTE_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.PLAN_TAG, basalt_core.EXECUTE_TAG] at he

/-- Rust `PAY_TAG` and `EXECUTE_TAG` differ for every pair of suffixes. The comparison precedes
hashing. -/
theorem pay_execute_tag_separation (xs ys : List U8) :
    basalt_core.PAY_TAG.val ++ xs ≠ basalt_core.EXECUTE_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.PAY_TAG, basalt_core.EXECUTE_TAG] at he

/-- Rust `execute_header` — no appended CPI bytes can form a `withdraw_message` preimage. The
comparison precedes hashing. -/
theorem execute_suffix_ne_withdraw_message (s t : basalt_core.Scope) (n e nn ee : U64)
    (target : Std.Array U8 32#usize) (count : U8) (r : Std.Array U8 32#usize) (a : U64)
    (header : Std.Array U8 193#usize) (out : Std.Array U8 201#usize) (suffix : List U8)
    (hx : basalt_core.execute_header s nn ee target count = ok header)
    (hy : basalt_core.withdraw_message t r a n e = ok out) : header.val ++ suffix ≠ out.val := by
  have bx := execute_header_bytes s nn ee target count
  have byy := withdraw_message_bytes t r a n e
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  rw [bx, byy]
  simp only [List.append_assoc]
  exact Ne.symm (withdraw_execute_tag_separation _ _)

/-- Rust `execute_header` — no appended CPI bytes can form a `plan_message` preimage. The
comparison precedes hashing. -/
theorem execute_suffix_ne_plan_message (s t : basalt_core.Scope) (n e nn ee : U64)
    (target : Std.Array U8 32#usize) (count : U8) (head : Std.Array U8 32#usize)
    (header : Std.Array U8 193#usize) (out : Std.Array U8 189#usize) (suffix : List U8)
    (hx : basalt_core.execute_header s nn ee target count = ok header)
    (hy : basalt_core.plan_message t n e head = ok out) : header.val ++ suffix ≠ out.val := by
  have bx := execute_header_bytes s nn ee target count
  have byy := plan_message_bytes t n e head
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  rw [bx, byy]
  simp only [List.append_assoc]
  exact Ne.symm (plan_execute_tag_separation _ _)

/-- Rust `execute_header` — no appended CPI bytes can form a `pay_message` preimage. The comparison
precedes hashing. -/
theorem execute_suffix_ne_pay_message (s t : basalt_core.Scope) (n e nn ee : U64)
    (target : Std.Array U8 32#usize) (count : U8) (r next : Std.Array U8 32#usize) (a : U64)
    (header : Std.Array U8 193#usize) (out : Std.Array U8 228#usize) (suffix : List U8)
    (hx : basalt_core.execute_header s nn ee target count = ok header)
    (hy : basalt_core.pay_message t r a n e next = ok out) : header.val ++ suffix ≠ out.val := by
  have bx := execute_header_bytes s nn ee target count
  have byy := pay_message_bytes t r a n e next
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  rw [bx, byy]
  simp only [List.append_assoc]
  exact Ne.symm (pay_execute_tag_separation _ _)

/-- Rust `WITHDRAW_TAG` and `PLAN_TAG` differ with empty suffixes. The comparison precedes hashing. -/
theorem withdraw_plan_tag_separation_witness :
    basalt_core.WITHDRAW_TAG.val ≠ basalt_core.PLAN_TAG.val := by
  simpa using withdraw_plan_tag_separation [] []

/-- Rust `WITHDRAW_TAG` and `PAY_TAG` differ with empty suffixes. The comparison precedes hashing. -/
theorem withdraw_pay_tag_separation_witness :
    basalt_core.WITHDRAW_TAG.val ≠ basalt_core.PAY_TAG.val := by
  simpa using withdraw_pay_tag_separation [] []

/-- Rust `WITHDRAW_TAG` and `EXECUTE_TAG` differ with empty suffixes. The comparison precedes
hashing. -/
theorem withdraw_execute_tag_separation_witness :
    basalt_core.WITHDRAW_TAG.val ≠ basalt_core.EXECUTE_TAG.val := by
  simpa using withdraw_execute_tag_separation [] []

/-- Rust `PLAN_TAG` and `PAY_TAG` differ with empty suffixes. The comparison precedes hashing. -/
theorem plan_pay_tag_separation_witness :
    basalt_core.PLAN_TAG.val ≠ basalt_core.PAY_TAG.val := by
  simpa using plan_pay_tag_separation [] []

/-- Rust `PLAN_TAG` and `EXECUTE_TAG` differ with empty suffixes. The comparison precedes hashing. -/
theorem plan_execute_tag_separation_witness :
    basalt_core.PLAN_TAG.val ≠ basalt_core.EXECUTE_TAG.val := by
  simpa using plan_execute_tag_separation [] []

/-- Rust `PAY_TAG` and `EXECUTE_TAG` differ with empty suffixes. The comparison precedes hashing. -/
theorem pay_execute_tag_separation_witness :
    basalt_core.PAY_TAG.val ≠ basalt_core.EXECUTE_TAG.val := by
  simpa using pay_execute_tag_separation [] []

/-- Rust `execute_header` with 8 suffix bytes differs from this `withdraw_message`. The comparison
precedes hashing. -/
theorem execute_suffix_ne_withdraw_message_witness :
    ∃ (header : Std.Array U8 193#usize) (out : Std.Array U8 201#usize),
      basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.withdraw_message encodingScope encodingZero 0#u64 0#u64 0#u64 = ok out ∧
      header.val ++ List.replicate 8 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := withdraw_message_total encodingScope encodingZero 0#u64 0#u64 0#u64
  exact ⟨header, out, hh, ho, execute_suffix_ne_withdraw_message
    encodingScope encodingScope 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero 0#u64 header out _ hh ho⟩

/-- Rust `execute_header` with 0 suffix bytes differs from this `plan_message`. The comparison
precedes hashing. -/
theorem execute_suffix_ne_plan_message_witness :
    ∃ (header : Std.Array U8 193#usize) (out : Std.Array U8 189#usize),
      basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.plan_message encodingScope 0#u64 0#u64 encodingZero = ok out ∧
      header.val ++ List.replicate 0 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := plan_message_total encodingScope 0#u64 0#u64 encodingZero
  exact ⟨header, out, hh, ho, execute_suffix_ne_plan_message
    encodingScope encodingScope 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero header out _ hh ho⟩

/-- Rust `execute_header` with 35 suffix bytes differs from this `pay_message`. The comparison
precedes hashing. -/
theorem execute_suffix_ne_pay_message_witness :
    ∃ (header : Std.Array U8 193#usize) (out : Std.Array U8 228#usize),
      basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok out ∧
      header.val ++ List.replicate 35 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  exact ⟨header, out, hh, ho, execute_suffix_ne_pay_message
    encodingScope encodingScope 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero encodingZero 0#u64 header out _ hh ho⟩

/-- Rust `withdraw_message`, `plan_message` and `pay_message` also have pairwise
distinct output lengths. This comparison concerns bytes before hashing. -/
theorem fixed_messages_distinct (w : Std.Array U8 201#usize) (p : Std.Array U8 189#usize)
    (link : Std.Array U8 228#usize) :
    w.val ≠ p.val ∧ w.val ≠ link.val ∧ p.val ≠ link.val := by
  refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> have lengths := congrArg List.length eq <;> simp at lengths

/-- Concrete Rust `withdraw_message`, `plan_message` and `pay_message` outputs
have different lengths on the same scope. The digest is computed externally. -/
theorem fixed_messages_distinct_witness :
    ∃ w p link,
      basalt_core.withdraw_message encodingScope encodingZero 0#u64 0#u64 0#u64 = ok w ∧
      basalt_core.plan_message encodingScope 0#u64 0#u64 encodingZero = ok p ∧
      basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok link ∧
      w.val ≠ p.val ∧ w.val ≠ link.val ∧ p.val ≠ link.val := by
  obtain ⟨w, hw⟩ := withdraw_message_total encodingScope encodingZero 0#u64 0#u64 0#u64
  obtain ⟨p, hp⟩ := plan_message_total encodingScope 0#u64 0#u64 encodingZero
  obtain ⟨link, hl⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  exact ⟨w, p, link, hw, hp, hl, fixed_messages_distinct w p link⟩

end Basalt
