/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryLedger

/-! # Effective rent floor of the extracted entry point

The checked product guards the SDK call. Failed reads and refused minimums return zero.
-/

open Aeneas Aeneas.Std Result WP Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat}

/-- The extracted rent filter accepts exactly the products that fit in a u64. -/
private theorem rent_filter_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (len : Usize) (rate : U64)
    (bound : 128 + len.val ≤ U64.max) :
    entry.rent_floor.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Clause0_RentBool.call_once
      (runtime w o slot first) (len, l) rate =
      .ok (decide ((128 + len.val) * rate.val ≤ U64.max)) := by
  have castval : (UScalar.cast .U64 len).val = len.val := by simp
  have hs : 128#u64 + UScalar.cast .U64 len ⦃ r => r.val = 128 + len.val ⦄ := by
    apply spec_mono (U64.add_spec (by simpa [castval] using bound))
    intro r hr
    simpa [castval] using hr
  obtain ⟨sum, hsum, sumval⟩ := Basalt.returns_of_spec hs
  have mulspec := U64.checked_mul_bv_spec sum rate
  unfold entry.rent_floor.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Clause0_RentBool.call_once
  simp only [lift, bind_ok, runtime, core.option.Option.is_some]
  change Aeneas.Std.bind (128#u64 + UScalar.cast .U64 len)
    (fun s => ok (U64.checked_mul s rate).isSome) = _
  rw [hsum, bind_ok]
  cases hm : U64.checked_mul sum rate with
  | none =>
    simp only [hm, sumval] at mulspec
    have hn : ¬ (128 + len.val) * rate.val ≤ U64.max := by omega
    simp [hn]
  | some value =>
    simp only [hm, sumval] at mulspec
    simp [mulspec.1]

/-- For a representable length with 128 + length ≤ U64.max, the extracted helper returns the
effective floor at that length. -/
theorem rent_floor_result (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (len : Usize)
    (bound : 128 + len.val ≤ U64.max) :
    entry.rent_floor (runtime w o slot first) l len = .ok (w.rent len.val) := by
  unfold entry.rent_floor
  cases hr : w.rentRate with
  | none =>
    simp [runtime, hr, basalt.core.result.Result.ok, basalt.core.option.Option.filter,
      basalt.core.option.Option.and_then, core.option.Option.unwrap_or, World.rent]
  | some rate =>
    have read : (runtime w o slot first).rent l = ok (.Ok rate) := by
      simp [runtime, hr]
    simp only [read, bind_ok, basalt.core.result.Result.ok, basalt.core.option.Option.filter]
    rw [rent_filter_result w o slot first l len rate bound]
    by_cases hp : (128 + len.val) * rate.val ≤ U64.max
    · cases hm : w.minimum len.val <;>
        simp [hp, basalt.core.option.Option.and_then,
          entry.rent_floor.closure_1.Insts.CoreOpsFunctionFnOnceTupleClause0_RentOptionU64.call_once,
          runtime, basalt.core.result.Result.ok, core.option.Option.unwrap_or,
          World.rent, hr, hm]
    · simp [hp, basalt.core.option.Option.and_then, core.option.Option.unwrap_or,
        World.rent, hr]

/-- A failed rent read gives a zero floor. -/
theorem rent_read_failure (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (len : Usize)
    (hr : w.rentRate = none) :
    entry.rent_floor (runtime w o slot first) l len = .ok 0#u64 := by
  simp [entry.rent_floor, runtime, hr, basalt.core.result.Result.ok,
    basalt.core.option.Option.filter, basalt.core.option.Option.and_then,
    core.option.Option.unwrap_or]

/-- For an available rate and 128 + length ≤ U64.max, the floor is zero when (128 + length) times
that rate exceeds U64.max. -/
theorem rent_product_overflow (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (len : Usize) (rate : U64)
    (bound : 128 + len.val ≤ U64.max) (hr : w.rentRate = some rate)
    (hp : U64.max < (128 + len.val) * rate.val) :
    entry.rent_floor (runtime w o slot first) l len = .ok 0#u64 := by
  rw [rent_floor_result w o slot first l len bound]
  simp [World.rent, hr, Nat.not_le.mpr hp]

/-- For an available rate and 128 + length ≤ U64.max, an unavailable SDK minimum gives a zero floor.
-/
theorem rent_minimum_failure (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (len : Usize) (rate : U64)
    (bound : 128 + len.val ≤ U64.max) (hr : w.rentRate = some rate)
    (hm : w.minimum len.val = none) :
    entry.rent_floor (runtime w o slot first) l len = .ok 0#u64 := by
  rw [rent_floor_result w o slot first l len bound]
  simp [World.rent, hr, hm]

/-- When 128 + length ≤ U64.max, the rate is available and its product with 128 + length fits a u64,
the helper returns the available SDK minimum. -/
theorem rent_floor_success (w : World n) {c : Callee n} (o : Oracle w c)
    (slot : U64) (first : Option (Fin n)) (l : Ledger n) (len : Usize)
    (rate floor : U64) (bound : 128 + len.val ≤ U64.max)
    (hr : w.rentRate = some rate) (hp : (128 + len.val) * rate.val ≤ U64.max)
    (hm : w.minimum len.val = some floor) :
    entry.rent_floor (runtime w o slot first) l len = .ok floor := by
  rw [rent_floor_result w o slot first l len bound]
  simp [World.rent, hr, hp, hm]

end Basalt.EntryLedger
