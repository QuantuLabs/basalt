/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Aeneas

/-! # Standard library calls used by the instruction entry

The rent helper keeps the successful variant of a Rust result. The close discriminator compares
a slice with a fixed array using the library's shared array conversion and array equality.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace basalt

/-- Rust `Result::ok` keeps a successful payload and discards an error. -/
def core.result.Result.ok {T E : Type} : Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok value => .ok (some value)
  | .Err _ => .ok none

/-- Rust slice-to-array equality compares the arrays only when the slice has the exact length. -/
def Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type} {N : Usize}
    (cmp : Aeneas.Std.core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool := do
  let converted ← Aeneas.Std.core.array.TryFromSharedArraySlice.try_from N s
  match converted with
  | .Ok b => Aeneas.Std.core.array.equality.PartialEqArray.eq cmp b a
  | .Err _ => .ok false

end basalt
