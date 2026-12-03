module
public import BasaltSlh.Types
@[expose] public section

open Aeneas Aeneas.Std

/-- Interpretation of the verifier's single external operation. -/
class Slh.HashModel where
  sha256 : List UInt8 → Vector UInt8 32

def Slh.bytes (xs : List U8) : List UInt8 := xs.map fun b => UInt8.ofBitVec b.bv

namespace basalt_slh.hash

set_option linter.concreteInstances false in
def sha256 [h : Slh.HashModel] (input : Slice U8) : Result (Array U8 32#usize) :=
  let digest := h.sha256 (Slh.bytes input.val)
  .ok (Array.from (digest.toList.map fun b => (⟨b.toBitVec⟩ : U8)) (by simp))

end basalt_slh.hash
