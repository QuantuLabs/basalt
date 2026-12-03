import Slh.Assembly
import Slh.Whole

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result basalt_slh
namespace Slh.Correctness

section
variable [h : HashModel]
/-- The witness contains the head and the exact groups from successful receipt writes. -/
theorem receipt_sound {state : Slice U8} {key b : Array U8 32#usize}
    (reachable : Receipt.Reachable state) (accepts : receipt.proves state key b = .ok true) :
    ∃ (ctx msg head : Slice U8) (groups : List (Slice U8)) (sig : Array U8 7856#usize)
      (initial started : Slice U8),
      receipt.binding ctx msg = .ok (some b) ∧
      receipt.start initial key ctx msg head = .ok (.Ok (), started) ∧
      Receipt.History.Steps started groups state ∧
      sig.val = head.val ++ Cuts.chunkBytes groups ∧
      Spec.slhVerify h.sha256 (Slh.bytes key.val) (Slh.bytes ctx.val) (Slh.bytes msg.val)
        (Slh.bytes sig.val) = true := by
  obtain ⟨ctx, msg, head, groups, sig, initial, started, hb, hi, steps, hsBytes, accepted⟩ :=
    Assembly.reachable_verifies reachable accepts
  rw [Whole.verify_eq_spec] at accepted
  exact ⟨ctx, msg, head, groups, sig, initial, started, hb, hi, steps, hsBytes,
    Result.ok_injective accepted⟩

/-- Every partition of a valid signature produces a matching terminal receipt by actual byte writes. -/
theorem receipt_complete (initial : Slice U8) (key : Array U8 32#usize)
    (ctx msg head tail : Slice U8) (sig : Array U8 7856#usize) (groups : List Cuts.Packet)
    (hi : initial.length = 93) (hh : head.val = sig.val.take 2928)
    (ht : tail.val = sig.val.drop 2928) (hv : ∀ g ∈ groups, Cuts.Packet.Valid g)
    (hg : tail.val = Cuts.chunkBytes (Cuts.packetChunks groups)) (hn : (Cuts.packetChunks groups).length = 7)
    (valid : Spec.slhVerify h.sha256 (Slh.bytes key.val) (Slh.bytes ctx.val)
      (Slh.bytes msg.val) (Slh.bytes sig.val) = true) :
    ∃ (b : Array U8 32#usize) (started final : Slice U8),
      receipt.binding ctx msg = .ok (some b) ∧
      receipt.start initial key ctx msg head = .ok (.Ok (), started) ∧
      Receipt.History.Steps started (groups.map Prod.fst) final ∧
      final.val[0]! = 8#u8 ∧ Receipt.Reachable final ∧ receipt.proves final key b = .ok true := by
  apply Assembly.verify_reaches_receipt initial key ctx msg head tail sig groups hi hh ht hv hg hn
  rw [Whole.verify_eq_spec, valid]

end
end Slh.Correctness
