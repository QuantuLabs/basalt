/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellWire

/-! # Empty-plan core claim example

Checks that the extracted core claim decision refuses an extended vault whose payment-plan head
is zero.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell


/-- Concrete allocated, funded, current-nonce input with an empty plan is declined. -/
theorem claim_empty_plan_value :
    basalt_core.claim ⟨20#u64, 5#u64, true, Basalt.zeroHead, 90#u64⟩
      ⟨3#u64, 5#u64, 40#u64, 17#u64⟩ Basalt.zeroHead 10#u64 Basalt.zeroHead =
        .ok (.Err Refusal.Plan) :=
  claim_empty_plan_refused _ _ _ _ _ rfl

end Basalt.Shell
