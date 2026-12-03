/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Sum.Basic

/-!
# Sum equality decisions from component decisions

The derived core sum instance transports a positive component equality. When equal quotient
values have distinct representatives, this transport prevents kernel reduction of the
decision. The named decision below preserves the component Boolean through an equivalence
of propositions. It introduces no global replacement instance.
-/

@[expose] public section

namespace Sum

variable {α β : Type*}

/-- Decide sum equality without eliminating the proof of component equality. -/
def decidableEq [DecidableEq α] [DecidableEq β] : DecidableEq (α ⊕ β)
  | .inl a, .inl b => decidable_of_iff (a = b) ⟨congrArg inl, inl.inj⟩
  | .inr a, .inr b => decidable_of_iff (a = b) ⟨congrArg inr, inr.inj⟩
  | .inl _, .inr _ => .isFalse inl_ne_inr
  | .inr _, .inl _ => .isFalse inr_ne_inl

end Sum
