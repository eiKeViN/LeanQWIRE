/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.ZXBoundary

/-! The source abstract presentation and concrete ZX model are not silently identified. -/

namespace TensorLean.Tests.Examples.ZXBoundary

open TensorLean TensorLean.Examples.AbstractZX

/-- The unrestricted source theory is vacuous on the actual two-value Boolean support. -/
example {n m : ℕ} (t s : Diagram n m) :
    Theory.Equivalent (⟨[false, true]⟩ : Domain Bool) signature t s := by
  exact equivalent_of_two_supported _ false true
    (by simp [Domain.Supported]) (by simp [Domain.Supported]) (by decide) t s

example {R : Type*} [CommSemiring R]
    (model : Theory.Model (⟨[false, true]⟩ : Domain Bool) signature R) : (1 : R) = 0 :=
  model_scalar_collapse _ model false true
    (by simp [Domain.Supported]) (by simp [Domain.Supported]) (by decide)

example (model : Theory.Model (⟨[false, true]⟩ : Domain Bool) signature ℂ)
    (agrees : model.interpretation (0, 0) [] [] = 2) : False :=
  no_complex_model_nullary_two _ model agrees

/-- Dropping all nonempty boundary observations does not erase a scalar contradiction. -/
example (model : Theory.Model (⟨[]⟩ : Domain ℕ) signature ℂ)
    (agrees : model.interpretation (0, 0) [] [] = 2) : False :=
  no_complex_model_nullary_two _ model agrees

example : ¬ _root_.VyZX.ZX.Exact
    ((_root_.VyZX.ZX.zSpider 0 0 0).compose (_root_.VyZX.ZX.zSpider 0 0 0))
    (_root_.VyZX.ZX.zSpider 0 0 0) := concrete_zero_connection_rejected

end TensorLean.Tests.Examples.ZXBoundary
