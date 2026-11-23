/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The exact domain of rational multiples of π

The pinned FullGateSet source postulates an exact real-to-rational conversion for every real
angle. Such a conversion cannot exist. Exact rational compilation must carry a domain witness
or explicitly reject unsupported real angles; approximation requires its own error contract.
-/

@[expose] public section
namespace VOQC

def RationalPiAngle (r : ℝ) : Prop := ∃ q : ℚ,(q : ℝ) * Real.pi = r

theorem sqrt_two_pi_not_rationalPiAngle : ¬ RationalPiAngle (Real.sqrt 2 * Real.pi) := by
  rintro ⟨q,hq⟩
  have he : (q : ℝ) = Real.sqrt 2 := mul_right_cancel₀ Real.pi_ne_zero hq
  exact irrational_sqrt_two.ne_rat q he.symm

/-- The source axiom asserting exact rational conversion at every real angle is impossible. -/
theorem no_total_exact_rational_angle_conversion :
    ¬ ∃ f : ℝ → ℚ,∀ r : ℝ,(f r : ℝ) * Real.pi = r := by
  rintro ⟨f,hf⟩
  exact sqrt_two_pi_not_rationalPiAngle ⟨f (Real.sqrt 2 * Real.pi),hf _⟩

end VOQC
