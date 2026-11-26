/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Coefficient
public import Mathlib.NumberTheory.Real.Irrational

/-! # Exact coefficient division and faithful complex evaluation

The existing four-coordinate representation inherits Mathlib's computable quadratic-field
inverse. Only the non-square premises are specific to these coefficients. Evaluation remains
noncomputable, but is injective and preserves exact inversion and division, including zero.
-/

@[expose] public section

namespace HeisenbergLogic.Symbolic

instance sqrtCoeff_no_root : Fact (∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + 0 * r) := by
  constructor
  intro r hr
  have hs : (r : ℝ) ^ 2 = 2 := by exact_mod_cast (by simpa using hr : r ^ 2 = 2)
  have he : Real.sqrt 2 = |(r : ℝ)| := by rw [← hs, Real.sqrt_sq_eq_abs]
  have hi := irrational_sqrt_two
  rw [he, ← Rat.cast_abs] at hi
  exact hi ⟨|r|, rfl⟩

/-- The real embedding is used only to discharge the outer field's non-square premise. -/
noncomputable def sqrtRealEval : SqrtCoeff →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := 2) (b := 0)
    ⟨Real.sqrt 2, by
      norm_num [Algebra.smul_def]⟩).toRingHom

instance coeff_no_root : Fact (∀ r : SqrtCoeff, r ^ 2 ≠ (-1 : SqrtCoeff) + 0 * r) := by
  constructor
  intro r hr
  have h := congrArg sqrtRealEval hr
  simp only [map_pow, map_neg, map_one, zero_mul, add_zero] at h
  nlinarith [sq_nonneg (sqrtRealEval r)]

namespace Coeff

/-- Exact inversion uses rational arithmetic in the inherited quadratic-field structure. -/
def inverse (z : Coeff) : Coeff := z⁻¹

/-- Exact division, with the usual field convention for a zero denominator. -/
def divide (z w : Coeff) : Coeff := z / w

theorem eval_injective : Function.Injective eval := eval.injective

@[simp] theorem eval_inverse (z : Coeff) : eval (inverse z) = (eval z)⁻¹ := by
  simp [inverse]

@[simp] theorem eval_divide (z w : Coeff) : eval (divide z w) = eval z / eval w := by
  simp [divide]

theorem eval_eq_iff (z w : Coeff) : eval z = eval w ↔ z = w := eval_injective.eq_iff

@[simp] theorem inverse_zero : inverse 0 = 0 := inv_zero

theorem mul_inverse (z : Coeff) (h : z ≠ 0) : z * inverse z = 1 := mul_inv_cancel₀ h

end Coeff
end HeisenbergLogic.Symbolic
