/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # Exact executable coefficients for symbolic Clifford+T reasoning

Nested Mathlib quadratic algebras represent `(a + b√2) + i(c + d√2)` with four rational
coordinates. Ring arithmetic and equality are executable. Only the semantic homomorphism to
complex numbers is noncomputable; no division or field structure is needed by propagation.
-/

@[expose] public section

namespace HeisenbergLogic.Symbolic

/-- Rational combinations of one and the positive square root of two. -/
abbrev SqrtCoeff := QuadraticAlgebra ℚ 2 0

/-- Four rational coordinates with the exact relations `√2² = 2` and `i² = -1`. -/
abbrev Coeff := QuadraticAlgebra SqrtCoeff (-1) 0

namespace Coeff

/-- Construct `(a + b√2) + i(c + d√2)` without performing real-number computations. -/
def ofParts (a b c d : ℚ) : Coeff := ⟨⟨a, b⟩, ⟨c, d⟩⟩

/-- The executable rational coordinates used by fixture exporters. -/
def parts (z : Coeff) : ℚ × ℚ × ℚ × ℚ :=
  (z.re.re, z.re.im, z.im.re, z.im.im)

@[simp] theorem parts_ofParts (a b c d : ℚ) : parts (ofParts a b c d) = (a, b, c, d) := rfl

/-- Embed a rational coefficient in the inherited exact ring. -/
def ofRat (a : ℚ) : Coeff := ofParts a 0 0 0

/-- The imaginary unit, represented exactly. -/
def i : Coeff := ofParts 0 0 1 0

/-- `√2 / 2`, which evaluates to `1 / √2` without requiring coefficient division. -/
def invSqrt2 : Coeff := ofParts 0 (1 / 2) 0 0

@[simp] theorem ofRat_zero : ofRat 0 = 0 := rfl
@[simp] theorem ofRat_one : ofRat 1 = 1 := rfl

@[simp] theorem i_sq : i * i = -1 := by decide +kernel

@[simp] theorem invSqrt2_sq : invSqrt2 * invSqrt2 = ofRat (1 / 2) := by decide +kernel

/-- Interpret the inner quadratic generator as the positive real square root of two. -/
noncomputable def sqrtEval : SqrtCoeff →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := 2) (b := 0)
    ⟨(Real.sqrt 2 : ℂ), by
      norm_num [Algebra.smul_def]
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)⟩).toRingHom

/-- Exact interpretation of the inherited coefficient ring in the complex numbers. -/
noncomputable def eval : Coeff →+* ℂ := by
  letI : Algebra SqrtCoeff ℂ := sqrtEval.toAlgebra
  exact (QuadraticAlgebra.lift (R := SqrtCoeff) (a := -1) (b := 0)
    ⟨Complex.I, by
      change Complex.I * Complex.I = sqrtEval (-1) * 1 + sqrtEval 0 * Complex.I
      simp⟩).toRingHom

/-- Evaluation follows the four-coordinate convention used by executable exports. -/
@[simp] theorem eval_ofParts (a b c d : ℚ) :
    eval (ofParts a b c d) =
      ((a : ℂ) + (b : ℂ) * (Real.sqrt 2 : ℂ)) +
        Complex.I * ((c : ℂ) + (d : ℂ) * (Real.sqrt 2 : ℂ)) := by
  have hq (q : ℚ) : (algebraMap ℚ ℂ) q = (q : ℂ) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) q
  change sqrtEval ⟨a, b⟩ * 1 + sqrtEval ⟨c, d⟩ * Complex.I = _
  dsimp [sqrtEval]
  rw [QuadraticAlgebra.lift_apply_apply, QuadraticAlgebra.lift_apply_apply]
  simp only [Algebra.smul_def, hq, mul_one]
  ring

@[simp] theorem eval_ofRat (a : ℚ) : eval (ofRat a) = (a : ℂ) := by
  simp [ofRat]

@[simp] theorem eval_i : eval i = Complex.I := by simp [i]

@[simp] theorem eval_invSqrt2 : eval invSqrt2 = 1 / (Real.sqrt 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
  rw [invSqrt2, eval_ofParts]
  norm_num
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn, mul_assoc, hs]
  norm_num

end Coeff
end HeisenbergLogic.Symbolic
