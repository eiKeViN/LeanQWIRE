/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.SemanticCore
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

/-! # Finite ZX scalar decomposition

An Archimedean bound selects a finite power of √2. The remaining bounded amplitude
uses an inverse cosine and the complex argument. The formula covers zero without
requiring a division by a nonzero input scalar. These are mathematical exact-real
parameters, not a floating-point synthesis procedure.
-/

@[expose] public section
namespace VyZX

/-- A finite exponent suffices to bound every complex amplitude. -/
theorem scalarExponent_exists (c : ℂ) : ∃ k : Nat, ‖c‖ ≤ Real.sqrt 2 ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖c‖ Real.one_lt_sqrt_two
  exact ⟨k, hk.le⟩

/-- A mathematically selected finite amplification exponent. -/
noncomputable def scalarExponent (c : ℂ) : Nat := Classical.choose (scalarExponent_exists c)

theorem scalarExponent_bound (c : ℂ) : ‖c‖ ≤ Real.sqrt 2 ^ scalarExponent c :=
  Classical.choose_spec (scalarExponent_exists c)

/-- The half-angle realizes a bounded nonnegative modulus. -/
noncomputable def scalarHalfAngle (c : ℂ) : ℝ :=
  Real.arccos (‖c‖ / (2 * Real.sqrt 2 ^ scalarExponent c))

theorem scalarHalfAngle_cos (c : ℂ) :
    Real.cos (scalarHalfAngle c) = ‖c‖ / (2 * Real.sqrt 2 ^ scalarExponent c) := by
  have hs : 0 < Real.sqrt 2 ^ scalarExponent c := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  have hr0 : 0 ≤ ‖c‖ / (2 * Real.sqrt 2 ^ scalarExponent c) :=
    div_nonneg (norm_nonneg _) (by positivity)
  have hr1 : ‖c‖ / (2 * Real.sqrt 2 ^ scalarExponent c) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * Real.sqrt 2 ^ scalarExponent c)).mpr
    have hb := scalarExponent_bound c
    linarith
  exact Real.cos_arccos (by linarith) hr1

/-- Two phase points on the unit circle give the prescribed cosine amplitude. -/
theorem phase_double_factor (t θ : ℝ) :
    (1 + phase (2 * t)) * phase (θ - t) = (2 * Real.cos t : ℝ) * phase θ := by
  have hsum : phase (-t) + phase t = (2 * Real.cos t : ℝ) := by
    simpa only [phase, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_cos, add_comm] using (Complex.two_cos (t : ℂ)).symm
  calc
    (1 + phase (2 * t)) * phase (θ - t) = phase (θ - t) + phase (θ + t) := by
      rw [add_mul, one_mul, ← phase_add]
      congr 2
      ring
    _ = phase θ * (phase (-t) + phase t) := by
      rw [mul_add, ← phase_add, ← phase_add]
      congr 2
    _ = (2 * Real.cos t : ℝ) * phase θ := by rw [hsum, mul_comm]

/-- Exact finite decomposition data used to construct an ordinary scalar ZX graph. -/
structure ScalarDecomposition where
  exponent : Nat
  leftAngle : ℝ
  rightAngle : ℝ

noncomputable def scalarDecomposition (c : ℂ) : ScalarDecomposition :=
  ⟨scalarExponent c, 2 * scalarHalfAngle c, Complex.arg c - scalarHalfAngle c⟩

/-- Every complex number, including zero, is represented with a finite power and two phases. -/
theorem scalarDecomposition_spec (c : ℂ) :
    c = (Real.sqrt 2 : ℂ) ^ (scalarDecomposition c).exponent *
      (1 + phase (scalarDecomposition c).leftAngle) *
      phase (scalarDecomposition c).rightAngle := by
  dsimp only [scalarDecomposition]
  rw [mul_assoc, phase_double_factor, scalarHalfAngle_cos]
  have hs : (Real.sqrt 2 : ℂ) ^ scalarExponent c ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have he : (Real.sqrt 2 : ℂ) ^ scalarExponent c *
      ((2 * (‖c‖ / (2 * Real.sqrt 2 ^ scalarExponent c)) : ℝ) : ℂ) = (‖c‖ : ℂ) := by
    push_cast
    field_simp
  rw [← mul_assoc, he]
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

end VyZX
