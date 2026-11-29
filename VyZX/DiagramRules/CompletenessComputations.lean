/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessData
public import VyZX.Examples.FiniteSemantics

/-! # Exact low-arity computations for the named source rules

All entries are calculated from the public graph interpretation. Boolean labels
make the physical wire ordering explicit and leave every phase parameter free.
-/
@[expose] public section
namespace VyZX.Completeness
open SQIR
open scoped Matrix BigOperators

def bits2 (a b : Bool) : Register 2 := ![a, b]

theorem sum_register_two (f : Register 2 → ℂ) :
    (∑ x, f x) = f (bits2 false false) + f (bits2 false true) +
      f (bits2 true false) + f (bits2 true true) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp f, Fintype.sum_prod_type]
  simp [bits2, add_assoc, add_comm]

theorem sqrtTwo_cube : (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) := by
  calc
    _ = (Real.sqrt 2 : ℂ)^2 * (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [sqrtTwo_sq]

theorem sqrtTwo_four : (Real.sqrt 2 : ℂ)^4 = 4 := by
  calc
    _ = ((Real.sqrt 2 : ℂ)^2)^2 := by ring
    _ = _ := by rw [sqrtTwo_sq]; norm_num

theorem sqrtTwo_five : (Real.sqrt 2 : ℂ)^5 = 4 * (Real.sqrt 2 : ℂ) := by
  calc
    _ = (Real.sqrt 2 : ℂ)^4 * (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [sqrtTwo_four]

theorem sqrtTwo_six : (Real.sqrt 2 : ℂ)^6 = 8 := by
  calc
    _ = ((Real.sqrt 2 : ℂ)^2)^3 := by ring
    _ = _ := by rw [sqrtTwo_sq]; norm_num

theorem phase_neg_inv (α : ℝ) : phase (-α) = (phase α)⁻¹ := by
  simp [phase, neg_mul, Complex.exp_neg]

theorem phase_add_neg_cos (α : ℝ) :
    phase α + phase (-α) = 2 * (Real.cos α : ℂ) := by
  simpa only [phase, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos, add_comm] using
      (Complex.two_cos (α : ℂ)).symm

theorem phase_quarter : phase (Real.pi / 4) =
    (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp
  ring_nf
  norm_num [sqrtTwo_sq]
  ring

theorem phase_quarter_sq : phase (Real.pi / 4)^2 = Complex.I := by
  rw [pow_two, ← phase_add]
  convert phase_half_pi using 1
  congr 1
  ring

theorem phase_quarter_polynomial : phase (Real.pi / 4) =
    (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
  rw [phase_quarter, div_eq_mul_inv, invSqrtTwo_as_div]
  ring

theorem phase_double (α : ℝ) : phase (2 * α) = phase α ^ 2 := by
  rw [two_mul, phase_add, pow_two]

/-- The exact computational-basis coefficient of a red two-input merge. -/
noncomputable def redCoefficient (γ : ℝ) (out left right : Bool) : ℂ :=
  (Real.sqrt 2 : ℂ) / 4 *
    (1 + if out = (left ^^ right) then phase γ else -phase γ)

theorem xMerge_entry (γ : ℝ) (y : Register 1) (x : Register 2) :
    xSpiderMatrix 2 1 γ y x = redCoefficient γ (y 0) (x 0) (x 1) := by
  cases hy : y 0 <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;>
    simp [redCoefficient, xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      Fin.prod_univ_succ, hadamard_entry, invSqrtTwo_as_div, hy, h₀, h₁]
  all_goals ring_nf
  all_goals simp only [invSqrtTwo_as_div]
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq, sqrtTwo_cube]
  all_goals ring

noncomputable def greenCoefficient (α : ℝ) (b : Bool) : ℂ := if b then phase α else 1

theorem zOneOne_entry (α : ℝ) (y x : Register 1) :
    zSpiderMatrix 1 1 α y x =
      if y 0 = x 0 then greenCoefficient α (x 0) else 0 := by
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [zSpiderMatrix, register_one_eq_constant_iff, greenCoefficient, hy, hx]

theorem zCopy_entry (α : ℝ) (y : Register 2) (x : Register 1) :
    zSpiderMatrix 1 2 α y x =
      if y 0 = x 0 ∧ y 1 = x 0 then greenCoefficient α (x 0) else 0 := by
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> cases hx : x 0 <;>
    simp [zSpiderMatrix, greenCoefficient, constant, funext_iff,
      Fin.forall_fin_succ, h₀, h₁, hx]

theorem zMerge_entry (α : ℝ) (y : Register 1) (x : Register 2) :
    zSpiderMatrix 2 1 α y x =
      if x 0 = y 0 ∧ x 1 = y 0 then greenCoefficient α (y 0) else 0 := by
  change (zSpiderMatrix 2 1 α)ᵀ x y = _
  rw [zSpiderMatrix_transpose, zCopy_entry]

/-- Step 1 of the N computation, expressed by its two exact amplitudes. -/
theorem cosState_entry (α : ℝ) (y : Register 1) (x : Register 0) :
    (ZX.completenessCosState α).denote y x =
      if y 0 then (phase α + phase (-α)) / (Real.sqrt 2 : ℂ)
      else (Real.sqrt 2 : ℂ) := by
  cases hy : y 0 <;>
    simp [-phase_neg, ZX.completenessCosState, ZX.denote_compose, ZX.denote_stack,
      Matrix.mul_apply, sum_register_two, xSpider_two_one_zero,
      tensor_apply, zSpider_zero_one, bits2, Register.splitAdd, finSumFinEquiv,
      hy, phase_neg_inv]
  all_goals field_simp
  all_goals ring_nf
  norm_num [sqrtTwo_sq]

theorem cosState_cos_entry (α : ℝ) (y : Register 1) (x : Register 0) :
    (ZX.completenessCosState α).denote y x =
      (Real.sqrt 2 : ℂ) * if y 0 then (Real.cos α : ℂ) else 1 := by
  rw [cosState_entry, phase_add_neg_cos]
  cases y 0 <;> simp
  field_simp
  ring_nf
  norm_num [sqrtTwo_sq]

/-- Step 4 of the N computation, retaining the source's phase-square expression. -/
theorem quarterState_entry (y : Register 1) (x : Register 0) :
    ZX.completenessQuarterState.denote y x =
      if y 0 then (Real.sqrt 2 : ℂ) * phase (Real.pi / 4)
      else (1 + phase (Real.pi / 4)^2) / (Real.sqrt 2 : ℂ) := by
  cases hy : y 0 <;>
    simp [ZX.completenessQuarterState, ZX.denote_compose, ZX.denote_stack,
      Matrix.mul_apply, sum_register_two, xSpider_two_one_zero,
      tensor_apply, zSpider_zero_one, bits2, Register.splitAdd, finSumFinEquiv, hy]
  all_goals field_simp
  ring_nf
  norm_num [sqrtTwo_sq]

end VyZX.Completeness
