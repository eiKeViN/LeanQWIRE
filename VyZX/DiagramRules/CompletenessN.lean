/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessNComputations

/-! # The conditional six-parameter source N equation

The hypothesis is the source's genuine complex cosine identity. No semantic
equality of the target diagrams is assumed as a premise.
-/
@[expose] public section
namespace VyZX.Completeness
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem phasedCos_matrix (α θ : ℝ) :
    zSpiderMatrix 1 1 θ * (ZX.completenessCosState α).denote =
      fun y _ => (Real.sqrt 2 : ℂ) *
        if y 0 then phase θ * (Real.cos α : ℂ) else 1 := by
  ext y x
  rw [zSpiderMatrix_mul]
  cases hy : y 0 <;>
    simp [register_one_eq_constant_iff, cosState_cos_entry, constant, hy]
  ring

/-- The whole left source graph, with its two free complex cosine coefficients. -/
theorem NLeft_entry (α β θ₁ θ₂ : ℝ) (y : Register 1) (x : Register 0) :
    (ZX.completenessNLeft α β θ₁ θ₂).denote y x =
      phase (Real.pi / 4) * if y 0 then
        phase θ₁ * (Real.cos α : ℂ) + phase θ₂ * (Real.cos β : ℂ)
      else (Real.sqrt 2 : ℂ) := by
  simp only [ZX.completenessNLeft, ZX.denote_compose, ZX.denote_stack,
    ZX.denote_zSpider, ZX.denote_xSpider]
  rw [phasedCos_matrix, phasedCos_matrix]
  cases hy : y 0 <;>
    simp [Matrix.mul_apply, sum_register_two,
      xSpider_two_one_zero, zOneOne_entry, NBridge_entry,
      tensor, Matrix.kroneckerMap, greenCoefficient, bits2,
      Register.splitAdd, finSumFinEquiv,
      phase_quarter_polynomial, invSqrtTwo_as_div, hy]
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq, sqrtTwo_cube, sqrtTwo_four,
    sqrtTwo_five, sqrtTwo_six, Complex.I_sq]
  all_goals ring

/-- The right source graph records exactly the coefficient constrained by the premise. -/
theorem NRight_entry (γ θ₃ : ℝ) (y : Register 1) (x : Register 0) :
    (ZX.completenessNRight γ θ₃).denote y x =
      phase (Real.pi / 4) * if y 0 then
        2 * phase θ₃ * (Real.cos γ : ℂ) else (Real.sqrt 2 : ℂ) := by
  simp only [ZX.completenessNRight, ZX.denote_compose, ZX.denote_stack, ZX.denote_zSpider]
  rw [zSpiderMatrix_mul]
  cases hy : y 0 <;>
    simp [tensor_apply, cosState_cos_entry, quarterState_entry,
      constant, Register.splitAdd, finSumFinEquiv, funext_iff,
      Fin.forall_fin_succ, phase_quarter_polynomial, hy]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq, sqrtTwo_cube, sqrtTwo_four, Complex.I_sq]
  all_goals ring

end VyZX.Completeness

namespace VyZX.ZX
open Completeness

theorem completeness_N (α β θ₁ θ₂ γ θ₃ : ℝ)
    (h : (2 : ℂ) * phase θ₃ * (Real.cos γ : ℂ) =
      phase θ₁ * (Real.cos α : ℂ) + phase θ₂ * (Real.cos β : ℂ)) :
    Exact (completenessNLeft α β θ₁ θ₂) (completenessNRight γ θ₃) := by
  change _ = _
  ext y x
  rw [NLeft_entry, NRight_entry, h]

end VyZX.ZX
