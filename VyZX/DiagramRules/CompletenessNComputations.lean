/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessComputations

/-! # The four semantic computations used by the N equation -/
@[expose] public section
namespace VyZX.Completeness
open SQIR
open scoped Matrix BigOperators

theorem phasePair_matrix (φ : ℝ) :
    zSpiderMatrix 1 2 0 * xSpiderMatrix 0 1 φ =
      fun y _ => if y 0 = y 1 then
        (if y 0 then 1 - phase φ else 1 + phase φ) / (Real.sqrt 2 : ℂ) else 0 := by
  ext y x
  rw [zSpiderMatrix_mul]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;>
    simp [xSpider_zero_one, constant, funext_iff, Fin.forall_fin_succ, h₀, h₁]

/-- The source intermediate is a fixed two-qubit matrix with diagonal/complement support. -/
theorem NBridge_entry (y x : Register 2) :
    ZX.completenessNBridge.denote y x = (Real.sqrt 2 : ℂ) / 4 *
      ((if y 0 = x 0 ∧ y 1 = x 1 then 1 + Complex.I else 0) +
       (if y 0 = !(x 0) ∧ y 1 = !(x 1) then 1 - Complex.I else 0)) := by
  simp only [ZX.completenessNBridge, ZX.denote_compose, ZX.denote_stack,
    ZX.denote_wire, ZX.denote_zSpider, ZX.denote_xSpider]
  rw [phasePair_matrix]
  rw [Matrix.mul_apply, Examples.sum_register_four]
  simp only [tensor_apply, xSpider_two_one_zero, Matrix.one_apply]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> cases h₂ : x 0 <;> cases h₃ : x 1 <;>
    simp [tensor, Matrix.kroneckerMap, Matrix.one_apply, Examples.bits4,
      Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk,
      funext_iff, Fin.forall_fin_succ, h₀, h₁, h₂, h₃]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq, sqrtTwo_four, Complex.I_sq]
  all_goals ring

/-- Normalized Hadamard-basis rank-one projectors. -/
noncomputable def xProjector (b : Bool) : Operator 1 1 := fun y x =>
  (if b && (y 0 ^^ x 0) then -1 else 1) / 2

theorem xProjector_hadamard (b : Bool) (y x : Register 1) :
    xProjector b y x = hadamard (y 0) b * hadamard (x 0) b := by
  cases b <;> cases h₀ : y 0 <;> cases h₁ : x 0 <;>
    simp [xProjector, hadamard_entry, h₀, h₁]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]

/-- Source step 1, with its original exponential coefficients. -/
theorem step_1_N (α : ℝ) :
    (ZX.completenessCosState α).denote =
      (Real.sqrt 2 : ℂ) • ZX.state0.denote +
        ((phase α + phase (-α)) / (Real.sqrt 2 : ℂ)) • ZX.state1.denote := by
  ext y x
  cases hy : y 0 <;> simp [cosState_entry, ZX.denote_state0, ZX.denote_state1, hy]

/-- Source step 2, as the four actual normalized Hadamard-basis projectors. -/
theorem step_2_N :
    ZX.completenessNBridge.denote =
      (Real.sqrt 2 : ℂ)⁻¹ • tensor (xProjector false) (xProjector false) +
      (phase (Real.pi / 2) / (Real.sqrt 2 : ℂ)) • tensor (xProjector false) (xProjector true) +
      (phase (Real.pi / 2) / (Real.sqrt 2 : ℂ)) • tensor (xProjector true) (xProjector false) +
      (Real.sqrt 2 : ℂ)⁻¹ • tensor (xProjector true) (xProjector true) := by
  ext y x
  rw [NBridge_entry]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> cases h₂ : x 0 <;> cases h₃ : x 1 <;>
    simp [tensor_apply, xProjector, Register.splitAdd, finSumFinEquiv,
      h₀, h₁, h₂, h₃, invSqrtTwo_as_div]
  all_goals ring_nf
  all_goals simp only [invSqrtTwo_as_div]
  all_goals ring

/-- Source step 3 uses the genuine computational-basis projectors. -/
theorem step_3_N (α : ℝ) :
    (ZX.zSpider 1 1 α).denote =
      (ZX.state0.transpose.compose ZX.state0).denote +
      phase α • (ZX.state1.transpose.compose ZX.state1).denote := by
  ext y x
  cases h₀ : y 0 <;> cases h₁ : x 0 <;>
    simp [zOneOne_entry, greenCoefficient, ZX.denote_compose, ZX.denote_transpose,
      Matrix.mul_apply, ZX.denote_state0, ZX.denote_state1, h₀, h₁]

/-- Source step 4 retains the quarter-phase square and the √2 multiplier. -/
theorem step_4_N :
    ZX.completenessQuarterState.denote =
      ((1 + phase (Real.pi / 4)^2) / (Real.sqrt 2 : ℂ)) • ZX.state0.denote +
      ((Real.sqrt 2 : ℂ) * phase (Real.pi / 4)) • ZX.state1.denote := by
  ext y x
  cases hy : y 0 <;> simp [quarterState_entry, ZX.denote_state0, ZX.denote_state1, hy]

end VyZX.Completeness
