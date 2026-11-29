/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessComputations

/-! # SUP, E and BW from the source rule family

The equalities retain exact amplitudes, including the zero state produced by
degenerate SUP phases. They use only the original diagram constructors.
-/
@[expose] public section
namespace VyZX.ZX
open Completeness
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem completeness_SUP (α : ℝ) :
    Exact (completenessSupLeft α) (completenessSupRight α) := by
  change _ = _
  ext y x
  cases hy : y 0 <;>
    simp [completenessSupLeft, completenessSupRight, denote_compose, denote_stack,
      Matrix.mul_apply, Completeness.sum_register_two, xSpider_two_one_zero,
      tensor_apply, zSpider_zero_one, zSpider_zero_two, constant, bits2,
      SQIR.Register.splitAdd, finSumFinEquiv, funext_iff, Fin.forall_fin_succ,
      phase_add, phase_double, hy]
  ring

theorem completeness_E : Exact completenessELeft empty := by
  change _ = _
  ext y x
  simp [completenessELeft, denote_compose, Matrix.mul_apply, sum_register_one,
    Examples.xSpider_one_zero, zSpider_zero_one, constant, phase_quarter,
    neg_div, Matrix.one_apply, eq_iff_true_of_subsingleton]
  field_simp
  ring_nf
  norm_num [sqrtTwo_sq, sqrtTwo_cube, sqrtTwo_four, Complex.I_sq]
  ring

theorem completeness_BW : Exact completenessBWLeft completenessBWRight := by
  change _ = _
  ext y x
  simp only [completenessBWLeft, completenessBWRight, denote_compose,
    denote_triangle, denote_triangleLeft, denote_zSpider, denote_xSpider]
  simp only [Matrix.mul_apply, sum_register_one]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [zOneOne_entry,
      xSpiderMatrix_pi, greenCoefficient, constant, hy]

end VyZX.ZX
