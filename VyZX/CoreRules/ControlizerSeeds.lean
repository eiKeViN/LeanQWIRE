/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerContracts
public import VyZX.CoreRules.SpiderStatesBasic

/-! # Exact finite controlizer seeds

Both input columns of the actual source seed graphs are proved. The zero column
is uniform; the one column has the source's full square-root normalization.
The phase-bearing red seed is uniform in its arbitrary real angle.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

private theorem reg_one_eq (x y : Register 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; subst y; rfl
  · intro h; funext q; fin_cases q; exact h

private def r2 (a b : Bool) : Register 2 := ![a,b]
private def regTwo : Register 2 ≃ Bool × Bool where
  toFun x := (x 0,x 1)
  invFun p := r2 p.1 p.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl
private theorem sum_two (f : Register 2 → ℂ) :
    ∑ x, f x = f (r2 false false)+f (r2 false true)+f (r2 true false)+f (r2 true true) := by
  rw [← regTwo.symm.sum_comp]
  change (∑ p : Bool × Bool, f (r2 p.1 p.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

private def r3 (a b c : Bool) : Register 3 := ![a,b,c]
private def regThree : Register 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0,x 1,x 2)
  invFun p := r3 p.1 p.2.1 p.2.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl
private theorem sum_three (f : Register 3 → ℂ) :
    ∑ x, f x = f (r3 false false false)+f (r3 false false true)+
      f (r3 false true false)+f (r3 false true true)+f (r3 true false false)+
      f (r3 true false true)+f (r3 true true false)+f (r3 true true true) := by
  rw [← regThree.symm.sum_comp]
  change (∑ p : Bool × Bool × Bool, f (r3 p.1 p.2.1 p.2.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

private theorem phase_quarter : phase (Real.pi/4) =
    (Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2 * Complex.I := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

private theorem sqrtTwo_even (n : Nat) : (Real.sqrt 2 : ℂ)^(2*n) = (2 : ℂ)^n := by
  rw [pow_mul, sqrtTwo_sq]
private theorem sqrtTwo_odd (n : Nat) : (Real.sqrt 2 : ℂ)^(2*n+1) = (2 : ℂ)^n * (Real.sqrt 2 : ℂ) := by
  rw [pow_add, pow_one, sqrtTwo_even]
private theorem sqrtTwo_three : (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) := by
  simpa using sqrtTwo_odd 1
private theorem sqrtTwo_five : (Real.sqrt 2 : ℂ)^5 = 4 * (Real.sqrt 2 : ℂ) := by
  have h := sqrtTwo_odd 2
  norm_num at h
  exact h
private theorem sqrtTwo_six : (Real.sqrt 2 : ℂ)^6 = 8 := by
  have h := sqrtTwo_even 3
  norm_num at h
  exact h
private theorem sqrtTwo_seven : (Real.sqrt 2 : ℂ)^7 = 8 * (Real.sqrt 2 : ℂ) := by
  have h := sqrtTwo_odd 3
  norm_num at h
  exact h
private theorem sqrtTwo_eight : (Real.sqrt 2 : ℂ)^8 = 16 := by
  have h := sqrtTwo_even 4
  norm_num at h
  exact h
private theorem sqrtTwo_nine : (Real.sqrt 2 : ℂ)^9 = 16 * (Real.sqrt 2 : ℂ) := by
  have h := sqrtTwo_odd 4
  norm_num at h
  exact h

private theorem sqrtTwo_four : (Real.sqrt 2 : ℂ)^4 = 4 := by
  calc
    _ = ((Real.sqrt 2 : ℂ)^2)^2 := by ring
    _ = _ := by rw [sqrtTwo_sq]; norm_num

namespace ZX

private theorem triangle_effect (y : Register 0) (x : Register 1) :
    (triangle.compose (zSpider 1 0 0)).denote y x = if x 0 then 1 else 2 := by
  cases hx : x 0 <;>
    norm_num [denote_compose, denote_zSpider, zSpiderMatrix_mul, denote_triangle,
      constant, hx, eq_iff_true_of_subsingleton]

private theorem triangleLeft_effect (y : Register 0) (x : Register 1) :
    (triangleLeft.compose (zSpider 1 0 0)).denote y x = if x 0 then 2 else 1 := by
  cases hx : x 0 <;>
    norm_num [denote_compose, denote_zSpider, zSpiderMatrix_mul, denote_triangleLeft,
      constant, hx, eq_iff_true_of_subsingleton]

theorem controlledHalf_entry (y : Register 0) (b : Bool) :
    controlledHalf.denote y (constant 1 b) = if b then (1/2 : ℂ) else 1 := by
  rw [controlledHalf, denote_stack, tensor_apply, scalar_entry, constValue_scalarHalf,
    triangle_effect]
  cases b <;> norm_num [splitAdd_snd_apply, constant]

theorem controlledHalf_correct : IsControlledScalar (1/2) controlledHalf :=
  (isControlledScalar_iff_entries _ _).mpr controlledHalf_entry

theorem halfControlizer_entry (y : Register 0) (b : Bool) :
    halfControlizer.denote y (constant 1 b) = if b then (1/2 : ℂ) else 1 := by
  rw [halfControlizer, denote_stack, tensor_apply, denote_stack, tensor_apply,
    scalar_entry, constValue_scalarInvSqrt2, scalar_entry, constValue_scalarInvSqrt2,
    triangle_effect]
  cases b <;>
    simp [SQIR.Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, constant, invSqrtTwo_as_div] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine]

theorem halfControlizer_correct : IsControlized (scale (1/2) empty) halfControlizer :=
  controlledScalar_isControlized_scaled_empty
    ((isControlledScalar_iff_entries _ _).mpr halfControlizer_entry)

theorem twoControlizer_entry (y : Register 0) (b : Bool) :
    twoControlizer.denote y (constant 1 b) = if b then (2 : ℂ) else 1 := by
  simpa only [twoControlizer, constant] using triangleLeft_effect y (constant 1 b)

theorem twoControlizer_correct : IsControlized (scale 2 empty) twoControlizer :=
  controlledScalar_isControlized_scaled_empty
    ((isControlledScalar_iff_entries _ _).mpr twoControlizer_entry)

theorem emptyControlizer_correct : IsControlized empty emptyControlizer := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  cases b <;> simp [emptyControlizer, denote_zSpider, zSpiderMatrix,
    constant, eq_iff_true_of_subsingleton, denote_empty, Matrix.one_apply]

theorem xOneZeroControlizer_entry (β : ℝ) (y : Register 1) (b : Bool) :
    (xOneZeroControlizer β).denote y (constant 1 b) =
      if b then (if y 0 then 1-phase β else 1+phase β) else 1 := by
  obtain ⟨a, rfl⟩ := registerOneEquiv.symm.surjective y
  cases b <;> cases a <;>
    simp [xOneZeroControlizer, denote_compose, denote_stack, denote_zSpider,
      denote_xSpider, Matrix.mul_apply, sum_register_one,
      sum_two, tensor_apply, denote_triangleLeft,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, hadamard_entry,
      zSpiderMatrix, constant, r2,
      registerOneEquiv, div_eq_mul_inv, invSqrtTwo_as_div, SQIR.Register.splitAdd, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, funext_iff,
      Fin.forall_fin_succ, eq_iff_true_of_subsingleton] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine] <;> ring

theorem xOneZeroControlizer_correct (β : ℝ) :
    IsControlized (xSpider 1 0 β) (xOneZeroControlizer β) := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  obtain ⟨a, rfl⟩ := registerOneEquiv.symm.surjective y
  cases b <;> cases a <;>
    simp [xOneZeroControlizer_entry, denote_xSpider, xSpiderMatrix_eq_dirac,
      xSpiderDirac, xBasisAmplitude, hadamard_entry,
      constant, registerOneEquiv, div_eq_mul_inv, invSqrtTwo_as_div,
      SQIR.Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine] <;> ring

set_option maxHeartbeats 4000000 in
theorem xOneTwoControlizer_entry (y : Register 3) (b : Bool) :
    xOneTwoControlizer.denote y (constant 1 b) =
      if b then (if y 0 ^^ y 1 ^^ y 2 then (0 : ℂ) else 2) else 1 := by
  obtain ⟨⟨a,c,d⟩, rfl⟩ := regThree.symm.surjective y
  cases b <;> cases a <;> cases c <;> cases d <;>
    simp [xOneTwoControlizer, denote_compose, denote_stack, denote_zSpider,
      denote_xSpider, Matrix.mul_apply, sum_register_one,
      sum_two, tensor_apply, denote_triangle, denote_triangleLeft,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, hadamard_entry,
      Fin.prod_univ_succ, zSpiderMatrix, constant, r2, r3,
      regThree, div_eq_mul_inv, invSqrtTwo_as_div, SQIR.Register.splitAdd, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, funext_iff,
      Fin.forall_fin_succ, eq_iff_true_of_subsingleton] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine]

theorem xOneTwoControlizer_correct : IsControlized (xSpider 1 2 0) xOneTwoControlizer := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  obtain ⟨⟨a,c,d⟩, rfl⟩ := regThree.symm.surjective y
  cases b <;> cases a <;> cases c <;> cases d <;>
    simp [xOneTwoControlizer_entry, denote_xSpider, xSpiderMatrix_eq_dirac,
      xSpiderDirac, xBasisAmplitude, hadamard_entry, Fin.prod_univ_succ,
      regThree, r3, div_eq_mul_inv,
      invSqrtTwo_as_div, SQIR.Register.splitAdd, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine]

set_option maxHeartbeats 8000000 in
theorem boxControlizer_entry (y : Register 2) (b : Bool) :
    boxControlizer.denote y (constant 1 b) =
      if b then (if y 0 && y 1 then -(Real.sqrt 2 : ℂ) else (Real.sqrt 2 : ℂ)) else 1 := by
  obtain ⟨⟨a,c⟩, rfl⟩ := regTwo.symm.surjective y
  cases b <;> cases a <;> cases c <;>
    simp [boxControlizer, denote_compose, denote_stack, denote_zSpider,
      denote_xSpider, denote_wire, denote_box, Matrix.mul_apply,
      sum_register_one, sum_two, sum_three, tensor_apply,
      denote_triangleLeft, xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      hadamard_entry, Fin.prod_univ_succ, zSpiderMatrix,
      constant, r2, r3, Matrix.one_apply,
      regTwo, invSqrtTwo_as_div, phase_neg, phase_quarter,
      SQIR.Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, funext_iff,
      Fin.forall_fin_succ, eq_iff_true_of_subsingleton] <;>
    simp only [div_eq_mul_inv, invSqrtTwo_as_div] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine, Complex.I_sq,
      Complex.I_pow_three, Complex.I_pow_four] <;> ring_nf

theorem boxControlizer_correct : IsControlized box boxControlizer := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  obtain ⟨⟨a,c⟩, rfl⟩ := regTwo.symm.surjective y
  cases b <;> cases a <;> cases c <;>
    simp [boxControlizer_entry, denote_box, hadamard_entry,
      regTwo, r2, div_eq_mul_inv, invSqrtTwo_as_div,
      SQIR.Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_three, sqrtTwo_four, sqrtTwo_five,
      sqrtTwo_six, sqrtTwo_seven, sqrtTwo_eight, sqrtTwo_nine] <;> ring

end ZX
end VyZX
