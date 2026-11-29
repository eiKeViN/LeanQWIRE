/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.XSpiderSemantics
public import VyZX.CoreData.Transport
public import VyZX.CoreData.Proportional

/-! # Scalar diagrams made from ordinary ZX generators

The distinguished scalar diagrams expand into the original ten constructors.
Their amplitudes are exact complex numbers, without a projective quotient.
-/

@[expose] public section
namespace VyZX
open scoped Matrix BigOperators

theorem hadamard_entry (a b : Bool) :
    hadamard a b = (if a && b then -1 else 1) / (Real.sqrt 2 : ℂ) := by
  cases a <;> cases b <;> simp [hadamard, Qubit.H, finTwoEquiv, neg_div]

theorem sqrtTwo_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

theorem sqrtTwo_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))

namespace ZX

/-- Read the unique amplitude of a nullary diagram. -/
noncomputable def constValue (d : ZX 0 0) : ℂ :=
  d.denote (constant 0 false) (constant 0 false)

theorem scalar_entry (d : ZX 0 0) (y x : SQIR.Register 0) :
    d.denote y x = d.constValue := by
  have hy : y = constant 0 false := Subsingleton.elim _ _
  have hx : x = constant 0 false := Subsingleton.elim _ _
  rw [hy, hx]
  rfl

theorem denote_scalar (d : ZX 0 0) : d.denote = d.constValue • (1 : Operator 0 0) := by
  ext y x
  rw [scalar_entry]
  simp [Subsingleton.elim y x]

@[simp] theorem constValue_empty : ZX.empty.constValue = 1 := by
  simp [constValue]

theorem constValue_stack (a b : ZX 0 0) :
    (a.stack b).constValue = a.constValue * b.constValue := by
  simp only [constValue, denote_stack, tensor_apply]
  rw [scalar_entry a, scalar_entry b]
  rfl

theorem constValue_compose (a b : ZX 0 0) :
    (a.compose b).constValue = a.constValue * b.constValue := by
  rw [constValue, denote_compose, a.denote_scalar, b.denote_scalar]
  simp [mul_comm]

noncomputable def scalarSqrt2 : ZX 0 0 := (ZX.zSpider 0 1 0).compose (ZX.xSpider 1 0 Real.pi)

def scalarInvSqrt2 : ZX 0 0 := (ZX.xSpider 0 3 0).compose (ZX.zSpider 3 0 0)

def scalarHalf : ZX 0 0 := scalarInvSqrt2.stack scalarInvSqrt2

def scalarTwo : ZX 0 0 := ZX.zSpider 0 0 0

noncomputable def scalarPhase (α : ℝ) : ZX 0 0 :=
  ((ZX.xSpider 0 1 α).compose (ZX.zSpider 1 0 Real.pi)).compose scalarInvSqrt2

noncomputable def scalarSqrt2Pow : Nat → ZX 0 0
  | 0 => .empty
  | n + 1 => scalarSqrt2.compose (scalarSqrt2Pow n)

theorem constValue_scalarSqrt2 : scalarSqrt2.constValue = (Real.sqrt 2 : ℂ) := by
  simp only [scalarSqrt2, constValue, denote_compose, denote_zSpider, denote_xSpider]
  rw [Matrix.mul_apply, sum_register_one]
  rw [xSpiderMatrix_eq_dirac]
  simp [xSpiderDirac, xBasisAmplitude, hadamard_entry,
    zSpiderMatrix, constant_false_eq_true_iff, phase_pi, constant]
  field_simp
  linear_combination -sqrtTwo_sq

theorem constValue_scalarInvSqrt2 : scalarInvSqrt2.constValue = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp only [scalarInvSqrt2, constValue, denote_compose, denote_zSpider, denote_xSpider]
  rw [zSpiderMatrix_mul]
  rw [xSpiderMatrix_eq_dirac]
  simp [xSpiderDirac, xBasisAmplitude, hadamard_entry,
    constant_false_eq_true_iff, constant]
  field_simp
  linear_combination -sqrtTwo_sq

theorem denote_scalarInvSqrt2 : scalarInvSqrt2.denote =
    fun _ _ => (Real.sqrt 2 : ℂ)⁻¹ := by
  ext y x
  rw [scalar_entry, constValue_scalarInvSqrt2]

theorem constValue_scalarHalf : scalarHalf.constValue = (2 : ℂ)⁻¹ := by
  rw [scalarHalf, constValue_stack, constValue_scalarInvSqrt2]
  rw [← mul_inv, ← pow_two, sqrtTwo_sq]

theorem constValue_scalarTwo : scalarTwo.constValue = 2 := by
  simp [scalarTwo, constValue, zSpiderMatrix_zero_zero]
  norm_num

theorem constValue_scalarPhase (α : ℝ) : (scalarPhase α).constValue = phase α := by
  rw [scalarPhase, constValue_compose, constValue_scalarInvSqrt2]
  simp only [constValue, denote_compose, denote_zSpider, denote_xSpider]
  rw [zSpiderMatrix_mul]
  rw [xSpiderMatrix_eq_dirac]
  simp [xSpiderDirac, xBasisAmplitude, hadamard_entry,
    constant_false_eq_true_iff, phase_pi, constant]
  field_simp
  linear_combination -(phase α) * sqrtTwo_sq

@[simp] theorem constValue_scalarSqrt2Pow (n : Nat) :
    (scalarSqrt2Pow n).constValue = (Real.sqrt 2 : ℂ) ^ n := by
  induction n with
  | zero => simp [scalarSqrt2Pow]
  | succ n ih => rw [scalarSqrt2Pow, constValue_compose, constValue_scalarSqrt2, ih]; ring

end ZX
end VyZX
