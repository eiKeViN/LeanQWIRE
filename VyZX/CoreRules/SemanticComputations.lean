/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.XSpiderSemantics
public import VyZX.CoreData.Triangle
public import VyZX.Permutations.Matrix

/-! # Exact small-generator semantics

These entrywise identities quantify over all real phase angles and all matching
linear maps. They give the semantic computation rules used by source proofs.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators

private theorem sqrtTwo_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

private theorem sqrtTwo_cubed : (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) := by
  calc
    _ = (Real.sqrt 2 : ℂ)^2 * (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [sqrtTwo_sq]

private theorem invSqrtTwo_eq : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  field_simp
  linear_combination -sqrtTwo_sq

/-- Nullary green spiders retain both coinciding basis contributions. -/
theorem zSpider_nullary (α : ℝ) : zSpiderMatrix 0 0 α = (1 + phase α) • (1 : Operator 0 0) := by
  ext y x
  simp [zSpiderMatrix_zero_zero, Subsingleton.elim y x]

/-- A nullary red spider has precisely the same scalar. -/
theorem xSpider_nullary (α : ℝ) : xSpiderMatrix 0 0 α = (1 + phase α) • (1 : Operator 0 0) := by
  simp [xSpiderMatrix, zSpider_nullary]

/-- A green two-output state has only its all-zero/all-one amplitudes. -/
theorem zSpider_zero_two (α : ℝ) (y : SQIR.Register 2) (x : SQIR.Register 0) :
    zSpiderMatrix 0 2 α y x =
      (if y = constant 2 false then 1 else 0) +
        if y = constant 2 true then phase α else 0 := by
  have hx (b : Bool) : x = constant 0 b := Subsingleton.elim _ _
  simp [zSpiderMatrix, hx false, constant_false_eq_true_iff]

/-- All sixteen input columns of this green spider are specified without enumeration. -/
theorem zSpider_four_one_zero (y : SQIR.Register 1) (x : SQIR.Register 4) :
    zSpiderMatrix 4 1 0 y x =
      (if y 0 = false ∧ x = constant 4 false then 1 else 0) +
        if y 0 = true ∧ x = constant 4 true then 1 else 0 := by
  simp [zSpiderMatrix, register_one_eq_constant_iff]

/-- A single green output directly exposes its phase amplitude. -/
theorem zSpider_zero_one (α : ℝ) (y : SQIR.Register 1) (x : SQIR.Register 0) :
    zSpiderMatrix 0 1 α y x = if y 0 then phase α else 1 := by
  cases hy : y 0 <;>
    simp [zSpiderMatrix, register_one_eq_constant_iff, eq_iff_true_of_subsingleton, hy]

/-- Generic one-output red state, with its exact normalized Hadamard coefficients. -/
theorem xSpider_zero_one (α : ℝ) (y : SQIR.Register 1) (x : SQIR.Register 0) :
    xSpiderMatrix 0 1 α y x =
      if y 0 then (1 - phase α) / (Real.sqrt 2 : ℂ)
      else (1 + phase α) / (Real.sqrt 2 : ℂ) := by
  cases h : y 0 <;>
    simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      hadamard, Qubit.H, finTwoEquiv, h] <;> ring

/-- The zero-angle red merge computes parity with the source's 1/√2 amplitude. -/
theorem xSpider_two_one_zero (y : SQIR.Register 1) (x : SQIR.Register 2) :
    xSpiderMatrix 2 1 0 y x =
      if y 0 = (x 0 ^^ x 1) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  cases hy : y 0 <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      Fin.prod_univ_succ, hadamard, Qubit.H, finTwoEquiv, hy, h0, h1,
      invSqrtTwo_eq] <;> ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_cubed] <;> ring

/-- The π red two-output state is |01⟩ + |10⟩, with exact unit coefficients. -/
theorem xSpider_zero_two_pi (y : SQIR.Register 2) (x : SQIR.Register 0) :
    xSpiderMatrix 0 2 Real.pi y x = if y 0 = y 1 then 0 else 1 := by
  cases h0 : y 0 <;> cases h1 : y 1 <;>
    simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      Fin.prod_univ_succ, hadamard, Qubit.H, finTwoEquiv, h0, h1,
      invSqrtTwo_eq] <;> ring_nf <;> norm_num [sqrtTwo_sq, sqrtTwo_cubed]

/-- The phase-general green-copy/red-merge Hopf equation, with its essential factor 1/2. -/
theorem hopf_zx_phase (α β : ℝ) :
    xSpiderMatrix 2 1 β * zSpiderMatrix 1 2 α =
      (1 / 2 : ℂ) • (xSpiderMatrix 0 1 β * zSpiderMatrix 1 0 α) := by
  ext y x
  rw [mul_zSpiderMatrix]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [eq_iff_true_of_subsingleton, Matrix.smul_apply, Matrix.mul_apply,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      zSpiderMatrix, register_one_eq_constant_iff, constant,
      hadamard, Qubit.H, finTwoEquiv, hy, hx,
      invSqrtTwo_eq] <;> ring_nf <;> simp [sqrtTwo_cubed] <;> ring

/-- Exchanging colors gives the corresponding phase-general red-copy/green-merge equation. -/
theorem hopf_xz_phase (α β : ℝ) :
    zSpiderMatrix 2 1 β * xSpiderMatrix 1 2 α =
      (1 / 2 : ℂ) • (zSpiderMatrix 0 1 β * xSpiderMatrix 1 0 α) := by
  ext y x
  rw [zSpiderMatrix_mul]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [eq_iff_true_of_subsingleton, Matrix.smul_apply, Matrix.mul_apply,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      zSpiderMatrix, register_one_eq_constant_iff, constant,
      hadamard, Qubit.H, finTwoEquiv, hy, hx,
      invSqrtTwo_eq] <;> ring_nf <;> simp [sqrtTwo_cubed] <;> ring

theorem hopf_zx : xSpiderMatrix 2 1 0 * zSpiderMatrix 1 2 0 =
    (1 / 2 : ℂ) • (xSpiderMatrix 0 1 0 * zSpiderMatrix 1 0 0) := hopf_zx_phase 0 0

theorem hopf_xz : zSpiderMatrix 2 1 0 * xSpiderMatrix 1 2 0 =
    (1 / 2 : ℂ) • (zSpiderMatrix 0 1 0 * xSpiderMatrix 1 0 0) := hopf_xz_phase 0 0

/-- The unnormalized green plus state is fixed by every red phase. -/
theorem zSpider_zero_one_copy (β : ℝ) :
    xSpiderMatrix 1 1 β * zSpiderMatrix 0 1 0 = zSpiderMatrix 0 1 0 := by
  ext y x
  simp only [Matrix.mul_apply, sum_register_one]
  cases hy : y 0 <;>
    simp [eq_iff_true_of_subsingleton, xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      zSpiderMatrix, register_one_eq_constant_iff, constant,
      hadamard, Qubit.H, finTwoEquiv, hy, invSqrtTwo_eq] <;>
    ring_nf <;> simp [sqrtTwo_sq]

/-- The unnormalized red zero state is fixed by every green phase. -/
theorem xSpider_zero_one_copy (β : ℝ) :
    zSpiderMatrix 1 1 β * xSpiderMatrix 0 1 0 = xSpiderMatrix 0 1 0 := by
  ext y x
  rw [zSpiderMatrix_mul]
  cases hy : y 0 <;>
    simp [xSpider_zero_one, register_one_eq_constant_iff, constant, hy]

/-- Contracting the π red state against arbitrary rows gives the off-diagonal products. -/
theorem xSpider_two_pi_row_product (u v : Operator 1 0) (y x : SQIR.Register 0) :
    (tensor u v * xSpiderMatrix 0 2 Real.pi) y x =
      u y (constant 1 true) * v y (constant 1 false) +
        v y (constant 1 true) * u y (constant 1 false) := by
  classical
  let e := SQIR.Register.splitAdd 1 1
  have h0 (a b : Bool) : e.symm (constant 1 a, constant 1 b) 0 = a := by
    change ((e (e.symm (constant 1 a, constant 1 b))).1) 0 = a
    rw [e.apply_symm_apply]
    rfl
  have h1 (a b : Bool) : e.symm (constant 1 a, constant 1 b) 1 = b := by
    change ((e (e.symm (constant 1 a, constant 1 b))).2) 0 = b
    rw [e.apply_symm_apply]
    rfl
  simp only [Matrix.mul_apply]
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, sum_register_one]
  simp only [xSpider_zero_two_pi, h0, h1, tensor_apply]
  change _ = _
  have hz : (SQIR.Register.splitAdd 0 0 y).1 = y := Subsingleton.elim _ _
  have hz' : (SQIR.Register.splitAdd 0 0 y).2 = y := Subsingleton.elim _ _
  simp only [e, Equiv.apply_symm_apply, hz, hz', Bool.false_eq_true, Bool.true_eq_false,
    ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add]
  ring

end VyZX
