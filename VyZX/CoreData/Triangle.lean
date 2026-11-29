/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ZXCore
public import Mathlib.Tactic

/-! # Exact semantics of the source triangle

The triangle is an ordinary composite of ZX generators. Exact finite sums and
radical identities establish its full matrix, including its nonunitary entries;
no new scalar or matrix constructor and no numerical approximation is used.
-/

@[expose] public section
open scoped Matrix BigOperators
namespace VyZX
private def r1 (a : Bool) : SQIR.Register 1 := fun _ => a
private def r2 (a b : Bool) : SQIR.Register 2 := fun i => if i.val = 0 then a else b
private theorem sum_reg1 (f : SQIR.Register 1 → ℂ) :
    ∑ x, f x = f (r1 false) + f (r1 true) := by
  rw [← (SQIR.Register.splitSucc 0).symm.sum_comp]
  simp only [Fintype.sum_prod_type, SQIR.Register.splitSucc, Equiv.coe_fn_symm_mk,
    Fintype.sum_unique, Fintype.sum_bool]
  rw [add_comm]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
private theorem sum_reg2 (f : SQIR.Register 2 → ℂ) :
    ∑ x, f x = f (r2 false false) + f (r2 false true) +
      (f (r2 true false) + f (r2 true true)) := by
  rw [← (SQIR.Register.splitSucc 1).symm.sum_comp]
  simp only [Fintype.sum_prod_type, SQIR.Register.splitSucc, Equiv.coe_fn_symm_mk,
    Fintype.sum_bool, sum_reg1]
  rw [add_comm]
  congr 1 <;> congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
private theorem phase_half : phase (Real.pi / 2) = Complex.I := by
  simp [phase]
private theorem phase_quarter : phase (Real.pi / 4) =
    (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
private theorem hadamard_entry (a b : Bool) :
    hadamard a b = (if a && b then -1 else 1) / (Real.sqrt 2 : ℂ) := by
  cases a <;> cases b <;> simp [hadamard, Qubit.H, finTwoEquiv, neg_div]
set_option maxHeartbeats 2000000 in
private theorem triangle_entry (a b : Bool) :
    ZX.triangle.denote (r1 a) (r1 b) = if a = false ∧ b = true then 0 else 1 := by
  classical
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsinv : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
    field_simp
    linear_combination -hs2
  have hs4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc
      _ = ((Real.sqrt 2 : ℂ) ^ 2)^2 := by ring
      _ = _ := by rw [hs2]; norm_num
  have hs6 : (Real.sqrt 2 : ℂ) ^ 6 = 8 := by
    calc
      _ = ((Real.sqrt 2 : ℂ) ^ 2)^3 := by ring
      _ = _ := by rw [hs2]; norm_num
  have hs8 : (Real.sqrt 2 : ℂ) ^ 8 = 16 := by
    calc
      _ = ((Real.sqrt 2 : ℂ) ^ 2)^4 := by ring
      _ = _ := by rw [hs2]; norm_num
  cases a <;> cases b <;>
    simp [-mul_eq_zero, hsinv, hs2, ZX.triangle, ZX.denote, Matrix.mul_apply, sum_reg1, sum_reg2,
      xSpiderMatrix, zSpiderMatrix, hadamards, hadamard_entry,
      tensor_apply, SQIR.Register.splitAdd, constant, funext_iff,
      Fin.forall_fin_succ, r1, r2, Fin.prod_univ_succ, phase_half, phase_quarter,
      phase_neg, neg_div, Matrix.one_apply, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk] <;>
    ring_nf <;> norm_num [hs2, hs4, hs6, hs8, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four] <;> ring
/-- The source triangle is the exact lower triangular matrix [[1,0],[1,1]]. -/
theorem ZX.denote_triangle : ZX.triangle.denote =
    fun y x => if y 0 = false ∧ x 0 = true then 0 else 1 := by
  ext y x
  have hy : y = r1 (y 0) := by funext i; fin_cases i; rfl
  have hx : x = r1 (x 0) := by funext i; fin_cases i; rfl
  rw [hy, hx, triangle_entry]
  rfl

/-- Transposing the source triangle gives [[1,1],[0,1]], with no scalar quotient. -/
theorem ZX.denote_triangleLeft : ZX.triangleLeft.denote =
    fun y x => if x 0 = false ∧ y 0 = true then 0 else 1 := by
  rw [triangleLeft, denote_transpose, denote_triangle]
  rfl
end VyZX
