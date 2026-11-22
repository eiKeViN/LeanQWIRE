/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.Rotations

/-! # Exact phase/Hadamard realization of a general U3 gate -/

@[expose] public section
namespace Qubit
set_option backward.isDefEq.respectTransparency false

private theorem half_exp (θ : ℝ) :
    Complex.exp (((-θ/2 : ℝ) : ℂ)*Complex.I) *
      Complex.exp ((θ : ℂ)*Complex.I) = Complex.exp (((θ/2 : ℝ) : ℂ)*Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem half_exp_sum (θ : ℝ) :
    Complex.exp (((-θ/2 : ℝ) : ℂ)*Complex.I) *
      (1 + Complex.exp ((θ : ℂ)*Complex.I)) = 2 * (Real.cos (θ/2) : ℂ) := by
  rw [mul_add,mul_one,half_exp]
  have h := Complex.two_cos ((θ/2 : ℝ) : ℂ)
  simpa only [Complex.ofReal_cos,Complex.ofReal_neg,neg_div,add_comm] using h.symm

private theorem half_exp_sub (θ : ℝ) :
    Complex.exp (((-θ/2 : ℝ) : ℂ)*Complex.I) *
      (1 - Complex.exp ((θ : ℂ)*Complex.I)) * Complex.I =
        2 * (Real.sin (θ/2) : ℂ) := by
  rw [mul_sub,mul_one,half_exp]
  have h := Complex.two_sin ((θ/2 : ℝ) : ℂ)
  simpa only [Complex.ofReal_sin,Complex.ofReal_neg,neg_div] using h.symm

/-- Y rotation as the source phase/H word with its essential scalar phase retained. -/
theorem rotationY_phase_H (θ : ℝ) :
    rotationY θ = globalPhase (-θ/2) * phase (Real.pi/2) * H * phase θ * H *
      phase (-(Real.pi/2)) := by
  apply Subtype.ext
  have hs : ((Real.sqrt (1/2) : ℝ) : ℂ)^2 = (1/2 : ℂ) := by
    norm_cast
    norm_num
  have hs₂ : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (1/2 : ℂ) := by
    norm_cast
    norm_num [inv_pow]
  have hp : Complex.exp (((Real.pi/2 : ℝ) : ℂ)*Complex.I) = Complex.I := by
    simp
  have hn : Complex.exp (((-(Real.pi/2) : ℝ) : ℂ)*Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,hp,Complex.inv_I]
  have hc := half_exp_sum θ
  have ht := half_exp_sub θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.UnitaryGroup.mul_val,globalPhase_val,Matrix.smul_mul,
      Matrix.one_mul,phase,rotationY,H,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals simp only [hp,hn]
  all_goals simp [-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.real_smul,
    Matrix.mul_apply,Fin.sum_univ_two]
  all_goals push_cast at hc ht ⊢
  all_goals ring_nf at hc ht ⊢
  all_goals simp only [hs,hs₂,Complex.I_sq] at *
  all_goals first
    | solve | linear_combination -hc / 2
    | solve | linear_combination hc / 2
    | solve | linear_combination -ht / 2

/-- General U3 in the source phase/H basis; equality retains its full scalar phase. -/
theorem U3_phase_H (θ φ lam : ℝ) :
    U3 θ φ lam = globalPhase (-θ/2) *
      (phase (φ+Real.pi/2) * H * phase θ * H * phase (lam-Real.pi/2)) := by
  rw [U3,rotationY_phase_H]
  have hc := globalPhase_commute (-θ/2) (phase φ)
  calc
    _ = globalPhase (-θ/2) *
        (phase φ * phase (Real.pi/2) * H * phase θ * H *
          (phase (-(Real.pi/2)) * phase lam)) := by
      simp only [mul_assoc]
      exact hc.symm.left_comm _
    _ = _ := by
      rw [←phase_add,←phase_add]
      congr 2
      congr 1
      ring

end Qubit
