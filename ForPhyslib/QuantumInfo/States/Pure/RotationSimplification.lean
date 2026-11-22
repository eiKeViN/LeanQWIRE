/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.Rotations
public import Mathlib.Tactic

/-! # Scalar-exact one-qubit rotation simplifications

These identities use only real trigonometry, with no integer-period extraction. Each U3 rule
retains its half-angle scalar, which is a unit even for nonprincipal input angles.
-/

@[expose] public section
namespace Qubit
set_option backward.isDefEq.respectTransparency false

 theorem phase_eq_one_of_cos_eq_one (θ : ℝ) (hc : Real.cos θ=1) : phase θ=1 := by
  have hs : Real.sin θ=0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have he : Complex.exp ((θ : ℂ)*Complex.I)=1 := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,hc,hs]
    simp
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase,he]

 theorem half_angles_of_cos_eq_one (θ : ℝ) (h : Real.cos θ=1) :
    Real.sin (θ/2)=0 ∧ (Real.cos (θ/2))^2=1 := by
  have hd := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring,h] at hd
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  · nlinarith

 theorem half_angles_of_sin_eq_one (θ : ℝ) (h : Real.sin θ=1) :
    Real.sin (θ/2)=Real.cos (θ/2) ∧ (Real.cos (θ/2))^2=1/2 := by
  have hd := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring,h] at hd
  have hs := Real.sin_sq_add_cos_sq (θ/2)
  have he : Real.sin (θ/2)=Real.cos (θ/2) := by
    nlinarith [sq_nonneg (Real.sin (θ/2)-Real.cos (θ/2))]
  exact ⟨he,by rw [he] at hs; linarith⟩

 theorem half_angles_of_sin_eq_neg_one (θ : ℝ) (h : Real.sin θ= -1) :
    Real.sin (θ/2)= -Real.cos (θ/2) ∧ (Real.cos (θ/2))^2=1/2 := by
  have hd := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring,h] at hd
  have hs := Real.sin_sq_add_cos_sq (θ/2)
  have he : Real.sin (θ/2)= -Real.cos (θ/2) := by
    nlinarith [sq_nonneg (Real.sin (θ/2)+Real.cos (θ/2))]
  exact ⟨he,by rw [he] at hs; nlinarith⟩

 theorem cos_half_unit_of_cos_eq_one (θ : ℝ) (h : Real.cos θ=1) :
    (Real.cos (θ/2) : ℂ)*star (Real.cos (θ/2) : ℂ)=1 := by
  have hs := (half_angles_of_cos_eq_one θ h).2
  simp only [Complex.star_def,Complex.conj_ofReal]
  norm_cast
  nlinarith

 theorem sqrt_two_half_unit (θ : ℝ) (h : (Real.cos (θ/2))^2=1/2) :
    ((Real.sqrt 2*Real.cos (θ/2) : ℝ) : ℂ)*
      star ((Real.sqrt 2*Real.cos (θ/2) : ℝ) : ℂ)=1 := by
  simp only [Complex.star_def,Complex.conj_ofReal]
  norm_cast
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

 theorem U3_cos_eq_one_val (θ φ lam : ℝ) (hc : Real.cos θ=1) :
    (U3 θ φ lam).val = (Real.cos (θ/2) : ℂ) • (phase (φ+lam)).val := by
  have hs := (half_angles_of_cos_eq_one θ hc).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos,-Complex.ofReal_sin,U3,rotationY,phase,Matrix.mul_apply,
      Fin.sum_univ_two,hs,Complex.ofReal_add,add_mul,Complex.exp_add]; ring

 theorem U3_sin_eq_one_val (θ φ lam : ℝ) (hs : Real.sin θ=1) :
    (U3 θ φ lam).val = ((Real.sqrt 2*Real.cos (θ/2) : ℝ) : ℂ) •
      (U3 (Real.pi/2) φ lam).val := by
  have hh := (half_angles_of_sin_eq_one θ hs).1
  have hr : ((Real.sqrt 2 : ℝ) : ℂ)^2=2 := by norm_cast; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos,-Complex.ofReal_sin,U3,rotationY,phase,Matrix.mul_apply,
      Fin.sum_univ_two,show Real.pi/2/2=Real.pi/4 by ring,Real.cos_pi_div_four,
      Real.sin_pi_div_four,hh]
  all_goals push_cast; ring_nf; simp only [hr]; ring

 theorem U3_sin_eq_neg_one_val (θ φ lam : ℝ) (hs : Real.sin θ= -1) :
    (U3 θ φ lam).val = ((Real.sqrt 2*Real.cos (θ/2) : ℝ) : ℂ) •
      (U3 (Real.pi/2) (φ+Real.pi) (lam-Real.pi)).val := by
  have hh := (half_angles_of_sin_eq_neg_one θ hs).1
  have hr : ((Real.sqrt 2 : ℝ) : ℂ)^2=2 := by norm_cast; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos,-Complex.ofReal_sin,U3,rotationY,phase,Matrix.mul_apply,
      Fin.sum_univ_two,show Real.pi/2/2=Real.pi/4 by ring,Real.cos_pi_div_four,
      Real.sin_pi_div_four,hh]
  all_goals try simp only [add_mul,sub_mul,
    Complex.exp_add,Complex.exp_sub,Complex.exp_pi_mul_I]
  all_goals push_cast; ring_nf; simp only [hr]; ring

end Qubit
