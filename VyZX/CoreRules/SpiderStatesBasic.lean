/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.MixedMatrices

/-! # Basis action, NOT and the source Hadamard decompositions

These statements refer to ordinary diagram graphs and retain exact amplitudes.
The arbitrary-output-arity state rules include the vacuum output.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

@[simp] theorem phase_half_pi : phase (Real.pi / 2) = Complex.I := by simp [phase]

theorem invSqrtTwo_as_div : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  field_simp
  linear_combination -sqrtTwo_sq

/-- The π red one-wire spider is exactly the Boolean NOT matrix. -/
theorem xSpiderMatrix_pi : xSpiderMatrix 1 1 Real.pi =
    fun y x => if y 0 = !(x 0) then 1 else 0 := by
  ext y x
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, hadamard_entry,
      hy, hx, invSqrtTwo_as_div] <;>
    ring_nf <;> norm_num [sqrtTwo_sq]

namespace ZX

noncomputable def notGate : ZX 1 1 := xSpider 1 1 Real.pi

theorem denote_notGate : notGate.denote = fun y x => if y 0 = !(x 0) then 1 else 0 :=
  xSpiderMatrix_pi

theorem notGate_mul {n : Nat} (A : Operator n 1) (y : SQIR.Register 1)
    (x : SQIR.Register n) : (notGate.denote * A) y x = A (constant 1 (!(y 0))) x := by
  rw [Matrix.mul_apply, sum_register_one]
  cases hy : y 0 <;> simp [denote_notGate, constant, hy]

theorem notGate_stateBit (b : Bool) :
    Exact ((stateBit b).compose notGate) (stateBit (!b)) := by
  ext y x
  rw [compose_stateBit]
  simp [denote_notGate, denote_stateBit, constant]

theorem notGate_notGate : Exact (notGate.compose notGate) wire := by
  ext y x
  rw [denote_compose, notGate_mul]
  have hx : x = constant 1 (x 0) := (registerOneEquiv.left_inv x).symm
  rw [hx]
  simp [denote_notGate, denote_wire, Matrix.one_apply,
    ← register_one_eq_constant_iff, constant]

/-- Green spiders copy a computational basis state at arbitrary output arity. -/
theorem zSpider_stateBit (n : Nat) (α : ℝ) (b : Bool) :
    Exact ((stateBit b).compose (zSpider 1 n α))
      (scale (if b then phase α else 1) (basisState (constant n b))) := by
  ext y x
  rw [compose_stateBit, denote_zSpider, denote_scale]
  cases b <;> simp [zSpiderMatrix, Matrix.smul_apply,
    denote_basisState, constant_false_eq_true_iff, constant]

/-- The red spider's computational basis action preserves its essential 1/√2 factor. -/
theorem xSpider_stateBit (n : Nat) (α : ℝ) (b : Bool) :
    Exact ((stateBit b).compose (xSpider 1 n α))
      (scale (Real.sqrt 2 : ℂ)⁻¹ (xSpider 0 n (if b then Real.pi + α else α))) := by
  ext y x
  rw [compose_stateBit, denote_xSpider, denote_scale, denote_xSpider]
  simp only [xSpiderMatrix_eq_dirac, xSpiderDirac]
  cases b <;> simp [xSpiderDirac, xBasisAmplitude, hadamard_entry, constant, phase_add,
    Matrix.smul_apply] <;> ring

/-- Any phase equal to a Boolean sign prepares exactly that computational basis vector. -/
theorem xSpider_phase_state (α : ℝ) (b : Bool)
    (h : phase α = if b then -1 else 1) :
    Exact (xSpider 0 1 α) (scale (Real.sqrt 2 : ℂ) (stateBit b)) := by
  ext y x
  cases b <;> cases hy : y 0 <;>
    simp [denote_scale, Matrix.smul_apply, xSpider_zero_one, h, denote_stateBit, hy]
  all_goals field_simp
  all_goals ring_nf; norm_num [sqrtTwo_sq]

noncomputable def hadamardZXZ : ZX 1 1 :=
  ((zSpider 1 1 (Real.pi / 2)).compose (xSpider 1 1 (Real.pi / 2))).compose
    (zSpider 1 1 (Real.pi / 2))

/-- The unnormalized source Euler word differs from H by the explicit π/4 phase. -/
theorem denote_hadamardZXZ : hadamardZXZ.denote = phase (Real.pi / 4) • hadamards 1 := by
  have hp : phase (Real.pi / 4) =
      (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext y x
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [hadamardZXZ, denote_compose, Matrix.mul_apply, sum_register_one,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, hadamard_entry,
      zSpiderMatrix, register_one_eq_constant_iff, constant, phase_half_pi,
      Matrix.smul_apply, hp, hy, hx, invSqrtTwo_as_div] <;>
    ring_nf <;> norm_num [sqrtTwo_sq, Complex.I_sq] <;> ring

theorem box_decomposition_ZXZ :
    Exact box (scale ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) hadamardZXZ) := by
  rw [Exact, denote_scale, denote_hadamardZXZ, denote_box, smul_smul]
  have hp : phase (Real.pi / 4) =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp
    linear_combination (1 + Complex.I) * sqrtTwo_sq
  rw [hp]
  have hc : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) *
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) = 1 := by
    field_simp
    ring_nf
    norm_num [sqrtTwo_sq, Complex.I_sq]
  rw [hc, one_smul]

end ZX
end VyZX
