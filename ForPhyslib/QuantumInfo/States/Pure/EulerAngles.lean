/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.Rotations
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic

/-! # Deterministic exact Euler synthesis of every one-qubit unitary

Polar arguments and one inverse cosine produce actual real U3 parameters. The singular diagonal
branch is explicit, and the global phase is retained. This is mathematical exact-real synthesis;
it does not assert an executable floating-point implementation of transcendental functions.
-/

@[expose] public section
namespace Qubit
set_option backward.isDefEq.respectTransparency false

/-- Three native U3 parameters and their essential scalar phase. -/
structure U3Angles where
  theta : ℝ
  phi : ℝ
  lam : ℝ
  phase : ℝ

/-- The synthesized object contains only native rotations and an explicit scalar-phase word. -/
noncomputable def U3Angles.matrix (p : U3Angles) : Matrix.unitaryGroup Qubit ℂ :=
  globalPhase p.phase * U3 p.theta p.phi p.lam

noncomputable def eulerU3 (U : Matrix.unitaryGroup Qubit ℂ) : U3Angles := by
  classical
  exact if U.val 1 0 = 0 then
    ⟨0,0,Complex.arg (U.val 1 1)-Complex.arg (U.val 0 0),Complex.arg (U.val 0 0)⟩
  else
    ⟨2*Real.arccos ‖U.val 0 0‖,Complex.arg (U.val 1 0)-Complex.arg (U.val 0 0),
      Complex.arg (-U.val 0 1)-Complex.arg (U.val 0 0),Complex.arg (U.val 0 0)⟩

private theorem first_column_norm (U : Matrix.unitaryGroup Qubit ℂ) :
    ‖U.val 0 0‖^2+‖U.val 1 0‖^2=1 := by
  have h := congrArg (fun M : Matrix Qubit Qubit ℂ => (M 0 0).re)
    (Matrix.UnitaryGroup.star_mul_self U)
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.normSq_apply,Complex.sq_norm] at h ⊢
  nlinarith [h]

private theorem first_row_norm (U : Matrix.unitaryGroup Qubit ℂ) :
    ‖U.val 0 0‖^2+‖U.val 0 1‖^2=1 := by
  have h := congrArg (fun M : Matrix Qubit Qubit ℂ => (M 0 0).re)
    (Matrix.mem_unitaryGroup_iff.mp U.property)
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.normSq_apply,Complex.sq_norm] at h ⊢
  nlinarith [h]

private theorem column_orthogonal (U : Matrix.unitaryGroup Qubit ℂ) :
    star (U.val 0 0)*U.val 0 1+star (U.val 1 0)*U.val 1 1=0 := by
  have h := congrArg (fun M : Matrix Qubit Qubit ℂ => M 0 1)
    (Matrix.UnitaryGroup.star_mul_self U)
  simpa [Matrix.mul_apply,Fin.sum_univ_two] using h

private theorem second_column_norm (U : Matrix.unitaryGroup Qubit ℂ) :
    ‖U.val 0 1‖^2+‖U.val 1 1‖^2=1 := by
  have h := congrArg (fun M : Matrix Qubit Qubit ℂ => (M 1 1).re)
    (Matrix.UnitaryGroup.star_mul_self U)
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.normSq_apply,Complex.sq_norm] at h ⊢
  nlinarith [h]

private theorem offdiagonal_norm (U : Matrix.unitaryGroup Qubit ℂ) :
    ‖U.val 0 1‖ = ‖U.val 1 0‖ := by
  have h₁ := first_column_norm U
  have h₂ := first_row_norm U
  nlinarith [norm_nonneg (U.val 0 1),norm_nonneg (U.val 1 0)]

private theorem upper_norm_le_one (U : Matrix.unitaryGroup Qubit ℂ) :
    ‖U.val 0 0‖ ≤ 1 := by
  have h := first_column_norm U
  nlinarith [sq_nonneg ‖U.val 1 0‖,norm_nonneg (U.val 0 0)]

private theorem polar_cos (U : Matrix.unitaryGroup Qubit ℂ) :
    Real.cos ((2*Real.arccos ‖U.val 0 0‖)/2) = ‖U.val 0 0‖ := by
  rw [show 2*Real.arccos ‖U.val 0 0‖/2 = Real.arccos ‖U.val 0 0‖ by ring]
  exact Real.cos_arccos (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (norm_nonneg _))
    (upper_norm_le_one U)

private theorem polar_sin (U : Matrix.unitaryGroup Qubit ℂ) :
    Real.sin ((2*Real.arccos ‖U.val 0 0‖)/2) = ‖U.val 1 0‖ := by
  rw [show 2*Real.arccos ‖U.val 0 0‖/2 = Real.arccos ‖U.val 0 0‖ by ring,
    Real.sin_arccos]
  have h : 1-‖U.val 0 0‖^2 = ‖U.val 1 0‖^2 := by linarith [first_column_norm U]
  rw [h,Real.sqrt_sq (norm_nonneg _)]

private theorem unitary_eq_of_three (U V : Matrix.unitaryGroup Qubit ℂ)
    (hc : U.val 1 0 ≠ 0) (h00 : U.val 0 0=V.val 0 0)
    (h01 : U.val 0 1=V.val 0 1) (h10 : U.val 1 0=V.val 1 0) : U=V := by
  have hU := column_orthogonal U
  have hV := column_orthogonal V
  rw [←h00,←h01,←h10] at hV
  have hd : U.val 1 1=V.val 1 1 := by
    apply mul_left_cancel₀ (star_ne_zero.mpr hc)
    linear_combination hU-hV
  apply Matrix.UnitaryGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact hd

private noncomputable def cis (a : ℝ) : ℂ := Complex.exp ((a : ℂ)*Complex.I)

private theorem cis_cancel (a b : ℝ) : cis a * cis (b-a) = cis b := by
  unfold cis
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem polar (z : ℂ) : cis (Complex.arg z)*(‖z‖ : ℂ)=z := by
  simpa only [cis,mul_comm] using Complex.norm_mul_exp_arg_mul_I z

private theorem polar_unit (z : ℂ) (h : ‖z‖=1) : cis (Complex.arg z)=z := by
  simpa only [h,Complex.ofReal_one,mul_one] using polar z

private theorem scalar_entry (p : U3Angles) (i j : Qubit) :
    p.matrix.val i j = cis p.phase * (U3 p.theta p.phi p.lam).val i j := by
  simp [U3Angles.matrix,globalPhase_val,cis]

/-- The explicit polar-entry algorithm synthesizes every two-dimensional unitary exactly. -/
theorem eulerU3_matrix (U : Matrix.unitaryGroup Qubit ℂ) : (eulerU3 U).matrix=U := by
  classical
  by_cases hc : U.val 1 0=0
  · have ha : ‖U.val 0 0‖=1 := by
      have h := first_column_norm U
      rw [hc,norm_zero] at h
      nlinarith [norm_nonneg (U.val 0 0)]
    have hb : U.val 0 1=0 := by
      apply norm_eq_zero.mp
      rw [offdiagonal_norm U,hc,norm_zero]
    have hd : ‖U.val 1 1‖=1 := by
      have h := second_column_norm U
      rw [hb,norm_zero] at h
      nlinarith [norm_nonneg (U.val 1 1)]
    simp only [eulerU3,hc,↓reduceIte]
    apply Matrix.UnitaryGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [scalar_entry]
    · change cis (Complex.arg (U.val 0 0))*
        (U3 0 0 (Complex.arg (U.val 1 1)-Complex.arg (U.val 0 0))).val 0 0=U.val 0 0
      simp only [U3_zero_zero,zero_div,Real.cos_zero,Complex.ofReal_one,mul_one]
      exact polar_unit _ ha
    · change cis (Complex.arg (U.val 0 0))*
        (U3 0 0 (Complex.arg (U.val 1 1)-Complex.arg (U.val 0 0))).val 0 1=U.val 0 1
      simp only [U3_zero_one,zero_div,Real.sin_zero,Complex.ofReal_zero,mul_zero,hb]
    · change cis (Complex.arg (U.val 0 0))*
        (U3 0 0 (Complex.arg (U.val 1 1)-Complex.arg (U.val 0 0))).val 1 0=U.val 1 0
      simp only [U3_one_zero,zero_div,Real.sin_zero,Complex.ofReal_zero,mul_zero,hc]
    · change cis (Complex.arg (U.val 0 0))*
        (U3 0 0 (Complex.arg (U.val 1 1)-Complex.arg (U.val 0 0))).val 1 1=U.val 1 1
      simp only [U3_one_one,zero_add,zero_div,Real.cos_zero,Complex.ofReal_one,mul_one]
      change cis (Complex.arg (U.val 0 0))*cis
        (Complex.arg (U.val 1 1)-Complex.arg (U.val 0 0))=U.val 1 1
      rw [cis_cancel,polar_unit _ hd]
  · let p : U3Angles := ⟨2*Real.arccos ‖U.val 0 0‖,
        Complex.arg (U.val 1 0)-Complex.arg (U.val 0 0),
        Complex.arg (-U.val 0 1)-Complex.arg (U.val 0 0),Complex.arg (U.val 0 0)⟩
    have h00 : U.val 0 0=p.matrix.val 0 0 := by
      rw [scalar_entry,U3_zero_zero]
      change U.val 0 0=cis (Complex.arg (U.val 0 0))*
        (Real.cos (2*Real.arccos ‖U.val 0 0‖/2) : ℂ)
      rw [polar_cos,polar]
    have h10 : U.val 1 0=p.matrix.val 1 0 := by
      rw [scalar_entry,U3_one_zero]
      change U.val 1 0=cis (Complex.arg (U.val 0 0))*
        (cis (Complex.arg (U.val 1 0)-Complex.arg (U.val 0 0))*
          (Real.sin (2*Real.arccos ‖U.val 0 0‖/2) : ℂ))
      rw [polar_sin,←mul_assoc,cis_cancel,polar]
    have h01 : U.val 0 1=p.matrix.val 0 1 := by
      rw [scalar_entry,U3_zero_one]
      change U.val 0 1=cis (Complex.arg (U.val 0 0))*
        (-cis (Complex.arg (-U.val 0 1)-Complex.arg (U.val 0 0))*
          (Real.sin (2*Real.arccos ‖U.val 0 0‖/2) : ℂ))
      rw [polar_sin,←offdiagonal_norm U]
      calc
        _ = -(cis (Complex.arg (-U.val 0 1))*(‖-U.val 0 1‖ : ℂ)) := by rw [polar,neg_neg]
        _ = _ := by rw [norm_neg,←cis_cancel (Complex.arg (U.val 0 0))]; ring
    have hp := unitary_eq_of_three U p.matrix hc h00 h01 h10
    simpa only [eulerU3,hc,↓reduceIte] using hp.symm

/-- Exact Euler equality, with an actual scalar-phase gate word rather than a quotient. -/
theorem eulerU3_correct (U : Matrix.unitaryGroup Qubit ℂ) :
    U=globalPhase (eulerU3 U).phase * U3 (eulerU3 U).theta (eulerU3 U).phi (eulerU3 U).lam :=
  (eulerU3_matrix U).symm

/-- The scalar-valued matrix contract explicitly identifies the retained unit-modulus phase. -/
theorem eulerU3_val (U : Matrix.unitaryGroup Qubit ℂ) :
    U.val = Complex.exp (((eulerU3 U).phase : ℂ)*Complex.I) •
      (U3 (eulerU3 U).theta (eulerU3 U).phi (eulerU3 U).lam).val := by
  simpa only [Matrix.UnitaryGroup.mul_val,globalPhase_val,Matrix.smul_mul,Matrix.one_mul] using
    congrArg Subtype.val (eulerU3_correct U)

theorem eulerU3_phase_norm (U : Matrix.unitaryGroup Qubit ℂ) :
    ‖Complex.exp (((eulerU3 U).phase : ℂ)*Complex.I)‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

noncomputable def composeU3 (θ1 φ1 lam1 θ2 φ2 lam2 : ℝ) : U3Angles :=
  eulerU3 (U3 θ2 φ2 lam2 * U3 θ1 φ1 lam1)

/-- First apply the first U3, then the second: synthesis preserves the full product matrix. -/
theorem composeU3_correct (θ1 φ1 lam1 θ2 φ2 lam2 : ℝ) :
    U3 θ2 φ2 lam2 * U3 θ1 φ1 lam1 =
      globalPhase (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).phase *
        U3 (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).theta
          (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).phi
          (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).lam :=
  eulerU3_correct _

theorem composeU3_val (θ1 φ1 lam1 θ2 φ2 lam2 : ℝ) :
    (U3 θ2 φ2 lam2 * U3 θ1 φ1 lam1).val =
      Complex.exp (((composeU3 θ1 φ1 lam1 θ2 φ2 lam2).phase : ℂ)*Complex.I) •
        (U3 (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).theta
          (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).phi
          (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).lam).val :=
  eulerU3_val _

end Qubit
