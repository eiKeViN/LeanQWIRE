/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Real-angle one-qubit rotations

The `U3` convention is the source SQIR `U_R` convention, with no discarded global phase.
Its entries are explicit and its factors reuse the shared phase-shift matrices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Qubit

/-- Rotation around Y with its full SU(2) phase convention. -/
noncomputable def rotationY (θ : ℝ) : Matrix.unitaryGroup Qubit ℂ :=
  ⟨!![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
      (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Matrix.mul_apply, Fin.sum_univ_two,
        ← Complex.ofReal_mul, ← pow_two] <;> ring_nf
    all_goals norm_cast
    all_goals first | exact Real.cos_sq_add_sin_sq _ | exact Real.sin_sq_add_cos_sq _⟩

@[simp] theorem rotationY_zero : rotationY 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotationY]

@[simp] theorem rotationY_add (θ φ : ℝ) :
    rotationY (θ + φ) = rotationY θ * rotationY φ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotationY, add_div,
      Real.cos_add, Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul] <;> ring

@[simp] theorem rotationY_neg (θ : ℝ) : rotationY (-θ) = (rotationY θ)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← rotationY_add, neg_add_cancel, rotationY_zero]

/-- Source SQIR's general one-qubit `U_R θ φ lam`, also known as U3. -/
noncomputable def U3 (θ φ lam : ℝ) : Matrix.unitaryGroup Qubit ℂ :=
  phase φ * rotationY θ * phase lam

@[simp] theorem U3_zero_zero (θ φ lam : ℝ) :
    (U3 θ φ lam).val 0 0 = (Real.cos (θ / 2) : ℂ) := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, U3, phase, rotationY, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem U3_zero_one (θ φ lam : ℝ) :
    (U3 θ φ lam).val 0 1 =
      -Complex.exp ((lam : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, U3, phase, rotationY, Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp] theorem U3_one_zero (θ φ lam : ℝ) :
    (U3 θ φ lam).val 1 0 =
      Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, U3, phase, rotationY, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem U3_one_one (θ φ lam : ℝ) :
    (U3 θ φ lam).val 1 1 =
      Complex.exp (((φ + lam : ℝ) : ℂ) * Complex.I) * (Real.cos (θ / 2) : ℂ) := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, U3, phase, rotationY, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

private theorem phase_neg_eq_inv (θ : ℝ) : phase (-θ) = (phase θ)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← phase_add, neg_add_cancel, phase_zero]

/-- Inverting U3 exchanges and negates the two phase angles as well as negating θ. -/
theorem U3_inverse (θ φ lam : ℝ) : (U3 θ φ lam)⁻¹ = U3 (-θ) (-lam) (-φ) := by
  simp only [U3, mul_inv_rev, phase_neg_eq_inv, rotationY_neg, mul_assoc]

/-- A zero polar angle is the source phase-shift convention. -/
@[simp] theorem U3_phase (a : ℝ) : U3 0 0 a = phase a := by simp [U3]

@[simp] theorem U3_X : U3 Real.pi 0 Real.pi = X := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X]

@[simp] theorem U3_Y : U3 Real.pi (Real.pi / 2) (Real.pi / 2) = Y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y]

@[simp] theorem U3_Ry (θ : ℝ) : U3 θ 0 0 = rotationY θ := by simp [U3]

@[simp] theorem U3_H : U3 (Real.pi / 2) 0 Real.pi = H := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  all_goals
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv] using
      congrArg Complex.ofReal (Real.sqrt_div_self (x := 2))

/-- A scalar phase, expressed using only phase shifts and X rather than quotienting it away. -/
noncomputable def globalPhase (θ : ℝ) : Matrix.unitaryGroup Qubit ℂ :=
  phase θ * X * phase θ * X

/-- The full scalar is retained in the amplitude matrix. -/
theorem globalPhase_val (θ : ℝ) :
    (globalPhase θ).val = Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix Qubit Qubit ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, globalPhase, phase, X, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem globalPhase_zero : globalPhase 0 = 1 := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, globalPhase]

@[simp] theorem globalPhase_add (θ φ : ℝ) :
    globalPhase (θ + φ) = globalPhase θ * globalPhase φ := by
  apply Subtype.ext
  simp only [Matrix.UnitaryGroup.mul_val, globalPhase_val, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  simp [smul_smul, mul_comm]

@[simp] theorem globalPhase_neg (θ : ℝ) : globalPhase (-θ) = (globalPhase θ)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← globalPhase_add, neg_add_cancel, globalPhase_zero]

/-- Scalar phases commute with every one-qubit unitary, without changing its entries. -/
theorem globalPhase_commute (θ : ℝ) (U : Matrix.unitaryGroup Qubit ℂ) :
    Commute (globalPhase θ) U := by
  apply Subtype.ext
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, globalPhase_val]

/-- X reverses the Y rotation angle exactly, with no scalar correction. -/
theorem X_rotationY_X (θ : ℝ) : X * rotationY θ * X = rotationY (-θ) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, X, rotationY, neg_div]

/-- Reversing a phase shift under X requires its scalar phase as well. -/
theorem X_phase_X (θ : ℝ) : X * phase θ * X = globalPhase θ * phase (-θ) := by
  apply Subtype.ext
  simp only [Matrix.UnitaryGroup.mul_val, globalPhase_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, X, phase, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_neg,
      Complex.exp_ne_zero, Matrix.vecMul, dotProduct]

/-- The zero-control branch of the native six-gate CU decomposition is identity. -/
theorem CU_false (θ φ lam : ℝ) :
    U3 (θ / 2) φ 0 * U3 (-θ / 2) 0 (-(φ + lam) / 2) * phase ((lam - φ) / 2) = 1 := by
  unfold U3
  simp only [phase_zero, mul_one, one_mul]
  rw [show -θ / 2 = -(θ / 2) by ring]
  rw [rotationY_neg]
  simp only [mul_assoc]
  rw [← mul_assoc (rotationY (θ / 2)), mul_inv_cancel, one_mul,
    ← phase_add, ← phase_add]
  have h : φ + (-(φ + lam) / 2 + (lam - φ) / 2) = 0 := by ring
  rw [h, phase_zero]

/-- The one-control branch of the native six-gate CU decomposition is exactly U3. -/
theorem CU_true (θ φ lam : ℝ) :
    globalPhase ((lam + φ) / 2) *
      (U3 (θ / 2) φ 0 * X * U3 (-θ / 2) 0 (-(φ + lam) / 2) * X *
        phase ((lam - φ) / 2)) = U3 θ φ lam := by
  have hxy : X * rotationY (-θ / 2) = rotationY (θ / 2) * X := by
    calc
      X * rotationY (-θ / 2) = (X * rotationY (-θ / 2) * X) * X := by
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, mul_assoc, X_sq]
      _ = rotationY (θ / 2) * X := by rw [X_rotationY_X]; congr 2; ring
  have hangle : -(φ + lam) / 2 = -((lam + φ) / 2) := by ring
  have hsum : (lam + φ) / 2 + (lam - φ) / 2 = lam := by ring
  have hrot : rotationY (θ / 2) * rotationY (θ / 2) = rotationY θ := by
    rw [← rotationY_add]; congr 1; ring
  unfold U3
  simp only [phase_zero, mul_one, one_mul]
  calc
    _ = globalPhase ((lam + φ) / 2) *
        (phase φ * (rotationY (θ / 2) * rotationY (θ / 2)) *
          (X * phase (-(φ + lam) / 2) * X) * phase ((lam - φ) / 2)) := by
      calc
        _ = globalPhase ((lam + φ) / 2) *
          (phase φ * rotationY (θ / 2) * (X * rotationY (-θ / 2)) *
            phase (-(φ + lam) / 2) * X * phase ((lam - φ) / 2)) := by
          simp only [mul_assoc]
        _ = _ := by rw [hxy]; simp only [mul_assoc]
    _ = globalPhase ((lam + φ) / 2) *
        (phase φ * rotationY θ *
          (globalPhase (-((lam + φ) / 2)) * phase ((lam + φ) / 2)) *
          phase ((lam - φ) / 2)) := by
      rw [hrot, hangle, X_phase_X, neg_neg]
    _ = (globalPhase ((lam + φ) / 2) * globalPhase (-((lam + φ) / 2))) *
        (phase φ * rotationY θ * (phase ((lam + φ) / 2) * phase ((lam - φ) / 2))) := by
      calc
        _ = globalPhase ((lam + φ) / 2) *
          ((phase φ * rotationY θ) * globalPhase (-((lam + φ) / 2)) *
            (phase ((lam + φ) / 2) * phase ((lam - φ) / 2))) := by
          simp only [mul_assoc]
        _ = _ := by
          rw [← (globalPhase_commute (-((lam + φ) / 2)) (phase φ * rotationY θ)).eq]
          simp only [mul_assoc]
    _ = phase φ * rotationY θ * phase lam := by
      rw [globalPhase_neg, mul_inv_cancel, one_mul, ← phase_add, hsum]

end Qubit
