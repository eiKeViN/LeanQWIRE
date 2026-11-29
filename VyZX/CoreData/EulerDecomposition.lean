/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.SemanticCore
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

/-! # Exact Euler parameters for every two-dimensional unitary

The complex argument is Mathlib's total argument, whose value at zero is zero.
No nonzero-entry premise excludes diagonal or antidiagonal matrices. Determinant
normalization removes only a unit-modulus scalar; the scalar is restored explicitly.
-/
@[expose] public section
namespace VyZX
open scoped Matrix

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Balanced ZXZ matrix in the source's chronological order γ, β, α. -/
noncomputable def balancedEulerMatrix (α β γ : ℝ) : QubitMatrix :=
  !![phase (α + γ) * Real.cos β, Complex.I * phase (α - γ) * Real.sin β;
     Complex.I * phase (-α + γ) * Real.sin β, phase (-α - γ) * Real.cos β]

theorem phase_arg_norm (z : ℂ) : phase (Complex.arg z) * (‖z‖ : ℂ) = z := by
  simpa only [phase, mul_comm] using Complex.norm_mul_exp_arg_mul_I z

theorem unitary_det_norm {A : QubitMatrix} (hA : Aᴴ * A = 1) : ‖A.det‖ = 1 := by
  have hd := congrArg Matrix.det hA
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  have hr := congrArg Complex.re hd
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.one_re] at hr
  nlinarith [norm_nonneg A.det]

theorem unitary_row_norm {A : QubitMatrix} (hA : Aᴴ * A = 1) :
    ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 = 1 := by
  have hh : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  have he := congrArg (fun B : QubitMatrix => B 0 0) hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.star_def, Complex.mul_conj', Complex.add_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] using hr

/-- A determinant-one unitary is determined by its first row. -/
theorem specialUnitary_first_row {A : QubitMatrix} (hA : Aᴴ * A = 1)
    (hd : A.det = 1) :
    A = !![A 0 0, A 0 1; -star (A 0 1), star (A 0 0)] := by
  have hi : Aᴴ = A.adjugate := by
    rw [← Matrix.inv_eq_left_inv hA, Matrix.inv_def, hd]
    simp
  have hc := congrArg (fun B : QubitMatrix => B 0 1) hi
  have hd' := congrArg (fun B : QubitMatrix => B 0 0) hi
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc hd'
  have hc' := congrArg star hc
  simp only [star_star, star_neg] at hc'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc', hd']

/-- The source's balanced angles; their expressions remain meaningful when either entry is zero. -/
noncomputable def specialEulerAlpha (A : QubitMatrix) : ℝ :=
  (Complex.arg (A 0 0) + Complex.arg (A 0 1) - Real.pi / 2) / 2

noncomputable def specialEulerBeta (A : QubitMatrix) : ℝ := Real.arccos ‖A 0 0‖

noncomputable def specialEulerGamma (A : QubitMatrix) : ℝ :=
  Complex.arg (A 0 0) - specialEulerAlpha A

/-- Exact balanced Euler decomposition, including both zero-entry branches. -/
theorem specialUnitary_euler {A : QubitMatrix} (hA : Aᴴ * A = 1)
    (hd : A.det = 1) :
    A = balancedEulerMatrix (specialEulerAlpha A) (specialEulerBeta A)
      (specialEulerGamma A) := by
  have hn := unitary_row_norm hA
  have ha : ‖A 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖A 0 1‖, norm_nonneg (A 0 0)]
  have hc : Real.cos (specialEulerBeta A) = ‖A 0 0‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (A 0 0)]) ha
  have hs : Real.sin (specialEulerBeta A) = ‖A 0 1‖ := by
    rw [specialEulerBeta, Real.sin_arccos]
    have he : 1 - ‖A 0 0‖ ^ 2 = ‖A 0 1‖ ^ 2 := by linarith
    rw [he, Real.sqrt_sq (norm_nonneg _)]
  have hp : specialEulerAlpha A + specialEulerGamma A = Complex.arg (A 0 0) := by
    unfold specialEulerGamma
    ring
  have hq : Real.pi / 2 + (specialEulerAlpha A - specialEulerGamma A) =
      Complex.arg (A 0 1) := by
    unfold specialEulerGamma specialEulerAlpha
    ring
  have hi : phase (Real.pi / 2) = Complex.I := by simp [phase]
  have haa : phase (specialEulerAlpha A + specialEulerGamma A) *
      (Real.cos (specialEulerBeta A) : ℂ) = A 0 0 := by
    rw [hp, hc, phase_arg_norm]
  have hbb : Complex.I * phase (specialEulerAlpha A - specialEulerGamma A) *
      (Real.sin (specialEulerBeta A) : ℂ) = A 0 1 := by
    rw [← hi, ← phase_add, hq, hs, phase_arg_norm]
  have hcc : Complex.I * phase (-specialEulerAlpha A + specialEulerGamma A) *
      (Real.sin (specialEulerBeta A) : ℂ) = -star (A 0 1) := by
    rw [← hbb]
    have he : -specialEulerAlpha A + specialEulerGamma A =
        -(specialEulerAlpha A - specialEulerGamma A) := by ring
    rw [he, phase_neg]
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hdd : phase (-specialEulerAlpha A - specialEulerGamma A) *
      (Real.cos (specialEulerBeta A) : ℂ) = star (A 0 0) := by
    rw [← haa]
    have he : -specialEulerAlpha A - specialEulerGamma A =
        -(specialEulerAlpha A + specialEulerGamma A) := by ring
    rw [he, phase_neg]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  calc
    A = !![A 0 0, A 0 1; -star (A 0 1), star (A 0 0)] := specialUnitary_first_row hA hd
    _ = _ := by simp only [balancedEulerMatrix, haa, hbb, hcc, hdd]

/-- Half the determinant phase, used to normalize a general unitary to determinant one. -/
noncomputable def determinantHalfPhase (A : QubitMatrix) : ℝ := Complex.arg A.det / 2

noncomputable def specialNormalize (A : QubitMatrix) : QubitMatrix :=
  phase (-determinantHalfPhase A) • A

theorem specialNormalize_unitary {A : QubitMatrix} (hA : Aᴴ * A = 1) :
    (specialNormalize A)ᴴ * specialNormalize A = 1 := by
  simp only [specialNormalize, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hA, ← phase_neg, ← phase_add]
  simp

theorem specialNormalize_det {A : QubitMatrix} (hA : Aᴴ * A = 1) :
    (specialNormalize A).det = 1 := by
  have hp : phase (Complex.arg A.det) = A.det := by
    simpa only [unitary_det_norm hA, Complex.ofReal_one, mul_one] using phase_arg_norm A.det
  rw [specialNormalize, Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [← hp, pow_two, ← phase_add, ← phase_add]
  have he : -determinantHalfPhase A + -determinantHalfPhase A + Complex.arg A.det = 0 := by
    unfold determinantHalfPhase
    ring
  rw [he, phase_zero]

theorem specialNormalize_recover (A : QubitMatrix) :
    phase (determinantHalfPhase A) • specialNormalize A = A := by
  simp only [specialNormalize, smul_smul, ← phase_add, add_neg_cancel, phase_zero, one_smul]

/-- Canonical exact-real parameters of the source ZXZ decomposition. -/
structure EulerAngles where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  delta : ℝ

noncomputable def eulerAngles (A : QubitMatrix) : EulerAngles :=
  let B := specialNormalize A
  let α := Real.pi / 2 - Complex.arg (B 0 0) - Complex.arg (B 0 1)
  let β := -2 * Real.arccos ‖B 0 0‖
  let γ := -α - 2 * Complex.arg (B 0 0)
  ⟨α, β, γ, determinantHalfPhase A - (α + β + γ) / 2⟩

theorem eulerAngles_alpha (A : QubitMatrix) :
    (eulerAngles A).alpha = -2 * specialEulerAlpha (specialNormalize A) := by
  simp only [eulerAngles, specialEulerAlpha]
  ring

theorem eulerAngles_beta (A : QubitMatrix) :
    (eulerAngles A).beta = -2 * specialEulerBeta (specialNormalize A) := rfl

theorem eulerAngles_gamma (A : QubitMatrix) :
    (eulerAngles A).gamma = -2 * specialEulerGamma (specialNormalize A) := by
  simp only [eulerAngles, specialEulerGamma, specialEulerAlpha]
  ring

theorem eulerAngles_delta (A : QubitMatrix) :
    (eulerAngles A).delta = determinantHalfPhase A +
      specialEulerAlpha (specialNormalize A) + specialEulerBeta (specialNormalize A) +
        specialEulerGamma (specialNormalize A) := by
  simp only [eulerAngles, specialEulerGamma, specialEulerAlpha, specialEulerBeta]
  ring

/-- Every two-dimensional unitary has these balanced angles and this exact global phase. -/
theorem unitary_euler_balanced {A : QubitMatrix} (hA : Aᴴ * A = 1) :
    A = phase (determinantHalfPhase A) • balancedEulerMatrix
      (specialEulerAlpha (specialNormalize A)) (specialEulerBeta (specialNormalize A))
        (specialEulerGamma (specialNormalize A)) := by
  calc
    A = phase (determinantHalfPhase A) • specialNormalize A := (specialNormalize_recover A).symm
    _ = _ := congrArg (fun B : QubitMatrix => phase (determinantHalfPhase A) • B)
      (specialUnitary_euler (specialNormalize_unitary hA) (specialNormalize_det hA))

end VyZX
