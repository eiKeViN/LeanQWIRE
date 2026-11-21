/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Arbitrary single-qubit phase gates -/

@[expose] public section

namespace Qubit

/-- The phase convention `diag(1, exp(i θ))`, retaining the phase of the zero basis state. -/
noncomputable def phase (θ : ℝ) : Matrix.unitaryGroup Qubit ℂ :=
  ⟨Matrix.diagonal (fun q : Qubit => if q = 0 then 1 else
      Complex.exp ((θ : ℂ) * Complex.I)), by
    apply Matrix.diagonal_mem_unitary.mpr
    rw [Pi.mem_unitary_iff]
    intro q
    fin_cases q
    · simp
    · change Complex.exp ((θ : ℂ) * Complex.I) ∈ unitary ℂ
      rw [Unitary.mem_iff]
      constructor
      · change (starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp ((θ : ℂ) * Complex.I) = 1
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp
      · change Complex.exp ((θ : ℂ) * Complex.I) *
          (starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I))) = 1
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp⟩

@[simp] theorem phase_zero_zero (θ : ℝ) : (phase θ).val 0 0 = 1 := by
  simp [phase]

@[simp] theorem phase_one_one (θ : ℝ) :
    (phase θ).val 1 1 = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [phase]

@[simp] theorem phase_zero_one (θ : ℝ) : (phase θ).val 0 1 = 0 := by
  simp [phase]

@[simp] theorem phase_one_zero (θ : ℝ) : (phase θ).val 1 0 = 0 := by
  simp [phase]

@[simp] theorem phase_zero : phase 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase]

/-- Consecutive phase gates add their angles. -/
theorem phase_add (θ φ : ℝ) : phase (θ + φ) = phase θ * phase φ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A controlled unitary with a Boolean control index and an arbitrary finite target index. -/
def booleanControllize (U : Matrix.unitaryGroup A ℂ) : Matrix.unitaryGroup (Bool × A) ℂ :=
  let e : (Bool × A) ≃ (Fin 2 × A) :=
    Equiv.prodCongr finTwoEquiv.symm (Equiv.refl A)
  ⟨(controllize U).val.submatrix e e,
    Matrix.submatrix_equiv_mem_unitary.mpr (controllize U).property⟩

@[simp] theorem booleanControllize_false_false (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (booleanControllize U).val (false, i) (false, j) = (1 : Matrix A A ℂ) i j := rfl

@[simp] theorem booleanControllize_false_true (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (booleanControllize U).val (false, i) (true, j) = 0 := rfl

@[simp] theorem booleanControllize_true_false (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (booleanControllize U).val (true, i) (false, j) = 0 := rfl

@[simp] theorem booleanControllize_true_true (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (booleanControllize U).val (true, i) (true, j) = U.val i j := rfl

/-- Boolean control preserves multiplication of the target unitaries. -/
theorem booleanControllize_mul (U V : Matrix.unitaryGroup A ℂ) :
    booleanControllize (U * V) = booleanControllize U * booleanControllize V := by
  apply Subtype.ext
  change ((controllize (U * V)).val.submatrix _ _) = _
  rw [← controllize_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

@[simp] theorem booleanControllize_one : booleanControllize (1 : Matrix.unitaryGroup A ℂ) = 1 := by
  apply Subtype.ext
  change (controllize (1 : Matrix.unitaryGroup A ℂ)).val.submatrix
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl A))
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl A)) = 1
  rw [controllize_one]
  exact Matrix.submatrix_one_equiv _

/-- Taking adjoints commutes with adding a coherent Boolean control. -/
@[simp] theorem booleanControllize_inv (U : Matrix.unitaryGroup A ℂ) :
    booleanControllize U⁻¹ = (booleanControllize U)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← booleanControllize_mul, inv_mul_cancel, booleanControllize_one]

end Qubit
