/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuantumInfo.States.Pure.Qubit

/-! # Exact single-qubit operator expansion in I, X, Z, XZ

These coefficients apply to every complex matrix. For a unitary, their squared
norms sum to one. Using XZ instead of Y keeps the coherent syndrome coefficients
free of an implicit imaginary phase.
-/

@[expose] public section
namespace Qubit

noncomputable def pauliI (U : Matrix Qubit Qubit ℂ) : ℂ := (U 0 0 + U 1 1) / 2
noncomputable def pauliX (U : Matrix Qubit Qubit ℂ) : ℂ := (U 0 1 + U 1 0) / 2
noncomputable def pauliZ (U : Matrix Qubit Qubit ℂ) : ℂ := (U 0 0 - U 1 1) / 2
noncomputable def pauliXZ (U : Matrix Qubit Qubit ℂ) : ℂ := (U 1 0 - U 0 1) / 2

/-- Exact operator identity, without quotienting by a scalar phase. -/
theorem pauli_expansion (U : Matrix Qubit Qubit ℂ) :
    U = pauliI U • 1 + pauliX U • X.val + pauliZ U • Z.val +
      pauliXZ U • (X.val * Z.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliI, pauliX, pauliZ, pauliXZ, X, Z] <;> ring

/-- The coefficient norm is half the squared Frobenius norm. -/
theorem pauli_normSq (U : Matrix Qubit Qubit ℂ) :
    Complex.normSq (pauliI U) + Complex.normSq (pauliX U) +
      Complex.normSq (pauliZ U) + Complex.normSq (pauliXZ U) =
        (Complex.normSq (U 0 0) + Complex.normSq (U 0 1) +
          Complex.normSq (U 1 0) + Complex.normSq (U 1 1)) / 2 := by
  simp [pauliI, pauliX, pauliZ, pauliXZ, Complex.normSq_apply]
  ring

/-- A unitary single-qubit error has normalized Pauli coefficients. -/
theorem pauli_normSq_unitary (U : Matrix.unitaryGroup Qubit ℂ) :
    Complex.normSq (pauliI U.val) + Complex.normSq (pauliX U.val) +
      Complex.normSq (pauliZ U.val) + Complex.normSq (pauliXZ U.val) = 1 := by
  have hcol (j : Qubit) : Complex.normSq (U.val 0 j) + Complex.normSq (U.val 1 j) = 1 := by
    have h := congrArg (fun M : Matrix Qubit Qubit ℂ => (M j j).re) U.property.1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.normSq_apply] using h
  rw [pauli_normSq]
  linarith [hcol 0, hcol 1]

end Qubit
