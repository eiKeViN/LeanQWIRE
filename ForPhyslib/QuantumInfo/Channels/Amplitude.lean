/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.Channels.Soundness

/-! # Rectangular amplitude matrices for basis selection

The upstream complete-positivity proof already constructs this rectangular Kraus operator.
These equalities expose that representation for compositional amplitude semantics.
-/

@[expose] public section

open scoped Matrix

namespace MatrixMap

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Rows of the identity selected by `f`; the resulting matrix may be rectangular. -/
def selectionMatrix (f : B → A) : Matrix B A ℂ :=
  (1 : Matrix A A ℂ).submatrix f _root_.id

omit [Fintype B] [DecidableEq B] in
/-- Basis selection has exactly one rectangular Kraus operator. -/
theorem submatrix_eq_conj (f : B → A) :
    submatrix ℂ f = conj (selectionMatrix f) := by
  ext1 ρ
  simp [selectionMatrix, ρ.submatrix_eq_mul_mul]

omit [Fintype A] [Fintype B] in
/-- Reversing a bijective wire route takes the conjugate transpose of its amplitude matrix. -/
theorem selectionMatrix_equiv_conjTranspose (e : A ≃ B) :
    (selectionMatrix e.symm)ᴴ = selectionMatrix e := by
  ext a b
  simp [selectionMatrix, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  by_cases h : b = e a
  · subst b
    simp
  · have h' : a ≠ e.symm b := by
      intro h'
      apply h
      simp [h']
    simp [h, h']

omit [Fintype A] in
/-- Selecting a single basis value is the adjoint of preparing that value. -/
theorem selectionMatrix_basis (b : A) :
    selectionMatrix (fun _ : Unit => b) = (Matrix.single b () 1 : Matrix A Unit ℂ)ᴴ := by
  ext u a
  cases u
  simp [selectionMatrix, Matrix.conjTranspose_apply, Matrix.single, Matrix.one_apply]

end MatrixMap
