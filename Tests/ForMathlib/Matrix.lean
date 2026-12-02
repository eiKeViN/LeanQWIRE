/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.LinearAlgebra.Matrix.Kronecker
public import ForMathlib.CategoryTheory.Monoidal.Mat
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.FinCases

/-!
# Independent matrix permutation and vectorization consumers

Rectangular matrix actions commute with exchanging the two vectorized coordinates.
A three-cycle distinguishes the two permutation-action directions; imaginary entries
distinguish bilinear trace contraction from the Hermitian inner product.
-/

@[expose] public section

namespace Tests.ForMathlib.Matrices

open Matrix Kronecker

/-- Reordering a rectangular linear matrix action also reorders its vectorized input. -/
theorem swap_vec_action (A : Matrix (Fin 2) (Fin 3) ℤ)
    (X : Matrix (Fin 3) (Fin 5) ℤ) (B : Matrix (Fin 4) (Fin 5) ℤ) :
    (Equiv.prodComm (Fin 2) (Fin 4)).toPEquiv.toMatrix *ᵥ
        ((B ⊗ₖ A) *ᵥ X.vec) =
      (A ⊗ₖ B) *ᵥ Xᵀ.vec := by
  rw [Matrix.mulVec_mulVec, Matrix.kronecker_swap_naturality,
    ← Matrix.mulVec_mulVec, PEquiv.toMatrix_toPEquiv_mulVec]
  rw [Matrix.vec_transpose]
  rfl

/-- The same naturality statement accepts an empty index type. -/
example (A : Matrix (Fin 0) (Fin 3) ℤ) (B : Matrix (Fin 2) (Fin 4) ℤ) :
    (Equiv.prodComm (Fin 0) (Fin 2)).toPEquiv.toMatrix * (B ⊗ₖ A) =
      (A ⊗ₖ B) * (Equiv.prodComm (Fin 3) (Fin 4)).toPEquiv.toMatrix :=
  Matrix.kronecker_swap_naturality A B

def cycle : Equiv.Perm (Fin 3) := finRotate 3

def values : Fin 3 → ℤ := ![2, 3, 5]

/-- Column-vector coordinates pull back along the permutation. -/
theorem cycle_mulVec : cycle.toPEquiv.toMatrix *ᵥ values = ![3, 5, 2] := by
  rw [PEquiv.toMatrix_toPEquiv_mulVec]
  funext i
  fin_cases i <;> rfl

/-- Row-vector coordinates pull back along the inverse; basis labels move forward. -/
theorem cycle_vecMul : values ᵥ* cycle.toPEquiv.toMatrix = ![5, 2, 3] := by
  rw [PEquiv.vecMul_toMatrix_toPEquiv]
  funext i
  fin_cases i <;> rfl

/-- Native vectorization recovers an actual rectangular left/right matrix action. -/
example (A : Matrix (Fin 2) (Fin 3) ℤ) (X : Matrix (Fin 3) (Fin 5) ℤ)
    (B : Matrix (Fin 4) (Fin 5) ℤ) :
    (B ⊗ₖ A) *ᵥ X.vec = (A * X * Bᵀ).vec :=
  Matrix.kronecker_mulVec_vec A X B

def imaginary : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Complex.I

/-- The source's transpose trace contraction is bilinear. -/
theorem imaginary_bilinear_contraction : imaginary.vec ⬝ᵥ imaginary.vec = -1 := by
  rw [Matrix.vec_dotProduct_vec]
  simp [imaginary, Matrix.trace, Matrix.mul_apply, Matrix.diag]

/-- Conjugating the first input instead gives a different, positive value. -/
theorem imaginary_hermitian_contraction :
    star imaginary.vec ⬝ᵥ imaginary.vec = 1 := by
  rw [Matrix.star_vec_dotProduct_vec]
  simp [imaginary, Matrix.trace, Matrix.mul_apply, Matrix.diag]

/-- A swapped Kronecker trace recovers the bilinear rectangular trace contraction. -/
example (A B : Matrix (Fin 2) (Fin 3) ℤ) :
    Matrix.trace ((Equiv.prodComm (Fin 2) (Fin 3)).toPEquiv.toMatrix * (Aᵀ ⊗ₖ B)) =
      Matrix.trace (Aᵀ * B) :=
  Matrix.trace_swap_kronecker B Aᵀ

/-- Trace contraction also includes a zero-dimensional intermediate space. -/
example (A : Matrix (Fin 2) (Fin 0) ℤ) (B : Matrix (Fin 0) (Fin 2) ℤ) :
    Matrix.trace ((A ⊗ₖ B) * (Equiv.prodComm (Fin 0) (Fin 2)).toPEquiv.toMatrix) =
      Matrix.trace (A * B) :=
  Matrix.trace_kronecker_swap A B

section CategoricalConsumer

open CategoryTheory MonoidalCategory

attribute [local instance] CategoryTheory.Mat.kroneckerMonoidal
  CategoryTheory.Mat.kroneckerSymmetric

/-- Two rectangular matrix actions can cross a spectator block after composing,
using the shared native tensor and braiding APIs. -/
example {A B C : CategoryTheory.Mat ℤ} (f : A ⟶ B) (g : B ⟶ C)
    (D : CategoryTheory.Mat ℤ) :
    ((f ⊗ₘ 𝟙 D) ≫ (g ⊗ₘ 𝟙 D)) ≫ (β_ C D).hom =
      (β_ A D).hom ≫ (𝟙 D ⊗ₘ (f ≫ g)) := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  exact BraidedCategory.braiding_naturality (f ≫ g) (𝟙 D)

end CategoricalConsumer

end Tests.ForMathlib.Matrices
