/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Matrix
public import Mathlib.Tactic.NormNum

/-!
# Matrix-model consumers

The clients exercise arbitrary rectangular composition and tensor coordinates,
closed structural laws, zero dimensions and the standard block diagonal.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Tests.ViCAR.Matrices

open CategoryTheory MonoidalCategory
open _root_.ViCAR _root_.ViCAR.MatrixModel
open scoped Kronecker Classical

attribute [local instance] Mat.kroneckerMonoidal Mat.kroneckerSymmetric

/-- Rectangular matrix multiplication uses the source's left-first order. -/
theorem rectangular_comp (A : Matrix (Fin 2) (Fin 3) ℤ)
    (B : Matrix (Fin 3) (Fin 5) ℤ) :
    ofMatrix A ≫ ofMatrix B = ofMatrix (A * B) := by
  exact ofMatrix_comp A B

/-- A concrete nonunitary row/column composition has the expected amplitude. -/
theorem nonunitary_amplitude :
    (ofMatrix (![![2, 3]] : Matrix (Fin 1) (Fin 2) ℤ) ≫
      ofMatrix (![![5], ![7]] : Matrix (Fin 2) (Fin 1) ℤ)) (0 : Fin 1) (0 : Fin 1) = 31 := by
  rw [ofMatrix_comp]
  norm_num [ofMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Zero-dimensional intermediate spaces compose to the zero matrix. -/
theorem empty_intermediate (A : Matrix (Fin 2) (Fin 0) ℤ)
    (B : Matrix (Fin 0) (Fin 3) ℤ) : ofMatrix A ≫ ofMatrix B = 0 := by
  rw [ofMatrix_comp]
  ext i j
  simp [ofMatrix, Matrix.mul_apply]
  rfl

/-- The flattening comparison is valid for ordinary rectangular nonunitary inputs. -/
example (A : Matrix (Fin 2) (Fin 3) ℤ) (B : Matrix (Fin 4) (Fin 5) ℤ) :
    (Mat.tensorHom A B : Mat.tensorObj (ofDim ℤ 2) (ofDim ℤ 4) ⟶
        Mat.tensorObj (ofDim ℤ 3) (ofDim ℤ 5)) ≫ (tensorDimIso 3 5).hom =
      (tensorDimIso 2 4).hom ≫ ofMatrix (tensorFinite A B) :=
  tensorDimIso_naturality A B

/-- Tensoring an empty-row factor still has the expected empty rectangular shape. -/
example (A : Matrix (Fin 0) (Fin 3) ℤ) (B : Matrix (Fin 2) (Fin 5) ℤ) :
    tensorFinite A B = (0 : Matrix (Fin (0*2)) (Fin (3*5)) ℤ) := by
  ext i
  exact Fin.elim0 i

/-- Flat associativity retains the source's explicit multiplication cast. -/
example (i : (Fin 2 × Fin 3) × Fin 4) :
    finProdFinEquiv (i.1.1, finProdFinEquiv (i.1.2, i.2)) =
      Fin.cast (Nat.mul_assoc 2 3 4) (finProdFinEquiv (finProdFinEquiv i.1, i.2)) :=
  flatten_assoc 2 3 4 i

/-- All raw matrix symmetry and coherence obligations are discharged by the model. -/
example : SymmetricLaws (braidedData ℤ) := inferInstance

example (A B C D : Mat ℤ) :
    (α_ (A ⊗ B) C D).hom ≫ (α_ A B (C ⊗ D)).hom =
      ((α_ A B C).hom ▷ D) ≫ (α_ A (B ⊗ C) D).hom ≫
        (A ◁ (α_ B C D).hom) := by
  simpa only [Category.assoc] using (MonoidalCategory.pentagon A B C D).symm

/-- Empty and nonempty finite carriers satisfy the same structural symmetry theorem. -/
example :
    (β_ (ofDim ℤ 0) (ofDim ℤ 3)).hom ≫ (β_ (ofDim ℤ 3) (ofDim ℤ 0)).hom =
      𝟙 (ofDim ℤ 0 ⊗ ofDim ℤ 3) :=
  SymmetricCategory.symmetry _ _

/-- A lower-left entry is zero even when the bottom diagonal block is nonzero. -/
theorem standard_lower_left :
    directSum (0 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ)
      (.inr 0) (.inl 0) = 0 := rfl

/-- The block diagonal retains the bottom diagonal block. -/
theorem retained_lower_right :
    directSum (0 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ)
      (.inr 0) (.inr 0) = 1 := by
  simp [directSum]

end Tests.ViCAR.Matrices
