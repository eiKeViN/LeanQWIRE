/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Monoidal.Mat
public import ForMathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Block
public import ViCAR.Classes.Monoidal

/-!
# The finite matrix consumer

The model reuses native `Mat R`, with source-by-target matrices and left-first
composition. Natural dimensions are represented by `Fin n`; the product-index
Kronecker tensor is compared explicitly with flattened `Fin (n * m)` coordinates.
There are no positivity or invertibility assumptions on dimensions or morphisms.
-/

@[expose] public section

-- Native `Mat` is a synonym for finite index types.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

namespace ViCAR.MatrixModel

open CategoryTheory MonoidalCategory
open scoped Kronecker Classical

variable (R : Type u) [CommSemiring R]

/-- Raw finite matrices use actual equality of all in-bounds entries. -/
abbrev data : CategoryData (Mat R) := CategoryData.ofCategory (Mat R)

attribute [local instance] Mat.kroneckerMonoidal Mat.kroneckerSymmetric

/-- The concrete Kronecker operations, with all native coherence laws proved. -/
def monoidalData : MonoidalData (data R) := MonoidalData.ofCategory (Mat R)

instance monoidalLaws : MonoidalLaws (monoidalData R) :=
  MonoidalData.ofCategory_laws (Mat R)

/-- Product-index exchange, retaining its exact permutation matrix. -/
def braidedData : BraidedData (monoidalData R) := BraidedData.ofCategory (Mat R)

instance braidedLaws : BraidedLaws (braidedData R) :=
  BraidedData.ofCategory_laws (Mat R)

instance symmetricLaws : SymmetricLaws (braidedData R) :=
  BraidedData.ofCategory_symmetricLaws (Mat R)

section NaturalDimensions

variable {R : Type} [CommSemiring R]

/-- The ordinary natural-number dimension, including dimension zero. -/
def ofDim (R : Type) (n : Nat) : Mat R := FintypeCat.of (Fin n)

/-- Rectangular matrices are native morphisms without a representation conversion. -/
def ofMatrix {n m : Nat} (A : Matrix (Fin n) (Fin m) R) :
    ofDim R n ⟶ ofDim R m := A

@[simp] theorem ofMatrix_apply {n m : Nat} (A : Matrix (Fin n) (Fin m) R)
    (i : Fin n) (j : Fin m) : ofMatrix A i j = A i j := rfl

/-- Left-first composition has ordinary row-by-column matrix multiplication. -/
@[simp] theorem ofMatrix_comp {n m k : Nat} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin m) (Fin k) R) : ofMatrix A ≫ ofMatrix B = ofMatrix (A * B) :=
  @Mat.comp_eq_mul R _ (ofDim R n) (ofDim R m) (ofDim R k)
    (inferInstance : Fintype (Fin m)) (ofMatrix A) (ofMatrix B)

@[simp] theorem ofMatrix_id (n : Nat) :
    ofMatrix (1 : Matrix (Fin n) (Fin n) R) = 𝟙 (ofDim R n) := by
  ext i j
  change Fin n at i j
  simp [ofMatrix, Mat.id_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Flattening the two finite indices identifies the tensor with the multiplied dimension. -/
def tensorDimIso (n m : Nat) :
    Mat.tensorObj (ofDim R n) (ofDim R m) ≅ ofDim R (n * m) :=
  Mat.isoOfEquiv finProdFinEquiv

/-- Source-style Kronecker coordinates on multiplied natural dimensions. -/
def tensorFinite {n m p q : Nat} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) : Matrix (Fin (n*p)) (Fin (m*q)) R :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

@[simp] theorem tensorFinite_apply {n m p q : Nat} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) (i : Fin (n*p)) (j : Fin (m*q)) :
    tensorFinite A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Flattening is compatible with arbitrary rectangular Kronecker morphisms. -/
theorem tensorDimIso_naturality {n m p q : Nat}
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin p) (Fin q) R) :
    (Mat.tensorHom A B : Mat.tensorObj (ofDim R n) (ofDim R p) ⟶
        Mat.tensorObj (ofDim R m) (ofDim R q)) ≫ (tensorDimIso m q).hom =
      (tensorDimIso n p).hom ≫ ofMatrix (tensorFinite A B) := by
  simp only [tensorDimIso, Mat.isoOfEquiv, Mat.comp_equivHom, Mat.equivHom_comp_hom]
  ext i j
  change (A ⊗ₖ B) i (finProdFinEquiv.symm j) =
    (A ⊗ₖ B) (finProdFinEquiv.symm (finProdFinEquiv i)) (finProdFinEquiv.symm j)
  rw [Equiv.symm_apply_apply]

/-- Flattening associatively grouped indices differs only by the natural-number cast. -/
theorem flatten_assoc (n m p : Nat) (i : (Fin n × Fin m) × Fin p) :
    finProdFinEquiv (i.1.1, finProdFinEquiv (i.1.2, i.2)) =
      Fin.cast (Nat.mul_assoc n m p) (finProdFinEquiv (finProdFinEquiv i.1, i.2)) := by
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_left_comm]

/-- The standard block diagonal with zero off-diagonal blocks. -/
def directSum {n m p q : Nat} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) : Matrix (Fin n ⊕ Fin p) (Fin m ⊕ Fin q) R :=
  Matrix.fromBlocks A 0 0 B

@[simp] theorem directSum_inl_inr {n m p q : Nat} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) (i : Fin n) (j : Fin q) :
    directSum A B (.inl i) (.inr j) = 0 := rfl

@[simp] theorem directSum_inr_inl {n m p q : Nat} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) (i : Fin p) (j : Fin m) :
    directSum A B (.inr i) (.inl j) = 0 := rfl

end NaturalDimensions

end ViCAR.MatrixModel
