/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Matrix
public import VyZX.CoreData.Tensor
public import ForMathlib.Data.BitVec.OfFn

/-!
# Boolean tensor and output-first matrix conventions

TensorLean inputs index rows. Native VyZX matrices and the source Qlib convention instead
use output rows. The bridge transposes these two indices explicitly; numeric indices use
the existing most-significant-first Boolean-vector equivalence.
-/

@[expose] public section

namespace TensorLean.VyZXAdapter

open scoped BigOperators

/-- The complete Boolean selected domain, retaining its source enumeration order. -/
def boolDomain : Domain Bool := ⟨[false, true]⟩

theorem boolDomain_wellFormed : boolDomain.WellFormed := by
  simp [boolDomain, Domain.WellFormed]

@[simp] theorem supported (b : Bool) : boolDomain.Supported b := by
  cases b <;> simp [boolDomain, Domain.Supported]

@[simp] theorem supported_boundary (n : ℕ) (v : Boundary Bool n) :
    (boolDomain.power n).Supported v :=
  (boolDomain.supported_power n v).mpr (fun _ => supported _)

theorem sum_boundary {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Boundary Bool n → R) :
    (boolDomain.power n).sum f = ∑ v, f v := by
  rw [Domain.sum_eq_sum_support _ (boolDomain.wellFormed_power boolDomain_wellFormed n)]
  have hs : (boolDomain.power n).support = Finset.univ := by ext v; simp
  rw [hs]

/-- The output-first native matrix associated to an input-first tensor. -/
def matrixOfTensor {n m : ℕ} (t : Tensor Bool ℂ n m) : _root_.VyZX.Operator n m :=
  fun w v => t v w

/-- Transpose an output-first native matrix into the tensor convention. -/
def tensorOfMatrix {n m : ℕ} (M : _root_.VyZX.Operator n m) : Tensor Bool ℂ n m :=
  fun v w => M w v

@[simp] theorem matrixOfTensor_tensorOfMatrix {n m : ℕ} (M : _root_.VyZX.Operator n m) :
    matrixOfTensor (tensorOfMatrix M) = M := rfl

@[simp] theorem tensorOfMatrix_matrixOfTensor {n m : ℕ} (t : Tensor Bool ℂ n m) :
    tensorOfMatrix (matrixOfTensor t) = t := rfl

/-- Supported Boolean tensor equality is full native matrix equality. -/
theorem eqOn_iff_matrix_eq {n m : ℕ} (t s : Tensor Bool ℂ n m) :
    Tensor.EqOn boolDomain t s ↔ matrixOfTensor t = matrixOfTensor s := by
  constructor
  · intro h; funext w v; exact h v w (supported_boundary _ _) (supported_boundary _ _)
  · intro h v w _ _; exact congrFun (congrFun h w) v

/-- Selecting both Booleans leaves no unsupported boundary assignments. -/
theorem eqOn_iff_eq {n m : ℕ} (t s : Tensor Bool ℂ n m) :
    Tensor.EqOn boolDomain t s ↔ t = s := by
  constructor
  · intro h; funext v w; exact h v w (supported_boundary _ _) (supported_boundary _ _)
  · rintro rfl; exact Tensor.EqOn.refl _ _

theorem matrixOfTensor_transpose {n m : ℕ} (t : Tensor Bool ℂ n m) :
    matrixOfTensor t.transpose = (matrixOfTensor t).transpose := rfl

theorem tensorOfMatrix_transpose {n m : ℕ} (M : _root_.VyZX.Operator n m) :
    tensorOfMatrix M.transpose = (tensorOfMatrix M).transpose := rfl

/-- Native tensor matrices restrict the transposed output-first matrix to supported values. -/
theorem native_toMatrix_transpose {n m : ℕ} (t : Tensor Bool ℂ n m) :
    Tensor.toMatrix boolDomain t = (matrixOfTensor t).transpose.submatrix
      (fun v : Tensor.SupportedBoundary boolDomain n => v.val)
      (fun w : Tensor.SupportedBoundary boolDomain m => w.val) := rfl

/-- Written left-to-right tensor composition reverses output-first matrix multiplication. -/
theorem matrixOfTensor_compose {n m k : ℕ} (t : Tensor Bool ℂ n m)
    (s : Tensor Bool ℂ m k) :
    matrixOfTensor (Tensor.compose boolDomain t s) = matrixOfTensor s * matrixOfTensor t := by
  ext w v
  rw [Matrix.mul_apply]
  change (boolDomain.power m).sum (fun u => t v u * s u w) = _
  rw [sum_boundary]
  apply Finset.sum_congr rfl
  intro u _
  exact mul_comm _ _

theorem tensorOfMatrix_mul {n m k : ℕ} (A : _root_.VyZX.Operator n m)
    (B : _root_.VyZX.Operator m k) :
    tensorOfMatrix (B * A) = Tensor.compose boolDomain (tensorOfMatrix A) (tensorOfMatrix B) :=
  (congrArg tensorOfMatrix (matrixOfTensor_compose (tensorOfMatrix A) (tensorOfMatrix B))).symm

theorem matrixOfTensor_stack {n m p q : ℕ} (t : Tensor Bool ℂ n m)
    (s : Tensor Bool ℂ p q) :
    matrixOfTensor (Tensor.stack t s) = _root_.VyZX.tensor (matrixOfTensor t) (matrixOfTensor s) :=
  rfl

theorem tensorOfMatrix_tensor {n m p q : ℕ} (A : _root_.VyZX.Operator n m)
    (B : _root_.VyZX.Operator p q) :
    tensorOfMatrix (_root_.VyZX.tensor A B) = Tensor.stack (tensorOfMatrix A) (tensorOfMatrix B) :=
  rfl

/-- Big-endian indexing: coordinate zero is the most significant Boolean bit. -/
def basisEquiv (n : ℕ) : Boundary Bool n ≃ Fin (2 ^ n) :=
  (BitVec.equivBoolVectorBE n).trans BitVec.equivFin.toEquiv

/-- Decode exactly the source's coordinate formula `testBit index (n - 1 - coordinate)`. -/
@[simp] theorem basisEquiv_symm_apply (n : ℕ) (i : Fin (2 ^ n)) (q : Fin n) :
    (basisEquiv n).symm i q = i.val.testBit (n - 1 - q.val) := by
  change (BitVec.ofFin i).getMsbD q = _
  rw [BitVec.getMsbD_eq_getElem _ _ q.isLt]
  rfl

@[simp] theorem basisEquiv_coordinate (n : ℕ) (v : Boundary Bool n) (q : Fin n) :
    (basisEquiv n v).val.testBit (n - 1 - q.val) = v q := by
  simpa only [Equiv.symm_apply_apply] using (basisEquiv_symm_apply n (basisEquiv n v) q).symm

/-- Numeric output-first matrix, matching the source's big-endian Qlib convention. -/
def numericMatrix {n m : ℕ} (t : Tensor Bool ℂ n m) : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ :=
  (matrixOfTensor t).submatrix (basisEquiv m).symm (basisEquiv n).symm

/-- Recover the complete Boolean tensor from an output-first numeric matrix. -/
def tensorOfNumeric {n m : ℕ} (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : Tensor Bool ℂ n m :=
  fun v w => M (basisEquiv m w) (basisEquiv n v)

@[simp] theorem numericMatrix_tensorOfNumeric {n m : ℕ}
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : numericMatrix (tensorOfNumeric M) = M := by
  ext w v; simp [numericMatrix, matrixOfTensor, tensorOfNumeric]

@[simp] theorem tensorOfNumeric_numericMatrix {n m : ℕ} (t : Tensor Bool ℂ n m) :
    tensorOfNumeric (numericMatrix t) = t := by
  ext v w; simp [tensorOfNumeric, numericMatrix, matrixOfTensor]

theorem numericMatrix_transpose {n m : ℕ} (t : Tensor Bool ℂ n m) :
    numericMatrix t.transpose = (numericMatrix t).transpose := rfl

theorem numericMatrix_compose {n m k : ℕ} (t : Tensor Bool ℂ n m)
    (s : Tensor Bool ℂ m k) :
    numericMatrix (Tensor.compose boolDomain t s) = numericMatrix s * numericMatrix t := by
  unfold numericMatrix
  rw [matrixOfTensor_compose, Matrix.submatrix_mul_equiv]

end TensorLean.VyZXAdapter
