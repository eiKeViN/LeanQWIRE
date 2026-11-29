/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Matrix vectorization in the ZX register convention

This is Mathlib's column vectorization reindexed through the existing contiguous
register split. The input block occurs before the output block. The one vacuum
column is retained so these values have the same matrix type as ZX state diagrams.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix Kronecker

/-- Column-vectorize a matrix using input/output computational-basis blocks. -/
def vectorize {n m : Nat} (A : Operator n m) : Operator 0 (n + m) :=
  fun y _ => Matrix.vec A (Register.splitAdd n m y)

/-- Unbend a register-indexed state into its input/output matrix entries. -/
def unvectorize {n m : Nat} (s : Operator 0 (n + m)) : Operator n m :=
  fun y x => s ((Register.splitAdd n m).symm (x, y)) (fun _ => false)

@[simp] theorem vectorize_apply {n m : Nat} (A : Operator n m)
    (y : Register (n + m)) (x : Register 0) :
    vectorize A y x = A (Register.splitAdd n m y).2 (Register.splitAdd n m y).1 := rfl

@[simp] theorem unvectorize_apply {n m : Nat} (s : Operator 0 (n + m))
    (y : Register m) (x : Register n) :
    unvectorize s y x = s ((Register.splitAdd n m).symm (x, y)) (fun _ => false) := rfl

@[simp] theorem unvectorize_vectorize {n m : Nat} (A : Operator n m) :
    unvectorize (vectorize A) = A := by
  ext y x
  simp [unvectorize, vectorize]

@[simp] theorem vectorize_unvectorize {n m : Nat} (s : Operator 0 (n + m)) :
    vectorize (unvectorize s) = s := by
  ext y x
  simp only [vectorize_apply, unvectorize_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem vectorize_injective (n m : Nat) :
    Function.Injective (vectorize : Operator n m → Operator 0 (n + m)) :=
  Function.LeftInverse.injective unvectorize_vectorize

theorem unvectorize_injective (n m : Nat) :
    Function.Injective (unvectorize : Operator 0 (n + m) → Operator n m) :=
  Function.LeftInverse.injective vectorize_unvectorize

@[simp] theorem vectorize_zero (n m : Nat) : vectorize (0 : Operator n m) = 0 := rfl
@[simp] theorem unvectorize_zero (n m : Nat) : unvectorize (0 : Operator 0 (n + m)) = 0 := rfl

@[simp] theorem vectorize_smul {n m : Nat} (c : ℂ) (A : Operator n m) :
    vectorize (c • A) = c • vectorize A := rfl

@[simp] theorem unvectorize_smul {n m : Nat} (c : ℂ) (s : Operator 0 (n + m)) :
    unvectorize (c • s) = c • unvectorize s := rfl

@[simp] theorem vectorize_add {n m : Nat} (A B : Operator n m) :
    vectorize (A + B) = vectorize A + vectorize B := rfl

@[simp] theorem unvectorize_add {n m : Nat} (s t : Operator 0 (n + m)) :
    unvectorize (s + t) = unvectorize s + unvectorize t := rfl

@[simp] theorem vectorize_star {n m : Nat} (A : Operator n m) :
    vectorize (A.map star) = (vectorize A).map star := rfl

@[simp] theorem unvectorize_star {n m : Nat} (s : Operator 0 (n + m)) :
    unvectorize (s.map star) = (unvectorize s).map star := rfl

/-- Mathlib's Kronecker/vectorization identity, transported to contiguous ZX registers. -/
theorem tensor_mul_vectorize {n m l p : Nat} (A : Operator m l)
    (X : Operator n m) (B : Operator n p) :
    tensor B A * vectorize X = vectorize (A * X * Bᵀ) := by
  ext y x
  rw [Matrix.mul_apply, ← (Register.splitAdd n m).symm.sum_comp]
  simp only [tensor_apply, vectorize_apply, Equiv.apply_symm_apply]
  exact congrFun (Matrix.kronecker_mulVec_vec A X B) (Register.splitAdd p l y)

/-- Color exchange of a process becomes color exchange on all of its state outputs. -/
theorem vectorize_hadamards {n m : Nat} (A : Operator n m) :
    vectorize (hadamards m * A * hadamards n) = hadamards (n + m) * vectorize A := by
  rw [hadamards_add]
  simpa only [hadamards_transpose] using
    (tensor_mul_vectorize (hadamards m) A (hadamards n)).symm

end VyZX
