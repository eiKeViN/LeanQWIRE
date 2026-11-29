/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.RegisterSplit
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic

/-! # ZX matrices on named Boolean registers

Rows label output registers and columns label input registers. Tensor juxtaposition
keeps the first register as a contiguous initial block, using SQIR's split equivalence.
-/

@[expose] public section
namespace VyZX

abbrev Operator (n m : Nat) := Matrix (SQIR.Register m) (SQIR.Register n) ℂ

open scoped Kronecker Matrix

/-- Juxtapose two linear maps, preserving the left block's coordinate order. -/
def tensor {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀) (B : Operator n₁ m₁) :
    Operator (n₀ + n₁) (m₀ + m₁) :=
  (A ⊗ₖ B).submatrix (SQIR.Register.splitAdd m₀ m₁) (SQIR.Register.splitAdd n₀ n₁)

@[simp] theorem tensor_apply {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀)
    (B : Operator n₁ m₁) (y : SQIR.Register (m₀ + m₁))
    (x : SQIR.Register (n₀ + n₁)) :
    tensor A B y x = A ((SQIR.Register.splitAdd m₀ m₁ y).1)
      ((SQIR.Register.splitAdd n₀ n₁ x).1) *
      B ((SQIR.Register.splitAdd m₀ m₁ y).2)
        ((SQIR.Register.splitAdd n₀ n₁ x).2) := rfl

theorem tensor_mul {n₀ m₀ k₀ n₁ m₁ k₁ : Nat}
    (A : Operator m₀ k₀) (B : Operator n₀ m₀)
    (C : Operator m₁ k₁) (D : Operator n₁ m₁) :
    tensor (A * B) (C * D) = tensor A C * tensor B D := by
  unfold tensor
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

@[simp] theorem tensor_one (n m : Nat) :
    tensor (1 : Operator n n) (1 : Operator m m) = 1 := by
  simp [tensor]

@[simp] theorem tensor_zero_left {n₀ m₀ n₁ m₁ : Nat} (B : Operator n₁ m₁) :
    tensor (0 : Operator n₀ m₀) B = 0 := by
  ext y x
  simp

@[simp] theorem tensor_zero_right {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀) :
    tensor A (0 : Operator n₁ m₁) = 0 := by
  ext y x
  simp

theorem tensor_add_left {n₀ m₀ n₁ m₁ : Nat} (A A' : Operator n₀ m₀)
    (B : Operator n₁ m₁) : tensor (A + A') B = tensor A B + tensor A' B := by
  ext y x
  simp [add_mul]

theorem tensor_add_right {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀)
    (B B' : Operator n₁ m₁) : tensor A (B + B') = tensor A B + tensor A B' := by
  ext y x
  simp [mul_add]

theorem tensor_smul_left {n₀ m₀ n₁ m₁ : Nat} (c : ℂ) (A : Operator n₀ m₀)
    (B : Operator n₁ m₁) : tensor (c • A) B = c • tensor A B := by
  ext y x
  simp [mul_assoc]

theorem tensor_smul_right {n₀ m₀ n₁ m₁ : Nat} (c : ℂ) (A : Operator n₀ m₀)
    (B : Operator n₁ m₁) : tensor A (c • B) = c • tensor A B := by
  ext y x
  simp [mul_left_comm]

@[simp] theorem tensor_transpose {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀)
    (B : Operator n₁ m₁) : (tensor A B)ᵀ = tensor Aᵀ Bᵀ := rfl

@[simp] theorem tensor_conjTranspose {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀)
    (B : Operator n₁ m₁) : (tensor A B)ᴴ = tensor Aᴴ Bᴴ := by
  ext y x
  simp [Matrix.conjTranspose_apply]

@[simp] theorem tensor_map_star {n₀ m₀ n₁ m₁ : Nat} (A : Operator n₀ m₀)
    (B : Operator n₁ m₁) : (tensor A B).map star = tensor (A.map star) (B.map star) := by
  ext y x
  simp

end VyZX
