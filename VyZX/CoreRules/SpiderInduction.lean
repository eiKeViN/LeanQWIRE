/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.SemanticCore
public import VyZX.CoreData.SpiderSemantics
public import Mathlib.Tactic

/-! # Sparse spider contraction and edge-count induction

All contractions retain both rank-one contributions when a boundary has width zero.
-/

@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem split_constant_iff {m n : Nat} (x : SQIR.Register (m + n)) (b : Bool) :
    (SQIR.Register.splitAdd m n x).1 = constant m b ∧
      (SQIR.Register.splitAdd m n x).2 = constant n b ↔ x = constant (m + n) b := by
  constructor
  · intro h
    apply (SQIR.Register.splitAdd m n).injective
    exact Prod.ext h.1 h.2
  · intro h
    subst x
    exact ⟨rfl, rfl⟩

private theorem zSpiderMatrix_merge (b : Bool) (x : SQIR.Register 2) :
    zSpiderMatrix 2 1 0 (constant 1 b) x = if x = constant 2 b then 1 else 0 := by
  classical
  cases b <;> simp [zSpiderMatrix, constant, funext_iff, Fin.forall_fin_succ]

private theorem merge_tensor_row (n : Nat) (b : Bool) (x : SQIR.Register (2 + n)) :
    tensor (zSpiderMatrix 2 1 0) (1 : Operator n n) (constant (1 + n) b) x =
      if x = constant (2 + n) b then 1 else 0 := by
  classical
  rw [tensor_apply]
  change zSpiderMatrix 2 1 0 (constant 1 b)
      ((SQIR.Register.splitAdd 2 n x).1) *
    (1 : Operator n n) (constant n b) ((SQIR.Register.splitAdd 2 n x).2) = _
  rw [zSpiderMatrix_merge]
  rw [Matrix.one_apply]
  have hiff := split_constant_iff x b
  by_cases h0 : (SQIR.Register.splitAdd 2 n x).1 = constant 2 b <;>
    by_cases h1 : (SQIR.Register.splitAdd 2 n x).2 = constant n b <;> simp_all [eq_comm]

/-- Grow the input boundary of a one-output spider by a binary zero-angle merge. -/
theorem grow_Z_left_2_1 (n : Nat) (α : ℝ) :
    zSpiderMatrix (2 + n) 1 α =
      zSpiderMatrix (1 + n) 1 α * tensor (zSpiderMatrix 2 1 0) (1 : Operator n n) := by
  classical
  ext y x
  rw [zSpiderMatrix_mul, merge_tensor_row, merge_tensor_row]
  simp [zSpiderMatrix, ite_and]

/-- The output-growth counterpart, obtained by transposition. -/
theorem grow_Z_right_1_2 (n : Nat) (α : ℝ) :
    zSpiderMatrix 1 (2 + n) α =
      tensor (zSpiderMatrix 1 2 0) (1 : Operator n n) * zSpiderMatrix 1 (1 + n) α := by
  have h := congrArg Matrix.transpose (grow_Z_left_2_1 n α)
  simpa only [Matrix.transpose_mul, tensor_transpose, zSpiderMatrix_transpose,
    Matrix.transpose_one] using h

private theorem sum_register_two (f : SQIR.Register 2 → ℂ) :
    (∑ x, f x) = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_register_three (f : SQIR.Register 3 → ℂ) :
    (∑ x, f x) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← (SQIR.Register.splitSucc 2).symm.sum_comp f, Fintype.sum_prod_type]
  change (∑ a : Bool, ∑ r : SQIR.Register 2, f (Fin.cons a r)) = _
  simp_rw [sum_register_two]
  rfl

/-- The alternate three-output growth location at the bottom wire. -/
theorem grow_Z_right_bot_1_2_base (α : ℝ) :
    zSpiderMatrix 1 3 α =
      tensor (1 : Operator 1 1) (zSpiderMatrix 1 2 0) * zSpiderMatrix 1 2 α := by
  classical
  ext y x
  rw [Matrix.mul_apply, sum_register_two]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hx : x 0 <;>
    simp [zSpiderMatrix, tensor_apply, constant, Matrix.one_apply,
      SQIR.Register.splitAdd, funext_iff, Fin.forall_fin_succ,
      hy0, hy1, hy2, hx, finSumFinEquiv]

/-- Bend the upper output of a green spider back into an additional input. -/
theorem Z_wrap_over_top_right_base (n : Nat) (α : ℝ) :
    tensor capMatrix (1 : Operator 1 1) *
      tensor (1 : Operator 1 1) (zSpiderMatrix n 2 α) = zSpiderMatrix (1 + n) 1 α := by
  classical
  ext y x
  conv_rhs =>
    simp only [zSpiderMatrix, ← split_constant_iff x false, ← split_constant_iff x true]
  rw [Matrix.mul_apply, sum_register_three]
  cases hy : y 0 <;>
    simp [zSpiderMatrix, tensor_apply, constant, Matrix.one_apply, capMatrix, cupMatrix,
      SQIR.Register.splitAdd, funext_iff, Fin.forall_fin_succ,
      hy, finSumFinEquiv, -cupMatrix_transpose]

/-- Bending the only output back gives the nullary-output spider. -/
theorem Z_wrap_over_top_right_0 (n : Nat) (α : ℝ) :
    capMatrix * tensor (1 : Operator 1 1) (zSpiderMatrix n 1 α) =
      zSpiderMatrix (1 + n) 0 α := by
  classical
  ext y x
  conv_rhs =>
    simp only [zSpiderMatrix, ← split_constant_iff x false, ← split_constant_iff x true]
  rw [Matrix.mul_apply, sum_register_two]
  simp [zSpiderMatrix, tensor_apply, constant, Matrix.one_apply, capMatrix, cupMatrix,
    SQIR.Register.splitAdd, funext_iff, Fin.forall_fin_succ,
    finSumFinEquiv, -cupMatrix_transpose]

/-- The transposed nullary-input bending identity. -/
theorem Z_wrap_over_top_left_0 (n : Nat) (α : ℝ) :
    tensor (1 : Operator 1 1) (zSpiderMatrix 1 n α) * cupMatrix =
      zSpiderMatrix 0 (1 + n) α := by
  have h := congrArg Matrix.transpose (Z_wrap_over_top_right_0 n α)
  rw [Matrix.transpose_mul,
    tensor_transpose (1 : Operator 1 1) (zSpiderMatrix n 1 α),
    zSpiderMatrix_transpose, Matrix.transpose_one, capMatrix_transpose] at h
  rw [zSpiderMatrix_transpose] at h
  exact h

end VyZX
