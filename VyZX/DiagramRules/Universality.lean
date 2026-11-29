/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.AdditionRules

/-! # Two concrete universal constructions of arbitrary complex matrices

Every finite rectangular operator, including zero-width boundaries and the zero
matrix, is represented by an actual graph in the original ZX grammar. The Choi
construction and the independent rank-one double sum both have exact semantics.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
namespace ZX
set_option backward.isDefEq.respectTransparency false

/-- Exact preparation of every complex vector, without normalization or nonzero assumptions. -/
theorem denote_stateOfVector {n : Nat} (v : Register n → ℂ)
    (y : Register n) (x : Register 0) :
    (stateOfVector v).denote y x = v y := by
  classical
  simp [stateOfVector, denote_finiteSum, denote_scale, Matrix.smul_apply, smul_eq_mul]

/-- The source Choi-based construction represents every rectangular complex operator. -/
theorem denote_ofMatrix {n m : Nat} (A : Operator n m) : (ofMatrix A).denote = A := by
  ext y x
  simp only [ofMatrix, denote_stateToProc_apply, denote_stateOfVector,
    Equiv.apply_symm_apply]

/-- The actual rank-one basis graph has its unique unit matrix entry. -/
theorem denote_basisRankOne {n m : Nat} (a : Register m) (b : Register n)
    (y : Register m) (x : Register n) :
    ((basisState b).transpose.compose (basisState a)).denote y x =
      if y = a ∧ x = b then 1 else 0 := by
  classical
  simp only [denote_compose, denote_transpose, Matrix.mul_apply, Matrix.transpose_apply,
    denote_basisState]
  by_cases hy : y = a <;> by_cases hx : x = b <;> simp [hy, hx]

/-- The independent double-sum construction has exactly the requested entries. -/
theorem denote_ofMatrixDirect {n m : Nat} (A : Operator n m) :
    (ofMatrixDirect A).denote = A := by
  classical
  ext y x
  simp only [ofMatrixDirect, denote_finiteSum, Matrix.sum_apply]
  change (∑ a : Register m, ∑ b : Register n,
    (scale (A a b) ((basisState b).transpose.compose (basisState a))).denote y x) = A y x
  simp only [denote_scale, Matrix.smul_apply, smul_eq_mul, denote_basisRankOne]
  simp [ite_and, mul_ite]

theorem matrix_constructions_exact {n m : Nat} (A : Operator n m) :
    Exact (ofMatrix A) (ofMatrixDirect A) := by
  rw [Exact, denote_ofMatrix, denote_ofMatrixDirect]

/-- Universality supplies a concrete base-language graph for every finite complex operator. -/
theorem universality {n m : Nat} (A : Operator n m) : ∃ d : ZX n m, d.denote = A :=
  ⟨ofMatrix A, denote_ofMatrix A⟩

/-- Either source construction independently witnesses universality. -/
theorem universality_direct {n m : Nat} (A : Operator n m) : ∃ d : ZX n m, d.denote = A :=
  ⟨ofMatrixDirect A, denote_ofMatrixDirect A⟩

end ZX
end VyZX
