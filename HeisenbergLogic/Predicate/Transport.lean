/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.Basic
public import SQIR.UnitarySem.Program

/-! # Tensor and register transport for predicate clients

Operators are transported along actual basis equivalences, and tensor composition uses SQIR's
contiguous register split. This supplies source tensor/local-placement rules without a second
gate semantics or arbitrary-triple algebraic assumptions.
-/

@[expose] public section

namespace HeisenbergLogic

namespace Operator

/-- Pull an operator back along an exact computational-basis equivalence. -/
def reindex {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n) (A : Operator n) : Operator m :=
  A.submatrix e e

theorem reindex_mul {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n)
    (A B : Operator n) : reindex e (A * B) = reindex e A * reindex e B := by
  simp [reindex]

@[simp] theorem reindex_one {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n) :
    reindex e 1 = 1 := by simp [reindex]

/-- Register transport commutes with the actual action on transported vectors. -/
theorem reindex_mulVec {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n)
    (A : Operator n) (ψ : SQIR.Register m → ℂ) :
    (reindex e A).mulVec ψ = A.mulVec (ψ ∘ e.symm) ∘ e :=
  Matrix.submatrix_mulVec_equiv A ψ e e

/-- Fixed-vector assertions are invariant under complete register reindexing. -/
theorem satisfies_reindex {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n)
    (A : Operator n) (ψ : SQIR.Register m → ℂ) :
    Satisfies (reindex e A) ψ ↔ Satisfies A (ψ ∘ e.symm) := by
  unfold Satisfies
  rw [reindex_mulVec]
  constructor
  · intro h
    funext x
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm x)
  · intro h
    funext x
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e x)

/-- Tensor two operators using the same register layout as actual SQIR parallel programs. -/
def tensor {m n : Nat} (A : Operator m) (B : Operator n) : Operator (m + n) :=
  (A.kronecker B).submatrix (SQIR.Register.splitAdd m n) (SQIR.Register.splitAdd m n)

theorem tensor_mul {m n : Nat} (A C : Operator m) (B D : Operator n) :
    tensor (A * C) (B * D) = tensor A B * tensor C D := by
  unfold tensor
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  exact Matrix.mul_kronecker_mul A C B D

@[simp] theorem tensor_one (m n : Nat) :
    tensor (1 : Operator m) (1 : Operator n) = 1 := by simp [tensor]

theorem tensor_add_left {m n : Nat} (A C : Operator m) (B : Operator n) :
    tensor (A + C) B = tensor A B + tensor C B := by
  ext x y
  simp [tensor, Matrix.kronecker, add_mul]

theorem tensor_add_right {m n : Nat} (A : Operator m) (B D : Operator n) :
    tensor A (B + D) = tensor A B + tensor A D := by
  ext x y
  simp [tensor, Matrix.kronecker, mul_add]

/-- Ordered tensor products preserve exact operator intertwiners. -/
theorem tensor_intertwines {m n : Nat} {U A B : Operator m} {V C D : Operator n}
    (h : U * A = B * U) (h' : V * C = D * V) :
    tensor U V * tensor A C = tensor B D * tensor U V := by
  rw [← tensor_mul, h, h', tensor_mul]

/-- Tensor-local embedding is an algebraic map, even for nonunitary assertions. -/
theorem tensor_left_mul {m n : Nat} (A B : Operator m) :
    tensor (A * B) (1 : Operator n) = tensor A 1 * tensor B 1 := by
  simpa using tensor_mul A B (1 : Operator n) 1

theorem tensor_right_mul {m n : Nat} (A B : Operator n) :
    tensor (1 : Operator m) (A * B) = tensor 1 A * tensor 1 B := by
  simpa using tensor_mul (1 : Operator m) 1 A B

/-- Left-local and right-local operators commute without a condition on their local matrices. -/
theorem tensor_left_right_commute {m n : Nat} (A : Operator m) (B : Operator n) :
    tensor A (1 : Operator n) * tensor (1 : Operator m) B =
      tensor 1 B * tensor A 1 := by
  rw [← tensor_mul, ← tensor_mul]
  simp

end Operator

namespace Predicate

/-- Transport a predicate to an equivalent register. Separated constraints may be flattened
to their exact global conjunction, preserving their full semantics. -/
def reindex {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n) : Predicate n → Predicate m
  | .atom A => .atom (Operator.reindex e A)
  | .cap As => .cap (As.map (Operator.reindex e))
  | .cup P Q => .cup (reindex e P) (reindex e Q)
  | .sep s => .cap (s.operators.map (Operator.reindex e))
  | .bottom => .bottom

/-- Transport preserves both atomic constraints and the logical structure of predicates. -/
theorem holds_reindex {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n)
    (P : Predicate n) (ψ : SQIR.Register m → ℂ) :
    (reindex e P).Holds ψ ↔ P.Holds (ψ ∘ e.symm) := by
  induction P with
  | atom A => exact Operator.satisfies_reindex e A ψ
  | cap As => simp [reindex, Holds, SatisfiesAll, Operator.satisfies_reindex]
  | cup P Q ihP ihQ => exact or_congr ihP ihQ
  | sep s => simp [reindex, Holds, SatisfiesAll, Operator.satisfies_reindex]
  | bottom => exact Iff.rfl

end Predicate

/-- Intertwining for the actual structured parallel program follows from its two circuits. -/
theorem intertwines_parallel {m n : Nat} {c : SQIR.Circuit m} {d : SQIR.Circuit n}
    {A B : Operator m} {C D : Operator n}
    (h : Intertwines c A B) (h' : Intertwines d C D) :
    ((SQIR.UnitaryProgram.par c.toProgram d.toProgram).matrix.val) * Operator.tensor A C =
      Operator.tensor B D * ((SQIR.UnitaryProgram.par c.toProgram d.toProgram).matrix.val) := by
  change Operator.tensor c.toProgram.matrix.val d.toProgram.matrix.val * _ =
    _ * Operator.tensor c.toProgram.matrix.val d.toProgram.matrix.val
  rw [SQIR.Circuit.toProgram_matrix, SQIR.Circuit.toProgram_matrix]
  exact Operator.tensor_intertwines h h'

end HeisenbergLogic
