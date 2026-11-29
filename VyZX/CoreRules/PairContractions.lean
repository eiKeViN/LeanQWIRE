/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ChoiJamiolkowski

/-! # Direct compact contractions and two-map pullthrough

The three-factor contraction is stated for every rectangular complex matrix,
without assuming it is represented by a ZX diagram. Boundary reindexing explicitly
accounts for tensor reassociation and the empty input block.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix

private theorem split_assoc_prefix {a b c : Nat} (z : Register (a + (b + c))) :
    (Register.splitAdd (a + b) c (registerCast (Nat.add_assoc a b c) z)).1 =
      (Register.splitAdd a b).symm ((Register.splitAdd a (b + c) z).1,
        (Register.splitAdd b c (Register.splitAdd a (b + c) z).2).1) := by
  apply (Register.splitAdd a b).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (split_assoc_left z) (split_assoc_middle z)

/-- Contract the last two equal-width blocks of a state with an arbitrary input. -/
theorem compact_right_state_contraction {m n : Nat} (s : Operator 0 (m + n)) :
    (tensor (1 : Operator m m) (ZX.pairEffect n).denote).submatrix
        id (registerCast (Nat.add_assoc m n n).symm) *
      (tensor s (1 : Operator n n)).submatrix id (registerCast (Nat.zero_add n)) =
      fun y x => s ((Register.splitAdd m n).symm (y, x)) (fun _ => false) := by
  ext y x
  rw [Matrix.mul_apply, ← (registerCast (Nat.add_assoc m n n)).sum_comp]
  simp only [Matrix.submatrix_apply, tensor_apply, ZX.denote_pairEffect_apply,
    registerCast_inverse_apply, id_eq,
    split_assoc_right, split_assoc_prefix, Matrix.one_apply]
  rw [← (Register.splitAdd m (n + n)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  simp_rw [← (Register.splitAdd n n).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  have hx : (Register.splitAdd 0 n (registerCast (Nat.zero_add n) x)).1 =
      (fun _ => false) := Subsingleton.elim _ _
  simp [ite_mul, mul_ite, split_zero_add_cast, hx]

/-- The explicit three-factor double bend equals transpose for every rectangular matrix.

This is the direct source `n_cap_n_cup_matrix_pullthrough` contract: the middle
matrix acts between the created pair and the original input before pair contraction.
-/
theorem compact_matrix_transpose {m n : Nat} (A : Operator m n) :
    (tensor (1 : Operator m m) (ZX.pairEffect n).denote).submatrix
        id (registerCast (Nat.add_assoc m n n).symm) *
      tensor (tensor (1 : Operator m m) A) (1 : Operator n n) *
      (tensor (ZX.pairState m).denote (1 : Operator n n)).submatrix
        id (registerCast (Nat.zero_add n)) = Aᵀ := by
  rw [Matrix.mul_assoc]
  have h : tensor (tensor (1 : Operator m m) A) (1 : Operator n n) *
      (tensor (ZX.pairState m).denote (1 : Operator n n)).submatrix
        id (registerCast (Nat.zero_add n)) =
      (tensor (vectorize A) (1 : Operator n n)).submatrix
        id (registerCast (Nat.zero_add n)) := by
    calc
      _ = (tensor (tensor (1 : Operator m m) A) (1 : Operator n n) *
          tensor (ZX.pairState m).denote (1 : Operator n n)).submatrix
            id (registerCast (Nat.zero_add n)) :=
        Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) (Equiv.refl _) _
      _ = _ := by
        rw [← tensor_mul, ZX.denote_pairState, tensor_mul_vectorize]
        simp only [Matrix.mul_one, Matrix.transpose_one]
  rw [h, compact_right_state_contraction]
  ext y x
  simp [vectorize, Matrix.transpose_apply]

/-- The same three-factor construction as an actual basic ZX diagram. -/
def ZX.compactTranspose {m n : Nat} (d : ZX m n) : ZX n m :=
  ((((pairState m).stack (wires n)).cast (Nat.zero_add n) rfl).compose
    (((wires m).stack d).stack (wires n))).compose
      (((wires m).stack (pairEffect n)).cast (Nat.add_assoc m n n).symm (Nat.add_zero m))

set_option backward.isDefEq.respectTransparency false in
theorem ZX.compactTranspose_exact {m n : Nat} (d : ZX m n) :
    Exact d.compactTranspose d.transpose := by
  simp only [Exact, compactTranspose, denote_compose, denote_cast,
    denote_stack, denote_wires, registerCast_rfl, Equiv.coe_refl, denote_transpose]
  have h := compact_matrix_transpose d.denote
  rw [Matrix.mul_assoc] at h
  ext y x
  have he := congrFun (congrFun h y) x
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl,
    Equiv.coe_fn_mk, id_eq] using he

/-- Two arbitrary maps can be contracted into the first branch of a compact pair. -/
theorem pairState_two_matrix_pullthrough_left {m n p : Nat}
    (A : Operator m n) (B : Operator m p) :
    tensor A B * (ZX.pairState m).denote =
      tensor (A * Bᵀ) (1 : Operator p p) * (ZX.pairState p).denote := by
  simp only [ZX.denote_pairState, tensor_mul_vectorize, Matrix.one_mul,
    Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The same two maps can instead be contracted into the second branch. -/
theorem pairState_two_matrix_pullthrough_right {m n p : Nat}
    (A : Operator m n) (B : Operator m p) :
    tensor A B * (ZX.pairState m).denote =
      tensor (1 : Operator n n) (B * Aᵀ) * (ZX.pairState n).denote := by
  simp only [ZX.denote_pairState, tensor_mul_vectorize, Matrix.mul_one, Matrix.transpose_one]

theorem pairEffect_two_matrix_pullthrough_left {m n p : Nat}
    (A : Operator n m) (B : Operator p m) :
    (ZX.pairEffect m).denote * tensor A B =
      (ZX.pairEffect p).denote * tensor (Bᵀ * A) (1 : Operator p p) := by
  have h := congrArg Matrix.transpose (pairState_two_matrix_pullthrough_left Aᵀ Bᵀ)
  simpa only [Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, ZX.pairEffect, ZX.denote_transpose] using h

theorem pairEffect_two_matrix_pullthrough_right {m n p : Nat}
    (A : Operator n m) (B : Operator p m) :
    (ZX.pairEffect m).denote * tensor A B =
      (ZX.pairEffect n).denote * tensor (1 : Operator n n) (Aᵀ * B) := by
  have h := congrArg Matrix.transpose (pairState_two_matrix_pullthrough_right Aᵀ Bᵀ)
  simpa only [Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, ZX.pairEffect, ZX.denote_transpose] using h

/-- Source primed pair-state pullthrough, preserving both rectangular maps. -/
theorem ZX.pairState_two_pullthrough_left {m n p : Nat} (d : ZX m n) (e : ZX m p) :
    Exact ((pairState m).compose (d.stack e))
      ((pairState p).compose ((e.transpose.compose d).stack (wires p))) := by
  change _ = _
  simp only [denote_compose, denote_stack, denote_transpose, denote_wires]
  exact pairState_two_matrix_pullthrough_left d.denote e.denote

theorem ZX.pairState_two_pullthrough_right {m n p : Nat} (d : ZX m n) (e : ZX m p) :
    Exact ((pairState m).compose (d.stack e))
      ((pairState n).compose ((wires n).stack (d.transpose.compose e))) := by
  change _ = _
  simp only [denote_compose, denote_stack, denote_transpose, denote_wires]
  exact pairState_two_matrix_pullthrough_right d.denote e.denote

theorem ZX.pairEffect_two_pullthrough_left {m n p : Nat} (d : ZX n m) (e : ZX p m) :
    Exact ((d.stack e).compose (pairEffect m))
      (((d.compose e.transpose).stack (wires p)).compose (pairEffect p)) := by
  change _ = _
  simp only [denote_compose, denote_stack, denote_transpose, denote_wires]
  exact pairEffect_two_matrix_pullthrough_left d.denote e.denote

theorem ZX.pairEffect_two_pullthrough_right {m n p : Nat} (d : ZX n m) (e : ZX p m) :
    Exact ((d.stack e).compose (pairEffect m))
      (((wires n).stack (e.compose d.transpose)).compose (pairEffect n)) := by
  change _ = _
  simp only [denote_compose, denote_stack, denote_transpose, denote_wires]
  exact pairEffect_two_matrix_pullthrough_right d.denote e.denote

end VyZX
