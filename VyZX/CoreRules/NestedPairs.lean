/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.CapCupRules
public import VyZX.CoreRules.SwapRules

/-! # Nested compact pairs and their reversed-boundary transpose

Moving a map through a nested pair reverses its input and output wire orders around
the transpose. This explicitly preserves the source's unswapped pairing convention.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix

abbrev reversalMatrix (n : Nat) : Operator n n :=
  wirePermutationMatrix (Fin.revPerm : Equiv.Perm (Fin n))

theorem reversalMatrix_transpose (n : Nat) : (reversalMatrix n)ᵀ = reversalMatrix n := by
  rw [wirePermutationMatrix_transpose]
  rfl

theorem reversalMatrix_sq (n : Nat) : reversalMatrix n * reversalMatrix n = 1 := by
  rw [← wirePermutationMatrix_mul]
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    apply Equiv.ext
    intro q
    exact Fin.rev_rev q
  rw [h, wirePermutationMatrix_one]

theorem ZX.denote_nestedPairState (n : Nat) :
    (nestedPairState n).denote = vectorize (reversalMatrix n) := by
  simp only [nestedPairState, denote_compose, denote_stack, denote_reverseWires,
    denote_wires, denote_pairState, tensor_mul_vectorize, Matrix.one_mul,
    reversalMatrix_transpose]

theorem ZX.denote_nestedPairEffect (n : Nat) :
    (nestedPairEffect n).denote = (vectorize (reversalMatrix n))ᵀ := by
  rw [nestedPairEffect, denote_transpose, denote_nestedPairState]

/-- The source nested-pair transpose of a map, with both boundary orders reversed. -/
def ZX.reverseTranspose {n m : Nat} (d : ZX n m) : ZX m n :=
  ((reverseWires m).compose d.transpose).compose (reverseWires n)

theorem ZX.denote_reverseTranspose {n m : Nat} (d : ZX n m) :
    d.reverseTranspose.denote = reversalMatrix n * d.denoteᵀ * reversalMatrix m := by
  simp only [reverseTranspose, denote_compose, denote_transpose,
    denote_reverseWires, Matrix.mul_assoc]

theorem nestedPairState_matrix_pullthrough_left {n m : Nat} (A : Operator n m) :
    tensor A (1 : Operator n n) * (ZX.nestedPairState n).denote =
      tensor (1 : Operator m m) (reversalMatrix n * Aᵀ * reversalMatrix m) *
        (ZX.nestedPairState m).denote := by
  simp only [ZX.denote_nestedPairState, tensor_mul_vectorize, Matrix.one_mul,
    Matrix.mul_one, Matrix.transpose_one, Matrix.mul_assoc, reversalMatrix_sq]

theorem nestedPairState_matrix_pullthrough_right {n m : Nat} (A : Operator n m) :
    tensor (1 : Operator n n) A * (ZX.nestedPairState n).denote =
      tensor (reversalMatrix n * Aᵀ * reversalMatrix m) (1 : Operator m m) *
        (ZX.nestedPairState m).denote := by
  simp only [ZX.denote_nestedPairState, tensor_mul_vectorize, Matrix.one_mul,
    Matrix.mul_one, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
    reversalMatrix_transpose, ← Matrix.mul_assoc, reversalMatrix_sq]

theorem ZX.nestedPairState_pullthrough_left {n m : Nat} (d : ZX n m) :
    ((nestedPairState n).compose (d.stack (wires n))).denote =
      ((nestedPairState m).compose ((wires m).stack d.reverseTranspose)).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_reverseTranspose]
  exact nestedPairState_matrix_pullthrough_left d.denote

theorem ZX.nestedPairState_pullthrough_right {n m : Nat} (d : ZX n m) :
    ((nestedPairState n).compose ((wires n).stack d)).denote =
      ((nestedPairState m).compose (d.reverseTranspose.stack (wires m))).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_reverseTranspose]
  exact nestedPairState_matrix_pullthrough_right d.denote

theorem ZX.nestedPairEffect_pullthrough_left {n m : Nat} (d : ZX n m) :
    ((d.stack (wires m)).compose (nestedPairEffect m)).denote =
      (((wires n).stack d.reverseTranspose).compose (nestedPairEffect n)).denote := by
  have h := congrArg Matrix.transpose (nestedPairState_matrix_pullthrough_left d.denoteᵀ)
  simpa only [denote_compose, denote_stack, denote_wires, nestedPairEffect, denote_transpose,
    Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, Matrix.transpose_transpose,
    denote_reverseTranspose, reversalMatrix_transpose, Matrix.mul_assoc] using h

theorem ZX.nestedPairEffect_pullthrough_right {n m : Nat} (d : ZX n m) :
    (((wires m).stack d).compose (nestedPairEffect m)).denote =
      ((d.reverseTranspose.stack (wires n)).compose (nestedPairEffect n)).denote := by
  have h := congrArg Matrix.transpose (nestedPairState_matrix_pullthrough_right d.denoteᵀ)
  simpa only [denote_compose, denote_stack, denote_wires, nestedPairEffect, denote_transpose,
    Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, Matrix.transpose_transpose,
    denote_reverseTranspose, reversalMatrix_transpose, Matrix.mul_assoc] using h

theorem ZX.nestedPairState_colorSwap (n : Nat) :
    (nestedPairState n).colorSwap.denote = (nestedPairState n).denote := by
  simp only [nestedPairState, colorSwap, denote_compose, denote_stack,
    pairState_colorSwap, reverseWires, ofPermutation_colorSwap, wires_colorSwap]

theorem ZX.nestedPairEffect_colorSwap (n : Nat) :
    (nestedPairEffect n).colorSwap.denote = (nestedPairEffect n).denote := by
  simp only [nestedPairEffect, colorSwap_transpose, denote_transpose, nestedPairState_colorSwap]

/-- Growing a nested pair enforces the two central bits and recurses on the exterior wires. -/
theorem ZX.nestedPairEffect_grow_apply (n : Nat) (y : Register 0)
    (x : Register ((n + 1) + (n + 1))) :
    (nestedPairEffect (n + 1)).denote y x =
      if (Register.splitAdd (n + 1) (n + 1) x).1 (Fin.last n) =
          (Register.splitAdd (n + 1) (n + 1) x).2 0 then
        (nestedPairEffect n).denote y ((Register.splitAdd n n).symm
          ((fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) x).1 q.castSucc),
           (fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) x).2 q.succ)))
      else 0 := by
  simp only [denote_nestedPairEffect_apply, Equiv.apply_symm_apply]
  have h : (fun q : Fin (n + 1) =>
      (Register.splitAdd (n + 1) (n + 1) x).1 (Fin.revPerm q)) =
        (Register.splitAdd (n + 1) (n + 1) x).2 ↔
      (Register.splitAdd (n + 1) (n + 1) x).1 (Fin.last n) =
        (Register.splitAdd (n + 1) (n + 1) x).2 0 ∧
      (fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) x).1 (Fin.revPerm q).castSucc) =
        (fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) x).2 q.succ) := by
    simp only [funext_iff, Fin.forall_fin_succ, Fin.revPerm_apply, Fin.rev_zero, Fin.rev_succ]
  simp only [h]
  split_ifs <;> simp_all

end VyZX
