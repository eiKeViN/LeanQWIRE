/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.SemanticCore

/-! # Hadamard invariance of the structural ZX generators -/

@[expose] public section
namespace VyZX

open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

@[simp] theorem hadamards_zero_matrix : hadamards 0 = 1 := by
  ext x y
  simp [Matrix.one_apply, Subsingleton.elim x y]

/-- The tensor power is unchanged by consistently renaming its wires. -/
theorem hadamards_relabel {n : Nat} (e : Equiv.Perm (Fin n))
    (x y : SQIR.Register n) :
    hadamards n (SQIR.Register.relabel e x) (SQIR.Register.relabel e y) =
      hadamards n x y := by
  change (∏ q, hadamard (x (e.symm q)) (y (e.symm q))) = _
  exact e.symm.prod_comp (fun q => hadamard (x q) (y q))

/-- Simultaneous Hadamards commute with every physical permutation of wires. -/
theorem hadamards_perm_commute {n : Nat} (e : Equiv.Perm (Fin n)) :
    hadamards n * (Matrix.unitaryPerm (SQIR.Register.relabel e)).val =
      (Matrix.unitaryPerm (SQIR.Register.relabel e)).val * hadamards n := by
  ext y x
  rw [Matrix.unitaryPerm_mul_apply]
  simp only [Matrix.mul_apply, Matrix.unitaryPerm_apply,
    Equiv.symm_apply_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have h := hadamards_relabel e ((SQIR.Register.relabel e).symm y) x
  simpa using h

theorem hadamards_swapMatrix : hadamards 2 * swapMatrix * hadamards 2 = swapMatrix := by
  rw [swapMatrix, hadamards_perm_commute, Matrix.mul_assoc, hadamards_sq, Matrix.mul_one]

private theorem sum_register_two (f : SQIR.Register 2 → ℂ) :
    (∑ x, f x) = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

/-- A cup has the unnormalized Bell amplitude, invariant under H on both outputs. -/
theorem hadamards_cupMatrix : hadamards 2 * cupMatrix = cupMatrix := by
  ext y x
  rw [Matrix.mul_apply, sum_register_two]
  simp only [hadamards, Fin.prod_univ_two, cupMatrix,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  convert hadamard_mul_entry (y 0) (y 1) using 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [hadamard_symm (y 1) b]

theorem hadamards_capMatrix : capMatrix * hadamards 2 = capMatrix := by
  have h := congrArg Matrix.transpose hadamards_cupMatrix
  simpa only [Matrix.transpose_mul, hadamards_transpose, cupMatrix_transpose] using h

theorem cupMatrix_colorswap :
    hadamards 2 * cupMatrix * hadamards 0 = cupMatrix := by
  rw [hadamards_cupMatrix, hadamards_zero_matrix, Matrix.mul_one]

theorem capMatrix_colorswap :
    hadamards 0 * capMatrix * hadamards 2 = capMatrix := by
  rw [hadamards_zero_matrix, Matrix.one_mul, hadamards_capMatrix]

end VyZX
