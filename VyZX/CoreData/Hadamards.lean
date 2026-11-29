/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Tensor
public import ForPhyslib.QuantumInfo.States.Pure.Qubit
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-! # Normalized Hadamard transforms on Boolean registers

The entrywise finite product makes the wire order explicit. Each factor is the existing
Physlib Hadamard, transported from `Fin 2` to `Bool`.
-/

@[expose] public section
namespace VyZX

open scoped BigOperators Matrix

/-- Physlib's normalized Hadamard, with Boolean basis labels. -/
noncomputable def hadamard : Matrix Bool Bool ℂ :=
  Qubit.H.val.submatrix finTwoEquiv.symm finTwoEquiv.symm

@[simp] theorem hadamard_symm (a b : Bool) : hadamard a b = hadamard b a := by
  cases a <;> cases b <;> simp [hadamard, Qubit.H, finTwoEquiv]

@[simp] theorem hadamard_star (a b : Bool) : star (hadamard a b) = hadamard a b := by
  cases a <;> cases b <;> simp [hadamard, Qubit.H, finTwoEquiv]

theorem hadamard_sq : hadamard * hadamard = 1 := by
  unfold hadamard
  rw [Matrix.submatrix_mul_equiv]
  have h : Qubit.H.val * Qubit.H.val = 1 := congrArg Subtype.val Qubit.H_sq
  rw [h]
  simp

@[simp] theorem hadamard_mul_entry (a b : Bool) :
    (∑ c : Bool, hadamard a c * hadamard c b) = if a = b then 1 else 0 := by
  have h := congrArg (fun A : Matrix Bool Bool ℂ => A a b) hadamard_sq
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The exact normalized tensor power `H^⊗n`, including the empty register. -/
noncomputable def hadamards (n : Nat) : Matrix (SQIR.Register n) (SQIR.Register n) ℂ :=
  fun x y => ∏ q, hadamard (x q) (y q)

@[simp] theorem hadamards_apply (n : Nat) (x y : SQIR.Register n) :
    hadamards n x y = ∏ q, hadamard (x q) (y q) := rfl

@[simp] theorem hadamards_zero (x y : SQIR.Register 0) : hadamards 0 x y = 1 := by
  simp [hadamards]

@[simp] theorem hadamards_one (x y : SQIR.Register 1) :
    hadamards 1 x y = hadamard (x 0) (y 0) := by
  simp [hadamards]

@[simp] theorem hadamards_transpose (n : Nat) : (hadamards n)ᵀ = hadamards n := by
  ext x y
  simp only [Matrix.transpose_apply, hadamards, hadamard_symm]

@[simp] theorem hadamards_star (n : Nat) (x y : SQIR.Register n) :
    star (hadamards n x y) = hadamards n x y := by
  change (starRingEnd ℂ) (∏ q, hadamard (x q) (y q)) = _
  rw [map_prod]
  simp only [starRingEnd_apply, hadamard_star, hadamards]

@[simp] theorem hadamards_conjTranspose (n : Nat) : (hadamards n)ᴴ = hadamards n := by
  ext x y
  change star (hadamards n y x) = hadamards n x y
  rw [hadamards_star]
  exact congrArg (fun A : Matrix (SQIR.Register n) (SQIR.Register n) ℂ => A x y)
    (hadamards_transpose n)

theorem hadamards_sq (n : Nat) : hadamards n * hadamards n = 1 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, hadamards, ← Finset.prod_mul_distrib]
  change (∑ j : Fin n → Bool, ∏ q : Fin n, hadamard (x q) (j q) *
    hadamard (j q) (y q)) = _
  rw [← Fintype.prod_sum (fun q b => hadamard (x q) b * hadamard b (y q))]
  simp only [hadamard_mul_entry, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨q, hq⟩ : ∃ q, x q ≠ y q := by
      by_contra hh
      apply h
      funext q
      simpa using not_exists_not.mp hh q
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

/-- Splitting a contiguous register gives precisely the tensor product of its transforms. -/
theorem hadamards_add (m n : Nat) :
    hadamards (m + n) = tensor (hadamards m) (hadamards n) := by
  ext x y
  rw [hadamards_apply, Fin.prod_univ_add, tensor_apply]
  rfl

end VyZX
