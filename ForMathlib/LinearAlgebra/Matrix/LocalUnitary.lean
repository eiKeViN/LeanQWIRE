/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Complex.Basic

/-! # Local unitary matrices on finite product registers

A coordinate is split from the remaining register by Mathlib's `Equiv.funSplitAt`.
Tensoring with the identity and reindexing embeds an arbitrary local unitary. This is
independent of quantum circuit syntax and of the choice of local finite alphabet.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Matrix

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- A local unitary acting at one coordinate of a finite product register. -/
def unitaryAt (q : ι) (U : unitaryGroup A ℂ) : unitaryGroup (ι → A) ℂ :=
  ⟨(kronecker U.val (1 : Matrix ({j : ι // j ≠ q} → A) _ ℂ)).submatrix
      (Equiv.funSplitAt q A) (Equiv.funSplitAt q A),
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary U.property (one_mem _))⟩

@[simp] theorem unitaryAt_apply (q : ι) (U : unitaryGroup A ℂ) (a b : ι → A) :
    (unitaryAt q U).val a b =
      U.val (a q) (b q) * if (fun j : {j : ι // j ≠ q} => a j) =
        (fun j : {j : ι // j ≠ q} => b j) then 1 else 0 := by
  rfl

@[simp] theorem unitaryAt_mul (q : ι) (U V : unitaryGroup A ℂ) :
    unitaryAt q (U * V) = unitaryAt q U * unitaryAt q V := by
  apply Subtype.ext
  change ((U.val * V.val).kronecker 1).submatrix _ _ =
    (U.val.kronecker 1).submatrix _ _ * (V.val.kronecker 1).submatrix _ _
  rw [submatrix_mul_equiv]
  congr 1
  simpa [kronecker] using (mul_kronecker_mul U.val V.val
    (1 : Matrix ({j : ι // j ≠ q} → A) ({j : ι // j ≠ q} → A) ℂ) 1)

@[simp] theorem unitaryAt_one (q : ι) :
    unitaryAt q (1 : unitaryGroup A ℂ) = 1 := by
  apply Subtype.ext
  change (kronecker 1 1).submatrix (Equiv.funSplitAt q A) (Equiv.funSplitAt q A) = 1
  rw [show (kronecker (1 : Matrix A A ℂ) (1 : Matrix ({j : ι // j ≠ q} → A) _ ℂ)) = 1 from one_kronecker_one]
  exact submatrix_one_equiv _

@[simp] theorem unitaryAt_inv (q : ι) (U : unitaryGroup A ℂ) :
    unitaryAt q U⁻¹ = (unitaryAt q U)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← unitaryAt_mul, inv_mul_cancel, unitaryAt_one]

/-- Permutations act on basis vectors by forwarding their basis index. -/
def unitaryPerm (e : Equiv.Perm A) : unitaryGroup A ℂ :=
  ⟨(1 : Matrix A A ℂ).submatrix e.symm (Equiv.refl A),
    submatrix_equiv_mem_unitary.mpr (one_mem _)⟩

@[simp] theorem unitaryPerm_apply (e : Equiv.Perm A) (a b : A) :
    (unitaryPerm e).val a b = if e.symm a = b then 1 else 0 := rfl

@[simp] theorem unitaryPerm_one : unitaryPerm (1 : Equiv.Perm A) = 1 := by
  apply Subtype.ext
  rfl

@[simp] theorem unitaryPerm_mul (e f : Equiv.Perm A) :
    unitaryPerm (e * f) = unitaryPerm e * unitaryPerm f := by
  apply Subtype.ext
  ext a b
  change (if (e * f).symm a = b then (1 : ℂ) else 0) =
    ∑ j, (if e.symm a = j then 1 else 0) * (if f.symm j = b then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

@[simp] theorem unitaryPerm_inv (e : Equiv.Perm A) :
    unitaryPerm e⁻¹ = (unitaryPerm e)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← unitaryPerm_mul, inv_mul_cancel, unitaryPerm_one]

/-- Row-wise application of a local matrix changes only its selected coordinate. -/
theorem unitaryAt_mul_apply (q : ι) (U : unitaryGroup A ℂ)
    (M : Matrix (ι → A) (ι → A) ℂ) (a b : ι → A) :
    ((unitaryAt q U).val * M) a b =
      ∑ x : A, U.val (a q) x * M (Function.update a q x) b := by
  rw [Matrix.mul_apply]
  rw [← (Equiv.funSplitAt q A).symm.sum_comp]
  have hr (p : A × ({j : ι // j ≠ q} → A)) :
      (fun j : {j : ι // j ≠ q} => (Equiv.funSplitAt q A).symm p j) = p.2 := by
    funext j
    simp [Equiv.funSplitAt_symm_apply, j.property]
  simp only [Fintype.sum_prod_type, unitaryAt_apply, hr]
  simp only [Equiv.funSplitAt_symm_apply, ↓reduceDIte, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 2

/-- Local unitaries at different coordinates commute, including on entangled inputs. -/
theorem unitaryAt_commute {q r : ι} (h : q ≠ r) (U V : unitaryGroup A ℂ) :
    Commute (unitaryAt q U) (unitaryAt r V) := by
  apply Subtype.ext
  have hm (M : Matrix (ι → A) (ι → A) ℂ) (a b : ι → A) :
      ((unitaryAt q U).val * ((unitaryAt r V).val * M)) a b =
      ((unitaryAt r V).val * ((unitaryAt q U).val * M)) a b := by
    simp only [unitaryAt_mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    simp only [Function.update_of_ne h, Function.update_of_ne h.symm]
    rw [Function.update_comm h]
    ring
  ext a b
  simpa only [UnitaryGroup.mul_val, mul_one, ← Matrix.mul_assoc] using hm 1 a b

/-- Left multiplication by a permutation matrix just selects the inverse row. -/
theorem unitaryPerm_mul_apply (e : Equiv.Perm A) (M : Matrix A A ℂ) (a b : A) :
    ((unitaryPerm e).val * M) a b = M (e.symm a) b := by
  simp only [Matrix.mul_apply, unitaryPerm_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- A basis permutation independent of a coordinate commutes with every local unitary there. -/
theorem unitaryAt_permutation_commute (q : ι) (U : unitaryGroup A ℂ)
    (e : Equiv.Perm (ι → A))
    (hcoord : ∀ a, e a q = a q)
    (hupdate : ∀ a x, e (Function.update a q x) = Function.update (e a) q x) :
    Commute (unitaryAt q U) (unitaryPerm e) := by
  have hci (a : ι → A) : e.symm a q = a q := by
    simpa using (hcoord (e.symm a)).symm
  have hui (a : ι → A) (x : A) :
      e.symm (Function.update a q x) = Function.update (e.symm a) q x := by
    apply e.injective
    simp only [Equiv.apply_symm_apply, hupdate]
  apply Subtype.ext
  have hm (M : Matrix (ι → A) (ι → A) ℂ) (a b : ι → A) :
      ((unitaryAt q U).val * ((unitaryPerm e).val * M)) a b =
      ((unitaryPerm e).val * ((unitaryAt q U).val * M)) a b := by
    simp only [unitaryAt_mul_apply, unitaryPerm_mul_apply, hci, hui]
  ext a b
  simpa only [UnitaryGroup.mul_val, mul_one, ← Matrix.mul_assoc] using hm 1 a b

/-- A local diagonal matrix remains diagonal on the entire product register. -/
theorem unitaryAt_diagonal (q : ι) (U : unitaryGroup A ℂ) (d : A → ℂ)
    (hdiag : U.val = diagonal d) :
    (unitaryAt q U).val = diagonal (fun a : ι → A => d (a q)) := by
  ext a b
  rw [unitaryAt_apply, hdiag]
  by_cases hab : a = b
  · subst b
    simp
  · by_cases hq : a q = b q
    · have hr : (fun j : {j : ι // j ≠ q} => a j) ≠
          (fun j : {j : ι // j ≠ q} => b j) := by
        intro heq
        apply hab
        funext j
        by_cases hj : j = q
        · simpa [hj] using hq
        · exact congrFun heq ⟨j, hj⟩
      simp [hab, hq, hr]
    · simp [hab, hq]

/-- Diagonal local gates commute with any permutation preserving their coordinate.
Unlike arbitrary local gates, no update-independence hypothesis is needed. -/
theorem unitaryAt_diagonal_permutation_commute (q : ι) (U : unitaryGroup A ℂ)
    (d : A → ℂ) (hdiag : U.val = diagonal d) (e : Equiv.Perm (ι → A))
    (hcoord : ∀ a, e a q = a q) :
    Commute (unitaryAt q U) (unitaryPerm e) := by
  apply Subtype.ext
  change (unitaryAt q U).val * (unitaryPerm e).val =
    (unitaryPerm e).val * (unitaryAt q U).val
  rw [unitaryAt_diagonal q U d hdiag]
  ext a b
  rw [diagonal_mul, mul_diagonal]
  simp only [unitaryPerm_apply]
  by_cases heq : e.symm a = b
  · have hq : a q = b q := by
      simpa [← heq] using hcoord (e.symm a)
    simp [heq, hq]
  · simp [heq]

/-- Moving a diagonal through a basis permutation transports its diagonal entries. -/
theorem unitaryPerm_mul_diagonal (e : Equiv.Perm A) (d : A → ℂ) :
    (unitaryPerm e).val * diagonal d =
      diagonal (fun a => d (e.symm a)) * (unitaryPerm e).val := by
  ext a b
  rw [unitaryPerm_mul_apply, diagonal_mul]
  simp only [unitaryPerm_apply, diagonal_apply]
  by_cases h : e.symm a = b
  · simp [h]
  · simp [h]

/-- Conjugating a diagonal by a permutation reindexes its diagonal function. -/
theorem unitaryPerm_conj_diagonal (e : Equiv.Perm A) (d : A → ℂ) :
    (unitaryPerm e).val * diagonal d * (unitaryPerm e⁻¹).val =
      diagonal (fun a => d (e.symm a)) := by
  have hi : (unitaryPerm e).val * (unitaryPerm e⁻¹).val = 1 := by
    change (unitaryPerm e * unitaryPerm e⁻¹).val = 1
    rw [← unitaryPerm_mul, mul_inv_cancel, unitaryPerm_one]
    rfl
  rw [unitaryPerm_mul_diagonal, Matrix.mul_assoc, hi, Matrix.mul_one]

end Matrix
