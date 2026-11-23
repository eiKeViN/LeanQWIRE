/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Relabel
public import SQIR.Syntax.ProgramGates
public import Mathlib.Data.List.FinRange

/-! # Bijective logical-to-physical layouts

A layout maps logical operands to physical positions. Its inverse maps physical positions back
to logical operands. Physical swaps multiply on the left. Raw tables are explicitly checked.
-/

@[expose] public section
namespace VOQC

abbrev Layout (n : Nat) := Equiv.Perm (Fin n)

namespace Layout

def physical {n} (lay : Layout n) (logical : Fin n) : Fin n := lay logical
def logical {n} (lay : Layout n) (physical : Fin n) : Fin n := lay.symm physical

@[simp] theorem logical_physical {n} (lay : Layout n) (l : Fin n) :
    logical lay (physical lay l) = l := lay.symm_apply_apply l
@[simp] theorem physical_logical {n} (lay : Layout n) (p : Fin n) :
    physical lay (logical lay p) = p := lay.apply_symm_apply p

def swapPhysical {n} (lay : Layout n) (a b : Fin n) : Layout n := Equiv.swap a b * lay

@[simp] theorem swapPhysical_apply {n} (lay : Layout n) (a b l : Fin n) :
    swapPhysical lay a b l = Equiv.swap a b (lay l) := rfl

@[simp] theorem swapPhysical_twice {n} (lay : Layout n) (a b : Fin n) :
    swapPhysical (swapPhysical lay a b) a b = lay := by
  simp only [swapPhysical, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Check both directions of a finite table instead of accepting an unchecked inverse. -/
def checkPair {n} (forward backward : Fin n → Fin n) : Option (Layout n) :=
  if h : (∀ l, backward (forward l) = l) ∧ (∀ p, forward (backward p) = p) then
    some ⟨forward, backward, h.1, h.2⟩
  else none

@[simp] theorem checkPair_iff {n} (forward backward : Fin n → Fin n) :
    (checkPair forward backward).isSome = true ↔
      (∀ l, backward (forward l) = l) ∧ (∀ p, forward (backward p) = p) := by
  simp only [checkPair]
  split_ifs <;> simp_all

@[simp] theorem checkPair_roundtrip {n} (lay : Layout n) :
    checkPair lay lay.symm = some lay := by
  simp [checkPair, lay.symm_apply_apply, lay.apply_symm_apply]
  apply Equiv.ext
  intro q
  rfl

/-- Source I/O convention: entry p is the logical qubit at physical position p. -/
def toList {n} (lay : Layout n) : List Nat := List.ofFn (fun p : Fin n => (lay.symm p).val)

def inverseCandidate {n} (backward : Fin n → Fin n) (l : Fin n) : Fin n :=
  ((List.finRange n).find? (fun p => decide (backward p = l))).getD l

private theorem find_equal {A : Type*} [DecidableEq A] (x : A) (xs : List A) (hx : x ∈ xs) :
    xs.find? (fun y => decide (y = x)) = some x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases ha : a = x
    · subst a; simp
    · simp [Ne.symm ha] at hx
      simpa [List.find?, ha] using ih hx

@[simp] private theorem inverseCandidate_perm {n} (lay : Layout n) (l : Fin n) :
    inverseCandidate lay.symm l = lay l := by
  simp only [inverseCandidate, lay.symm_apply_eq]
  rw [find_equal (lay l) (List.finRange n) (by simp)]
  rfl

/-- Parse a physical-to-logical table, checking width, bounds, and both inverse equations. -/
def checkList {n} (xs : List Nat) : Option (Layout n) :=
  if hlen : xs.length = n then
    if hb : ∀ p : Fin n, xs[p.val]'(by omega) < n then
      let backward : Fin n → Fin n := fun p => ⟨xs[p.val]'(by omega), hb p⟩
      checkPair (inverseCandidate backward) backward
    else none
  else none

@[simp] theorem checkList_roundtrip {n} (lay : Layout n) : checkList (toList lay) = some lay := by
  simp [checkList, toList, inverseCandidate_perm, checkPair, lay.symm_apply_apply,
    lay.apply_symm_apply]
  apply Equiv.ext
  intro q
  exact inverseCandidate_perm lay q

private theorem checkPair_backward {n} {f b : Fin n → Fin n} {lay : Layout n}
    (h : checkPair f b = some lay) : ∀ p, lay.symm p = b p := by
  unfold checkPair at h
  split_ifs at h
  · cases h
    intro p
    rfl

/-- Successful checking reconstructs the exact input table; no entry is silently dropped. -/
theorem toList_of_checkList {n} {xs : List Nat} {lay : Layout n}
    (h : checkList xs = some lay) : toList lay = xs := by
  unfold checkList at h
  split_ifs at h with hlen hb
  · have hback := checkPair_backward h
    apply List.ext_getElem
    · simp [toList, hlen]
    · intro i hi hj
      have hn : i < n := by simpa [toList] using hi
      have he := congrArg Fin.val (hback ⟨i, hn⟩)
      simpa [toList] using he

/-- The finite register permutation induced by the layout. -/
noncomputable def matrix {n} (lay : Layout n) : Matrix.unitaryGroup (SQIR.Register n) ℂ :=
  Matrix.unitaryPerm (SQIR.Register.relabel lay)

private theorem register_mul {n} (e f : Layout n) :
    SQIR.Register.relabel (e*f) = SQIR.Register.relabel e * SQIR.Register.relabel f := by
  ext x q
  rfl

@[simp] theorem matrix_one {n} : matrix (1 : Layout n) = 1 := by
  rw [matrix]
  have h : SQIR.Register.relabel (1 : Layout n) = 1 := by ext x q; rfl
  rw [h, Matrix.unitaryPerm_one]

theorem matrix_mul {n} (e f : Layout n) : matrix (e*f) = matrix e * matrix f := by
  simp only [matrix, register_mul, Matrix.unitaryPerm_mul]

@[simp] theorem matrix_inv {n} (lay : Layout n) : matrix lay⁻¹ = (matrix lay)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← matrix_mul, inv_mul_cancel, matrix_one]

/-- Swapping physical positions composes the actual basis permutation in execution order. -/
theorem matrix_swapPhysical {n} (lay : Layout n) (a b : Fin n) :
    matrix (swapPhysical lay a b) = matrix (Equiv.swap a b) * matrix lay := matrix_mul _ _

theorem matrix_swap_eq_program {n} (a b : Fin n) (hab : a ≠ b) :
    matrix (Equiv.swap a b) = (SQIR.UnitaryProgram.SWAP a b hab).matrix :=
  (SQIR.UnitaryProgram.SWAP_matrix a b hab).symm

/-- The matrix frame identity connects operand renaming with a concrete basis permutation. -/
theorem matrix_conjugation {n} (lay : Layout n)
    (U : Matrix.unitaryGroup (SQIR.Register n) ℂ) :
    Matrix.unitaryTransport (SQIR.Register.relabel lay).symm U =
      matrix lay * U * (matrix lay)⁻¹ := by
  apply Subtype.ext
  ext a b
  simp only [matrix, ← Matrix.unitaryPerm_inv, Matrix.UnitaryGroup.mul_val,
    Matrix.unitaryTransport_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.unitaryPerm_mul_apply, Matrix.unitaryPerm_apply]
  change U.val ((SQIR.Register.relabel lay).symm a) ((SQIR.Register.relabel lay).symm b) =
    ∑ j, U.val ((SQIR.Register.relabel lay).symm a) j *
      (if (SQIR.Register.relabel lay) j = b then 1 else 0)
  simp only [← (SQIR.Register.relabel lay).eq_symm_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem matrix_intertwining {n} (lay : Layout n)
    (U : Matrix.unitaryGroup (SQIR.Register n) ℂ) :
    Matrix.unitaryTransport (SQIR.Register.relabel lay).symm U * matrix lay = matrix lay * U := by
  rw [matrix_conjugation, mul_assoc, inv_mul_cancel, mul_one]

end Layout
end VOQC
