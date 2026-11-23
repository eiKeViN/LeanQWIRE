/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic

/-! # Computational projectors, definite-coordinate vectors and Pauli X
-/

@[expose] public section
namespace SQIR.Measurement

open scoped ComplexOrder

/-- Source `proj`: select a classical value at one bounded register position. -/
def projector {n : Nat} (q : Fin n) (outcome : Bool) : Matrix (Register n) (Register n) ℂ :=
  Matrix.diagonal (fun x => if x q = outcome then 1 else 0)

@[simp] theorem projector_apply {n : Nat} (q : Fin n) (outcome : Bool) (x y : Register n) :
    projector q outcome x y = if x = y ∧ x q = outcome then 1 else 0 := by
  simp [projector, Matrix.diagonal_apply, ite_and]

/-- Projecting an amplitude vector deletes precisely the unsupported coordinates. -/
@[simp] theorem projector_mulVec {n : Nat} (q : Fin n) (outcome : Bool)
    (ψ : Register n → ℂ) (x : Register n) :
    (projector q outcome).mulVec ψ x = if x q = outcome then ψ x else 0 := by
  simp only [projector, Matrix.mulVec_diagonal]
  split <;> simp_all

@[simp] theorem projector_selfadjoint {n : Nat} (q : Fin n) (outcome : Bool) :
    (projector q outcome).conjTranspose = projector q outcome := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

@[simp] theorem projector_idempotent {n : Nat} (q : Fin n) (outcome : Bool) :
    projector q outcome * projector q outcome = projector q outcome := by
  simp only [projector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

/-- Distinct outcomes are orthogonal as actual amplitude operators. -/
theorem projector_orthogonal {n : Nat} (q : Fin n) (a b : Bool) (hab : a ≠ b) :
    projector q a * projector q b = 0 := by
  simp only [projector, Matrix.diagonal_mul_diagonal]
  have hfun : (fun x : Register n =>
      (if x q = a then (1 : ℂ) else 0) * (if x q = b then 1 else 0)) = fun _ => 0 := by
    funext x
    by_cases ha : x q = a <;> by_cases hb : x q = b <;> simp_all
  rw [hfun]
  exact Matrix.diagonal_zero

@[simp] theorem projector_complete {n : Nat} (q : Fin n) :
    projector q false + projector q true = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    cases hq : x q <;> simp [hq]
  · simp [hxy]

/-- Every pair of computational-coordinate projectors commute, also at the same position. -/
theorem projector_commute {n : Nat} (q r : Fin n) (a b : Bool) :
    Commute (projector q a) (projector r b) := Matrix.commute_diagonal _ _

@[simp] theorem projector_mulVec_zero {n : Nat} (q : Fin n) (outcome : Bool) :
    (projector q outcome).mulVec 0 = 0 := by simp

/-- A basis vector either survives unchanged or becomes exactly zero. -/
theorem projector_basis {n : Nat} (q : Fin n) (outcome : Bool) (x : Register n) :
    (projector q outcome).mulVec (Pi.single x (1 : ℂ)) =
      if x q = outcome then Pi.single x 1 else 0 := by
  by_cases hx : x q = outcome
  all_goals funext y
  all_goals by_cases hy : y = x
  all_goals first
    | (subst y; simp [hx])
    | simp [hx, hy]

/-- Source `classical`: the selected coordinate has a definite value in an amplitude vector. -/
def Classical {n : Nat} (q : Fin n) (outcome : Bool) (ψ : Register n → ℂ) : Prop :=
  (projector q outcome).mulVec ψ = ψ

theorem classical_iff_support {n : Nat} (q : Fin n) (outcome : Bool)
    (ψ : Register n → ℂ) :
    Classical q outcome ψ ↔ ∀ x, x q ≠ outcome → ψ x = 0 := by
  constructor
  · intro h x hx
    have he := congrFun h x
    simpa only [projector_mulVec, hx, ↓reduceIte] using he.symm
  · intro h
    funext x
    by_cases hx : x q = outcome <;> simp [projector_mulVec, hx, h x]

@[simp] theorem classical_zero {n : Nat} (q : Fin n) (outcome : Bool) :
    Classical q outcome (0 : Register n → ℂ) := by simp [Classical]

/-- Every selected component has precisely the claimed classical coordinate. -/
theorem classical_projector {n : Nat} (q : Fin n) (outcome : Bool)
    (ψ : Register n → ℂ) : Classical q outcome ((projector q outcome).mulVec ψ) := by
  rw [classical_iff_support]
  intro x hx
  simp [hx]

theorem classical_basis {n : Nat} (q : Fin n) (x : Register n) :
    Classical q (x q) (Pi.single x (1 : ℂ)) := by
  unfold Classical
  rw [projector_basis]
  simp

/-- The opposite outcome is impossible on a vector whose selected coordinate is definite. -/
theorem classical_opposite_zero {n : Nat} (q : Fin n) (outcome : Bool)
    {ψ : Register n → ℂ} (h : Classical q outcome ψ) :
    (projector q (!outcome)).mulVec ψ = 0 := by
  calc
    _ = (projector q (!outcome)).mulVec ((projector q outcome).mulVec ψ) := by rw [h]
    _ = 0 := by
      rw [Matrix.mulVec_mulVec, projector_orthogonal q (!outcome) outcome
        (by cases outcome <;> decide), Matrix.zero_mulVec]

/-- Basis action of Pauli X at one selected coordinate. -/
def flipPerm {n : Nat} (q : Fin n) : Equiv.Perm (Register n) where
  toFun a := Function.update a q (!(a q))
  invFun a := Function.update a q (!(a q))
  left_inv a := by
    funext r
    by_cases hr : r = q
    · subst r; simp
    · simp [hr]
  right_inv a := by
    funext r
    by_cases hr : r = q
    · subst r; simp
    · simp [hr]

/-- Reuse the same Physlib X gate as the unitary circuit semantics. -/
noncomputable def flip {n : Nat} (q : Fin n) : Matrix.unitaryGroup (Register n) ℂ :=
  (Gate.x q).matrix

theorem flip_matrix {n : Nat} (q : Fin n) : flip q = Matrix.unitaryPerm (flipPerm q) := by
  apply Subtype.ext
  have hm (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
      ((flip q).val * M) a b = M (Function.update a q (!(a q))) b := by
    rw [flip, Gate.matrix, Matrix.unitaryAt_mul_apply]
    cases a q <;> simp [qubitUnitary, Qubit.X, finTwoEquiv]
  ext a b
  simpa [Matrix.unitaryPerm_apply, flipPerm, Matrix.one_apply] using hm 1 a b


end SQIR.Measurement
