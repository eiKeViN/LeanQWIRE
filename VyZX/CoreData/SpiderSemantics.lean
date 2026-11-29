/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ZXCore
public import Mathlib.Tactic

/-! # Sparse and basis-state views of ZX spiders

The public matrix semantics is also a sum of computational-basis outer products.
Its sparse view explicitly retains the coincident nullary contributions.
-/

@[expose] public section
namespace VyZX

open scoped BigOperators Matrix

theorem constant_false_eq_true_iff (n : Nat) :
    constant n false = constant n true ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hh := congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩
    cases hh
  · intro hn
    subst n
    exact Subsingleton.elim _ _

/-- Sparse view matching the source's special handling of the nullary spider. -/
noncomputable def zSpiderSparse (n m : Nat) (α : ℝ) : Operator n m := fun y x =>
  if y = constant m false ∧ x = constant n false then
    if n = 0 ∧ m = 0 then 1 + phase α else 1
  else if y = constant m true ∧ x = constant n true then phase α else 0

theorem zSpiderMatrix_eq_sparse (n m : Nat) (α : ℝ) :
    zSpiderMatrix n m α = zSpiderSparse n m α := by
  ext y x
  by_cases hf : y = constant m false ∧ x = constant n false
  · rcases hf with ⟨rfl, rfl⟩
    simp only [zSpiderMatrix, zSpiderSparse, and_self, ite_true,
      constant_false_eq_true_iff]
    split_ifs <;> simp_all
  · simp [zSpiderMatrix, zSpiderSparse, hf]

/-- Tensor product amplitude of a constant computational-basis state. -/
def basisAmplitude (n : Nat) (b : Bool) (x : SQIR.Register n) : ℂ :=
  ∏ q, if x q = b then 1 else 0

theorem basisAmplitude_eq (n : Nat) (b : Bool) (x : SQIR.Register n) :
    basisAmplitude n b x = if x = constant n b then 1 else 0 := by
  classical
  by_cases hx : x = constant n b
  · subst x
    simp [basisAmplitude, constant]
  · obtain ⟨q, hq⟩ : ∃ q, x q ≠ b := by
      by_contra hh
      apply hx
      funext q
      exact not_exists_not.mp hh q
    rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

/-- Dirac outer-product view, using tensor products of |0⟩ and |1⟩ amplitudes. -/
noncomputable def zSpiderDirac (n m : Nat) (α : ℝ) : Operator n m := fun y x =>
  basisAmplitude m false y * basisAmplitude n false x +
    phase α * (basisAmplitude m true y * basisAmplitude n true x)

theorem zSpiderMatrix_eq_dirac (n m : Nat) (α : ℝ) :
    zSpiderMatrix n m α = zSpiderDirac n m α := by
  ext y x
  simp only [zSpiderDirac, basisAmplitude_eq, zSpiderMatrix]
  split_ifs <;> simp_all

/-- Evaluation equivalence on a one-wire computational basis. -/
def registerOneEquiv : SQIR.Register 1 ≃ Bool where
  toFun x := x 0
  invFun b := constant 1 b
  left_inv x := by funext q; fin_cases q; rfl
  right_inv _ := rfl

@[simp] theorem register_one_eq_constant_iff (x : SQIR.Register 1) (b : Bool) :
    x = constant 1 b ↔ x 0 = b := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext q
    fin_cases q
    exact h

/-- The one-wire green spider uses the same exact phase convention as Physlib. -/
theorem zSpiderMatrix_one_one_phase (α : ℝ) :
    zSpiderMatrix 1 1 α = (Qubit.phase α).val.submatrix
      (fun y : SQIR.Register 1 => finTwoEquiv.symm (y 0))
      (fun x : SQIR.Register 1 => finTwoEquiv.symm (x 0)) := by
  ext y x
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [zSpiderMatrix, register_one_eq_constant_iff, Qubit.phase,
      finTwoEquiv, phase, hy, hx]

@[simp] theorem phase_pi : phase Real.pi = -1 := by
  simp [phase]

/-- Pauli Z is represented without discarding a scalar. -/
theorem zSpiderMatrix_pi (y x : SQIR.Register 1) :
    zSpiderMatrix 1 1 Real.pi y x = Qubit.Z.val
      (finTwoEquiv.symm (y 0)) (finTwoEquiv.symm (x 0)) := by
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [zSpiderMatrix, register_one_eq_constant_iff, Qubit.Z,
      finTwoEquiv, hy, hx]

theorem sum_register_one {M : Type*} [AddCommMonoid M] (f : SQIR.Register 1 → M) :
    ∑ x, f x = f (constant 1 false) + f (constant 1 true) := by
  rw [← registerOneEquiv.symm.sum_comp]
  change (∑ b : Bool, f (constant 1 b)) = _
  simp [add_comm]

/-- Fusion across one connecting wire, at all external arities and real angles. -/
theorem zSpiderMatrix_fusion (n m : Nat) (α β : ℝ) :
    zSpiderMatrix 1 m β * zSpiderMatrix n 1 α = zSpiderMatrix n m (α + β) := by
  ext y x
  simp only [Matrix.mul_apply, sum_register_one, zSpiderMatrix]
  have h01 : constant 1 false ≠ constant 1 true := by
    simp [constant_false_eq_true_iff]
  have h10 := Ne.symm h01
  simp only [h01, h10, and_false, false_and, ite_false, and_true, true_and]
  rw [phase_add]
  split_ifs <;> simp_all <;> ring

/-- Multiplication by a green spider needs only the two constant input rows. -/
theorem zSpiderMatrix_mul {n k m : Nat} (α : ℝ) (A : Operator n k)
    (y : SQIR.Register m) (x : SQIR.Register n) :
    (zSpiderMatrix k m α * A) y x =
      (if y = constant m false then A (constant k false) x else 0) +
      (if y = constant m true then phase α * A (constant k true) x else 0) := by
  classical
  simp only [Matrix.mul_apply, zSpiderMatrix, add_mul, Finset.sum_add_distrib]
  simp [ite_and, ite_mul]

/-- Multiplication into a green spider needs only its two constant output columns. -/
theorem mul_zSpiderMatrix {n k m : Nat} (α : ℝ) (A : Operator k m)
    (y : SQIR.Register m) (x : SQIR.Register n) :
    (A * zSpiderMatrix n k α) y x =
      (if x = constant n false then A y (constant k false) else 0) +
      (if x = constant n true then A y (constant k true) * phase α else 0) := by
  classical
  simp only [Matrix.mul_apply, zSpiderMatrix, mul_add, Finset.sum_add_distrib]
  simp [ite_and, mul_ite]

end VyZX
