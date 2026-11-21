/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Matrices supported by a binary relation -/

@[expose] public section

namespace Matrix

variable {A B R : Type*}

/-- Every matrix entry outside the relation `r` vanishes. -/
def IsSupportedBy [Zero R] (r : A → A → Prop) (ρ : Matrix A A R) : Prop :=
  ∀ i j, ¬ r i j → ρ i j = 0

variable {r : A → A → Prop}

/-- The zero matrix satisfies every support relation. -/
theorem isSupportedBy_zero [Zero R] : IsSupportedBy r (0 : Matrix A A R) :=
  fun _ _ _ => rfl

/-- Enlarging the allowed relation preserves the support condition. -/
theorem IsSupportedBy.mono [Zero R] {ρ : Matrix A A R} (hρ : IsSupportedBy r ρ)
    {s : A → A → Prop} (hrs : ∀ i j, r i j → s i j) : IsSupportedBy s ρ :=
  fun i j hij => hρ i j (fun h => hij (hrs i j h))

/-- Addition preserves a common support relation. -/
theorem IsSupportedBy.add [AddZeroClass R] {ρ σ : Matrix A A R}
    (hρ : IsSupportedBy r ρ) (hσ : IsSupportedBy r σ) : IsSupportedBy r (ρ + σ) := by
  intro i j hij
  simp [hρ i j hij, hσ i j hij]

/-- Scalar multiplication preserves the support relation. -/
theorem IsSupportedBy.smul {S : Type*} [Zero R] [SMulZeroClass S R]
    {ρ : Matrix A A R} (hρ : IsSupportedBy r ρ) (a : S) : IsSupportedBy r (a • ρ) := by
  intro i j hij
  simp [hρ i j hij]

/-- A matrix unit is supported by any relation containing its index pair. -/
theorem isSupportedBy_single [Zero R] [DecidableEq A] {i j : A}
    (h : r i j) (a : R) : IsSupportedBy r (Matrix.single i j a) := by
  intro k l hkl
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp_all [Matrix.single]

/-- A submatrix inherits any relation implied by the source relation on its selected indices. -/
theorem IsSupportedBy.submatrix [Zero R] {ρ : Matrix A A R} (hρ : IsSupportedBy r ρ)
    (f : B → A) {s : B → B → Prop} (hfs : ∀ i j, r (f i) (f j) → s i j) :
    IsSupportedBy s (ρ.submatrix f f) :=
  fun i j hij => hρ (f i) (f j) (fun h => hij (hfs i j h))

/-- The identity matrix is supported by every reflexive relation. -/
theorem isSupportedBy_one [Zero R] [One R] [DecidableEq A] (hr : ∀ i, r i i) :
    IsSupportedBy r (1 : Matrix A A R) := by
  intro i j hij
  by_cases heq : i = j
  · subst j
    exact (hij (hr i)).elim
  · exact Matrix.one_apply_ne heq

/-- Matrix multiplication preserves support in a transitive relation. -/
theorem IsSupportedBy.mul [Fintype A] [NonUnitalNonAssocSemiring R]
    {ρ σ : Matrix A A R} (hρ : IsSupportedBy r ρ) (hσ : IsSupportedBy r σ)
    (hr : ∀ ⦃i j k⦄, r i j → r j k → r i k) : IsSupportedBy r (ρ * σ) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : r i k
  · rw [hσ k j (fun hkj => hij (hr hik hkj)), mul_zero]
  · rw [hρ i k hik, zero_mul]

/-- Taking the adjoint preserves support in a symmetric relation. -/
theorem IsSupportedBy.conjTranspose [AddMonoid R] [StarAddMonoid R]
    {ρ : Matrix A A R} (hρ : IsSupportedBy r ρ) (hr : ∀ ⦃i j⦄, r i j → r j i) :
    IsSupportedBy r ρ.conjTranspose := by
  intro i j hij
  change star (ρ j i) = 0
  rw [hρ j i (fun hji => hij (hr hji)), star_zero]

end Matrix
