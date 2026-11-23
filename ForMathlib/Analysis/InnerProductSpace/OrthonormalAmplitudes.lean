/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Finite orthonormal amplitudes and Born marginals

The explicit finite-sum Gram contract is transported to the existing Euclidean
inner product; the result is the usual finite Parseval identity. No additional
inner-product or amplitude semantics is introduced.
-/

@[expose] public section
namespace Complex
open scoped BigOperators

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]

/-- Finite orthonormal amplitudes preserve the squared norm of their coefficients. -/
theorem sum_normSq_linearCombination_of_orthonormal (ψ : J → X → ℂ)
    (hψ : ∀ i j, ∑ x, (starRingEnd ℂ) (ψ i x) * ψ j x = if i=j then 1 else 0)
    (c : J → ℂ) :
    (∑ x, normSq (∑ j, c j * ψ j x)) = ∑ j, normSq (c j) := by
  let v : J → EuclideanSpace ℂ X := fun j => WithLp.toLp 2 (ψ j)
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simpa [v, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hψ i j
  have hs := hv.inner_sum c c Finset.univ
  have he (x : X) : (∑ j, c j • v j) x = ∑ j, c j * ψ j x := by
    simp [v]
  simp only [PiLp.inner_apply, RCLike.inner_apply, he, mul_conj,
    ← normSq_eq_conj_mul_self] at hs
  simpa using congrArg Complex.re hs

/-- A common coherent weight contributes its squared norm to the physical marginal. -/
theorem sum_normSq_weighted_linearCombination_of_orthonormal (ψ : J → X → ℂ)
    (hψ : ∀ i j, ∑ x, (starRingEnd ℂ) (ψ i x) * ψ j x = if i=j then 1 else 0)
    (w : ℂ) (c : J → ℂ) :
    (∑ x, normSq (∑ j, (w*c j) * ψ j x)) = normSq w * ∑ j, normSq (c j) := by
  rw [sum_normSq_linearCombination_of_orthonormal ψ hψ]
  simp only [map_mul, Finset.mul_sum]

end Complex
