/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic

/-! # Unitary action preserves finite squared complex amplitudes -/

@[expose] public section
namespace Matrix
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Finite Born normalization is preserved by every unitary operator. -/
theorem unitaryGroup.sum_normSq_mulVec (U : unitaryGroup α ℂ) (ψ : α → ℂ) :
    ∑ a, Complex.normSq (U.val.mulVec ψ a) = ∑ a, Complex.normSq (ψ a) := by
  have hU : U.val.conjTranspose * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using U.property.1
  have hi : star (U.val.mulVec ψ) ⬝ᵥ U.val.mulVec ψ = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hU, Matrix.vecMul_one]
  have hr := congrArg Complex.re hi
  simpa [dotProduct, Complex.mul_re, Complex.normSq_apply] using hr

end Matrix
