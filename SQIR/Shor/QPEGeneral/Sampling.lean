/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Probability
public import SQIR.Examples.QPE.Basic

/-! # Actual native circuit outcomes and QPE partial measurement as PMFs -/

@[expose] public section
noncomputable section
namespace SQIR.Shor
open scoped BigOperators

/-- The actual emitted native circuit supplies the normalized Born sampler. -/
def circuitPMF {n : Nat} (c : UnitaryProgram n) (ψ : Register n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) : PMF (Register n) :=
  Born.pmf (c.lower.matrix.val.mulVec ψ)
    ((Matrix.unitaryGroup.sum_normSq_mulVec c.lower.matrix ψ).trans hψ)

/-- The compiled sampler and the high-level circuit semantics have the same point probabilities. -/
@[simp] theorem circuitPMF_apply_toReal {n : Nat} (c : UnitaryProgram n)
    (ψ : Register n → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) (x : Register n) :
    (circuitPMF c ψ hψ x).toReal = Complex.normSq (c.matrix.val.mulVec ψ x) := by
  simp only [circuitPMF, Born.pmf_apply_toReal, UnitaryProgram.lower_correct]

/-- The estimator marginal is exactly the previously verified QPE outcome probability.
All target and workspace coordinates are summed, with no postselection or normalization. -/
theorem estimator_probability {k n : Nat} (ψ : Register (k+n) → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) (z : Register k) :
    (((Born.pmf ψ hψ).map (fun a => ((Register.splitAdd k n) a).1)) z).toReal =
      Examples.QPE.outcomeProbability ψ z := by
  classical
  rw [Born.map_point_probability]
  rw [← (Register.splitAdd k n).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Examples.QPE.outcomeProbability]

end SQIR.Shor
