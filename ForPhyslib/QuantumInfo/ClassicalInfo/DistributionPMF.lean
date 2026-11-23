/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuantumInfo.ClassicalInfo.Distribution
public import ForMathlib.Probability.ProbabilityMassFunction.FiniteEvents

/-! # Physlib finite distributions and Mathlib PMFs

The conversion is lossless. Quantum outcome distributions can use Physlib's real
probability API and Mathlib's discrete sampling monad without maintaining two models.
-/

@[expose] public section
noncomputable section
namespace ProbDistribution
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]

/-- A finite Physlib distribution as Mathlib's discrete probability mass function. -/
def toPMF (d : ProbDistribution α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (d a : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => Prob.zero_le_coe)]
    simp)

@[simp] theorem toPMF_apply (d : ProbDistribution α) (a : α) :
    d.toPMF a = ENNReal.ofReal (d a : ℝ) := rfl

@[simp] theorem toPMF_apply_toReal (d : ProbDistribution α) (a : α) :
    (d.toPMF a).toReal = (d a : ℝ) := by
  simp [ENNReal.toReal_ofReal Prob.zero_le_coe]

/-- Every PMF on a finite set is a Physlib distribution. -/
def ofPMF (p : PMF α) : ProbDistribution α :=
  ProbDistribution.mk' (fun a => (p a).toReal) (fun _ => ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one p)

@[simp] theorem ofPMF_apply (p : PMF α) (a : α) :
    ((ofPMF p) a : ℝ) = (p a).toReal := rfl

@[simp] theorem toPMF_ofPMF (p : PMF α) : (ofPMF p).toPMF = p := by
  ext a
  exact ENNReal.ofReal_toReal (p.apply_ne_top a)

@[simp] theorem ofPMF_toPMF (d : ProbDistribution α) : ofPMF d.toPMF = d := by
  ext a
  exact toPMF_apply_toReal d a

/-- The two finite probability representations are equivalent. -/
def equivPMF : ProbDistribution α ≃ PMF α where
  toFun := toPMF
  invFun := ofPMF
  left_inv := ofPMF_toPMF
  right_inv := toPMF_ofPMF

/-- Exact real event probability in the Physlib finite-sum convention. -/
theorem event_probability (d : ProbDistribution α) (s : Set α) :
    (d.toPMF.toOuterMeasure s).toReal = ∑ a, if a ∈ s then (d a : ℝ) else 0 := by
  classical
  rw [PMF.toOuterMeasure_toReal_eq_sum]
  simp only [toPMF_apply_toReal]

/-- A uniform classical sampler turns favorable cardinalities into event probabilities. -/
theorem uniform_event_probability [Nonempty α] (s : Set α) :
    (((uniform : ProbDistribution α).toPMF).toOuterMeasure s).toReal =
      ((Finset.univ.filter (fun a => a ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [event_probability]
  simp only [uniform_def, Finset.card_univ, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul]
  ring

end ProbDistribution
