/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuantumInfo.States.Pure.Braket
public import ForPhyslib.QuantumInfo.ClassicalInfo.DistributionPMF

/-! # Computational-basis Born distributions and discrete sampling

The outcome weights are the actual squared complex amplitudes. Marginalization is
Mathlib's `PMF.map`; neither a measurement branch nor a selected event is renormalized.
-/

@[expose] public section
noncomputable section
namespace Born
open scoped BigOperators Classical
variable {α β : Type*} [Fintype α]

/-- The computational-basis outcome distribution of a normalized vector. -/
def distribution (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1) :
    ProbDistribution α :=
  ProbDistribution.mk' (fun a => Complex.normSq (ψ a))
    (fun a => Complex.normSq_nonneg (ψ a)) hψ

/-- The same Born distribution in Mathlib's discrete sampling monad. -/
def pmf (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1) : PMF α :=
  (distribution ψ hψ).toPMF

@[simp] theorem pmf_apply (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1) (a : α) :
    pmf ψ hψ a = ENNReal.ofReal (Complex.normSq (ψ a)) := rfl

@[simp] theorem pmf_apply_toReal (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1) (a : α) :
    (pmf ψ hψ a).toReal = Complex.normSq (ψ a) := by
  simp [ENNReal.toReal_ofReal (Complex.normSq_nonneg (ψ a))]

/-- Exact event mass in the unnormalized finite Born-sum convention. -/
theorem event_probability (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1) (s : Set α) :
    ((pmf ψ hψ).toOuterMeasure s).toReal =
      ∑ a, if a ∈ s then Complex.normSq (ψ a) else 0 := by
  classical
  rw [PMF.toOuterMeasure_toReal_eq_sum]
  simp only [pmf_apply_toReal]

/-- Classical postprocessing is a pushforward of the same Born distribution. -/
theorem map_event_probability (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1)
    (f : α → β) (s : Set β) :
    (((pmf ψ hψ).map f).toOuterMeasure s).toReal =
      ∑ a, if f a ∈ s then Complex.normSq (ψ a) else 0 := by
  classical
  rw [PMF.toOuterMeasure_map_apply, event_probability]
  rfl

/-- Point probabilities after classical decoding sum every physical preimage. -/
theorem map_point_probability (ψ : α → ℂ) (hψ : ∑ a, Complex.normSq (ψ a) = 1)
    (f : α → β) (y : β) :
    (((pmf ψ hψ).map f) y).toReal =
      ∑ a, if f a = y then Complex.normSq (ψ a) else 0 := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, map_event_probability]
  simp only [Set.mem_singleton_iff]

/-- Measuring one factor means summing all outcomes of its spectator factor. -/
theorem fst_probability [Fintype β] (ψ : α × β → ℂ)
    (hψ : ∑ a, Complex.normSq (ψ a) = 1) (x : α) :
    (((pmf ψ hψ).map Prod.fst) x).toReal = ∑ y, Complex.normSq (ψ (x,y)) := by
  classical
  rw [map_point_probability, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- Physlib's normalized ket API feeds the same sampler without another norm assumption. -/
def ketPMF (ψ : Ket α) : PMF α := pmf ψ ψ.normalized

end Born
