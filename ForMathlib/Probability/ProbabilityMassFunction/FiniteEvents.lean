/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Finite real probability and lower bounds for sequential discrete sampling

The definitions of distributions, sampling composition and event mass are Mathlib's
`PMF`, `PMF.bind` and `toOuterMeasure`. These lemmas bridge their ENNReal formulation
to the finite real sums used in numerical and quantum algorithms.
-/

@[expose] public section
namespace PMF
open scoped BigOperators Classical
open ENNReal
variable {α β : Type*}

/-- Finite PMF weights, read as real numbers, sum to one. -/
theorem sum_toReal_eq_one [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have h : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [h, ENNReal.toReal_one]

/-- Exact event probability as the finite sum of real PMF weights. -/
theorem toOuterMeasure_toReal_eq_sum [Fintype α] (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal = ∑ a, if a ∈ s then (p a).toReal else 0 := by
  classical
  rw [p.toOuterMeasure_apply, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : a ∈ s <;> simp [h]
  · intro a _
    by_cases h : a ∈ s <;> simp [h, p.apply_ne_top a]

/-- Every discrete event has finite mass. -/
theorem toOuterMeasure_ne_top (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ∞ := by
  rw [toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top s

/-- Exact real law of total probability for a finite first sample. -/
theorem toOuterMeasure_bind_toReal [Fintype α] (p : PMF α) (q : α → PMF β) (s : Set β) :
    ((p.bind q).toOuterMeasure s).toReal =
      ∑ a, (p a).toReal * ((q a).toOuterMeasure s).toReal := by
  rw [toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) (toOuterMeasure_ne_top (q a) s)

/-- A lower bound only on favorable first-stage outcomes suffices. No division by
or conditioning on a potentially zero-probability event is required. -/
theorem toOuterMeasure_bind_ge_mul (p : PMF α) (q : α → PMF β)
    (good : Set α) (event : Set β) (b : ℝ≥0∞)
    (h : ∀ a ∈ good, b ≤ (q a).toOuterMeasure event) :
    p.toOuterMeasure good * b ≤ (p.bind q).toOuterMeasure event := by
  classical
  rw [toOuterMeasure_bind_apply, toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro a
  by_cases ha : a ∈ good
  · simpa [Set.indicator_apply, ha] using mul_le_mul' (le_refl (p a)) (h a ha)
  · simp [ha]

/-- Two-stage success lower bounds multiply. -/
theorem toOuterMeasure_bind_ge_product (p : PMF α) (q : α → PMF β)
    (good : Set α) (event : Set β) (a b : ℝ≥0∞)
    (ha : a ≤ p.toOuterMeasure good)
    (hb : ∀ x ∈ good, b ≤ (q x).toOuterMeasure event) :
    a*b ≤ (p.bind q).toOuterMeasure event :=
  (mul_le_mul' ha (le_refl b)).trans (toOuterMeasure_bind_ge_mul p q good event b hb)

/-- The same composition rule in the ordinary real inequalities used by finite algorithms. -/
theorem toOuterMeasure_bind_toReal_ge_product (p : PMF α) (q : α → PMF β)
    (good : Set α) (event : Set β) (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ (p.toOuterMeasure good).toReal)
    (hb : ∀ x ∈ good, b ≤ ((q x).toOuterMeasure event).toReal) :
    a*b ≤ ((p.bind q).toOuterMeasure event).toReal := by
  have h := toOuterMeasure_bind_ge_product p q good event (ENNReal.ofReal a) (ENNReal.ofReal b)
    ((ENNReal.ofReal_le_iff_le_toReal (toOuterMeasure_ne_top p good)).mpr ha)
    (fun x hx => (ENNReal.ofReal_le_iff_le_toReal (toOuterMeasure_ne_top (q x) event)).mpr (hb x hx))
  have hr := ENNReal.toReal_mono (toOuterMeasure_ne_top (p.bind q) event) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0] using hr

/-- Distinct favorable indices contribute distinct physical outcomes. This is the
finite counting bridge from injective nearest-grid samples to total Born success. -/
theorem toOuterMeasure_toReal_ge_injective [Fintype β] (p : PMF β)
    (s : Finset α) (f : α → β) (hf : Function.Injective f) (event : Set β) (c : ℝ)
    (hmem : ∀ x ∈ s, f x ∈ event)
    (hpoint : ∀ x ∈ s, c ≤ (p (f x)).toReal) :
    (s.card : ℝ)*c ≤ (p.toOuterMeasure event).toReal := by
  classical
  calc
    _ = ∑ x ∈ s, c := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ s, (p (f x)).toReal := Finset.sum_le_sum hpoint
    _ = ∑ y ∈ s.image f, if y ∈ event then (p y).toReal else 0 := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [hmem x hx]
      · intro x _ y _ h
        exact hf h
    _ ≤ ∑ y, if y ∈ event then (p y).toReal else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro x _ _
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    _ = _ := (toOuterMeasure_toReal_eq_sum p event).symm

end PMF
