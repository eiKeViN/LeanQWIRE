/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Two-adic order strata in finite cyclic groups

In an even cyclic group, every fixed two-adic valuation of the element order occupies at
most half of the group. This uses the kernel of the half-cardinality power map, rather than
translation by an arbitrary involution.
-/

@[expose] public section

namespace Nat

/-- A divisor of a positive number survives division by a prime exactly when its prime
valuation is strictly smaller. -/
theorem dvd_div_prime_iff_multiplicity_lt {p a b : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hpb : p ∣ b) (hab : a ∣ b) :
    a ∣ b / p ↔ multiplicity p a < multiplicity p b := by
  obtain ⟨k, rfl⟩ := hab
  have hk : k ≠ 0 := (Nat.pos_of_mul_pos_left hb).ne'
  rw [Nat.dvd_div_iff_mul_dvd hpb, Nat.mul_comm p a,
    Nat.mul_dvd_mul_iff_left ha, Nat.multiplicity_mul ha.ne' hk,
    dvd_iff_multiplicity_ne_zero hk]
  omega

end Nat

namespace IsCyclic

variable (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G]
  [DecidableEq G]

/-- The half-cardinality power map has a kernel of exactly half the group. -/
theorem card_pow_half_eq_one (heven : Even (Fintype.card G)) :
    (Finset.univ.filter (fun x : G => x ^ (Fintype.card G / 2) = 1)).card =
      Fintype.card G / 2 := by
  classical
  have hk := IsCyclic.card_powMonoidHom_ker G (Fintype.card G / 2)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd heven.two_dvd)] at hk
  simpa only [Fintype.card_subtype, MonoidHom.mem_ker, powMonoidHom_apply] using hk

/-- Every prescribed two-adic element-order stratum contains at most half the group. -/
theorem two_mul_card_orderOf_multiplicity_eq_le (heven : Even (Fintype.card G)) (d : ℕ) :
    2 * (Finset.univ.filter (fun x : G => multiplicity 2 (orderOf x) = d)).card ≤
      Fintype.card G := by
  classical
  let s : Finset G := Finset.univ.filter (fun x => x ^ (Fintype.card G / 2) = 1)
  have hs : s.card = Fintype.card G / 2 := card_pow_half_eq_one G heven
  have hmem (x : G) : x ∈ s ↔ multiplicity 2 (orderOf x) < multiplicity 2 (Fintype.card G) := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_div_prime_iff_multiplicity_lt (orderOf_pos x) Fintype.card_pos
      heven.two_dvd orderOf_dvd_card
  have hdouble : 2 * (Fintype.card G / 2) = Fintype.card G :=
    Nat.mul_div_cancel' heven.two_dvd
  by_cases hd : d < multiplicity 2 (Fintype.card G)
  · have hsub : (Finset.univ.filter (fun x : G => multiplicity 2 (orderOf x) = d)) ⊆ s := by
      intro x hx
      apply (hmem x).mpr
      simpa only [(Finset.mem_filter.mp hx).2] using hd
    have hcard := Finset.card_le_card hsub
    omega
  · have hsub : (Finset.univ.filter (fun x : G => multiplicity 2 (orderOf x) = d)) ⊆
        Finset.univ \ s := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hxs
      have hlt := (hmem x).mp hxs
      rw [(Finset.mem_filter.mp hx).2] at hlt
      exact hd hlt
    have hc : (Finset.univ \ s).card = Fintype.card G - s.card := by
      simp only [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
    have hcard := Finset.card_le_card hsub
    omega

/-- At least half of the elements avoid any prescribed two-adic order valuation. -/
theorem card_le_two_mul_card_orderOf_multiplicity_ne (heven : Even (Fintype.card G)) (d : ℕ) :
    Fintype.card G ≤
      2 * (Finset.univ.filter (fun x : G => multiplicity 2 (orderOf x) ≠ d)).card := by
  classical
  have h := two_mul_card_orderOf_multiplicity_eq_le G heven d
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (fun x => multiplicity 2 (orderOf x) = d)
  simp only [Finset.card_univ] at hc
  simp only [ne_eq] at *
  omega

/-- Independent pairing with an arbitrary finite family preserves the half bound.
No condition on the distribution of the comparison labels is needed. -/
theorem card_le_two_mul_card_orderOf_multiplicity_ne_prod {H : Type*} [Fintype H]
    (heven : Even (Fintype.card G)) (f : H → ℕ) :
    Fintype.card (G × H) ≤ 2 *
      (Finset.univ.filter (fun x : G × H => multiplicity 2 (orderOf x.1) ≠ f x.2)).card := by
  classical
  have hcard :
      (Finset.univ.filter (fun x : G × H => multiplicity 2 (orderOf x.1) ≠ f x.2)).card =
        ∑ y : H, (Finset.univ.filter (fun x : G => multiplicity 2 (orderOf x) ≠ f y)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [hcard, Finset.mul_sum, Fintype.card_prod]
  calc
    Fintype.card G * Fintype.card H = ∑ _y : H, Fintype.card G := by simp [Nat.mul_comm]
    _ ≤ ∑ y : H, 2 * (Finset.univ.filter
        (fun x : G => multiplicity 2 (orderOf x) ≠ f y)).card :=
      Finset.sum_le_sum fun y _ => card_le_two_mul_card_orderOf_multiplicity_ne G heven (f y)

end IsCyclic
