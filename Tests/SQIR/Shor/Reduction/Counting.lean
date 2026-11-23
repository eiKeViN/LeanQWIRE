/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Reduction.Counting

/-! # Half-counting of unequal local-order valuations -/

namespace SQIRTests.ShorGoodBaseCounting
open scoped Classical
open SQIR SQIR.Shor SQIR.Shor.GoodBases

private theorem not_primePow {N : ℕ} (h3 : 3 ∣ N) (h5 : 5 ∣ N) : ¬IsPrimePow N := by
  rw [isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, hp, huniq⟩
  have h3p := huniq 3 ⟨by decide, h3⟩
  have h5p := huniq 5 ⟨by decide, h5⟩
  omega

/-- This includes a genuine prime power with repeated prime factor. -/
example (d : ℕ) :
    2 * (Finset.univ.filter
      (fun x : (ZMod (3 ^ 2))ˣ => multiplicity 2 (orderOf x) = d)).card ≤ 6 := by
  have h := ZMod.two_mul_card_units_orderOf_multiplicity_eq_le
    (p := 3) (k := 2) (by decide) (by decide) (by decide) d
  have hc : Fintype.card (ZMod (3 ^ 2))ˣ = 6 := by
    rw [ZMod.card_units_eq_totient]
    decide
  rwa [hc] at h

/-- For modulus 45, at least half of the 24 CRT unit pairs have unequal local valuations. -/
example : 24 ≤ 2 * (Finset.univ.filter
    (fun x : (ZMod (3 ^ 2))ˣ × (ZMod 5)ˣ =>
      multiplicity 2 (orderOf x.1) ≠ multiplicity 2 (orderOf x.2))).card := by
  have h := ZMod.card_units_le_two_mul_card_orderOf_multiplicity_ne_prod
    (p := 3) (k := 2) (by decide) (by decide) (by decide)
    (fun y : (ZMod 5)ˣ => multiplicity 2 (orderOf y))
  have hc : Fintype.card ((ZMod (3 ^ 2))ˣ × (ZMod 5)ˣ) = 24 := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
    decide
  rwa [hc] at h

/-- No hypothesis about the second factor's valuation frequencies is required. -/
example {H : Type*} [Fintype H] (f : H → ℕ) :
    Fintype.card ((ZMod (5 ^ 1))ˣ × H) ≤ 2 * (Finset.univ.filter
      (fun x : (ZMod (5 ^ 1))ˣ × H => multiplicity 2 (orderOf x.1) ≠ f x.2)).card :=
  ZMod.card_units_le_two_mul_card_orderOf_multiplicity_ne_prod
    (p := 5) (k := 1) (by decide) (by decide) (by decide) f

/-- The source count is proved for a nonsquarefree modulus, with all nonunits included. -/
example : 44 ≤ 2 * (favorableIndices 45).card := by
  exact card_interval_le_two_mul_card_favorable (N := 45)
    (by decide) (by decide) (not_primePow (by decide) (by decide))

/-- The measured event uses the actual positive source interval, with no zero sample. -/
example : (1 : ℝ) / 2 ≤
    (((ProbDistribution.uniform : ProbDistribution (Fin 14)).toPMF).toOuterMeasure
      {i | Favorable 15 (i.val + 1)}).toReal := by
  exact uniform_favorable_probability_half (N := 15)
    (by decide) (by decide) (not_primePow (by decide) (by decide))

private theorem order_four_mod_sixtyfive (a : ℕ)
    (ha : a = 57 ∨ a = 47) : orderOf (a : ZMod 65) = 4 := by
  apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 65) (by decide : 0 < 4)).mpr
  rcases ha with rfl | rfl
  all_goals
    constructor
    · norm_num
    · intro k hk hpow
      by_contra hh
      have hk4 : k < 4 := by omega
      interval_cases k <;> norm_num at *

/-- Multiplication by a nontrivial CRT involution can preserve badness on both sides.
This prevents replacing the cyclic-stratum argument by an invalid involution pairing. -/
example : 51 ^ 2 % 65 = 1 ∧ 51 ≠ 1 ∧ 51 ≠ 64 ∧ 57 * 51 % 65 = 47 ∧
    ¬ GoodOrder 65 57 ∧ ¬ GoodOrder 65 47 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    have hh := h.2.2
    rw [order_four_mod_sixtyfive 57 (Or.inl rfl)] at hh
    norm_num at hh
  · intro h
    have hh := h.2.2
    rw [order_four_mod_sixtyfive 47 (Or.inr rfl)] at hh
    norm_num at hh

#print axioms IsCyclic.two_mul_card_orderOf_multiplicity_eq_le
#print axioms IsCyclic.card_le_two_mul_card_orderOf_multiplicity_ne_prod
#print axioms SQIR.Shor.GoodBases.card_interval_le_two_mul_card_favorable
#print axioms SQIR.Shor.GoodBases.uniform_favorable_probability_half

end SQIRTests.ShorGoodBaseCounting
