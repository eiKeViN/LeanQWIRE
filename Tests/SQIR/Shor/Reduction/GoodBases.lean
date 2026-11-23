/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SQIR.Shor.Reduction.LocalOrders

/-! # Actual favorable CRT bases and finite uniform sampling events -/
namespace SQIRTests.ShorGoodBases
open SQIR.Shor SQIR.Shor.GoodBases

private theorem not_primePow {N : ℕ} (h3 : 3 ∣ N) (h5 : 5 ∣ N) : ¬IsPrimePow N := by
  rw [isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p,hp,huniq⟩
  have h3p := huniq 3 ⟨by decide, h3⟩
  have h5p := huniq 5 ⟨by decide, h5⟩
  omega

private theorem root_eq_nat {u v k : ℕ} (h : u.Coprime v)
    (hku : k%u = 1%u) (hkv : v ∣ k+1) : crtRoot h = (k : ZMod (u*v)) := by
  have hu : (k : ZMod u) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' k 1 u).mpr hku
  have hv : (k : ZMod v) = -1 := by
    have he : (k : ZMod v) + ((1 : ℕ) : ZMod v) = 0 := by
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff (k+1) v).mpr hkv
    simpa only [Nat.cast_one] using (eq_neg_iff_add_eq_zero.mpr he)
  apply (ZMod.chineseRemainder h).injective
  rw [crtRoot, RingEquiv.apply_symm_apply, map_natCast]
  exact Prod.ext hu.symm hv.symm

/-- The witness has independently checked CRT residues, not an assumed favorable property. -/
example : (crtRoot (by decide : Nat.Coprime 3 5)).val = 4 := by
  rw [root_eq_nat (k := 4) (by decide) (by decide) (by decide), ZMod.val_natCast]

example : (crtRoot (by decide : Nat.Coprime 3 7)).val = 13 := by
  rw [root_eq_nat (k := 13) (by decide) (by decide) (by decide), ZMod.val_natCast]

/-- A repeated prime factor is retained in the coprime split. -/
example : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u.Coprime v ∧ u*v = 45 :=
  Nat.exists_coprime_factors_of_not_isPrimePow (by decide) (not_primePow (by decide) (by decide))

/-- Counting can retain the prime-power factor and its exponent, even when N is
not squarefree. -/
example : ∃ p k v : ℕ, p.Prime ∧ 0 < k ∧ 1 < v ∧ (p^k).Coprime v ∧ p^k*v = 45 :=
  Nat.exists_prime_pow_coprime_factors_of_not_isPrimePow (by decide)
    (not_primePow (by decide) (by decide))

private theorem local_order_three : orderOf (2 : ZMod 3) = 2 :=
  orderOf_eq_two_of_square _ (by decide) (by decide)

private theorem local_order_five : orderOf (2 : ZMod 5) = 4 := by
  apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 5) (by decide : 0 < 4)).mpr
  constructor
  · norm_num
  · intro k hk hp
    by_contra hh
    have hk4 : k < 4 := by omega
    interval_cases k <;> norm_num at *

/-- Actual local orders, rather than an assumed global favorable condition, feed
the CRT sufficiency API in both mismatch directions. -/
example : GoodOrder 15 2 := by
  apply goodOrder_of_local_multiplicity_ne (u := 3) (v := 5)
    (by decide) (by decide) (by decide) (by decide)
  change multiplicity 2 (orderOf (2 : ZMod 3)) ≠ multiplicity 2 (orderOf (2 : ZMod 5))
  rw [local_order_three, local_order_five]
  simp only [Nat.multiplicity_eq_factorization Nat.prime_two]
  change (Nat.factorization 2) 2 ≠ (Nat.factorization (2^2)) 2
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.prime_two.factorization,
    Finsupp.single_eq_same]
  decide

example : GoodOrder 15 2 := by
  have hh := goodOrder_of_local_multiplicity_ne (u := 5) (v := 3) (a := 2)
    (by decide) (by decide) (by decide) (by decide)
  apply hh
  change multiplicity 2 (orderOf (2 : ZMod 5)) ≠ multiplicity 2 (orderOf (2 : ZMod 3))
  rw [local_order_three, local_order_five]
  simp only [Nat.multiplicity_eq_factorization Nat.prime_two]
  change (Nat.factorization (2^2)) 2 ≠ (Nat.factorization 2) 2
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.prime_two.factorization,
    Finsupp.single_eq_same]
  decide

example : 2 ≤ (favorableIndices 15).card :=
  two_le_card_favorable (by decide) (by decide) (not_primePow (by decide) (by decide))

example : 2 ≤ (favorableIndices 45).card :=
  two_le_card_favorable (by decide) (by decide) (not_primePow (by decide) (by decide))

/-- The event lower bound uses exactly positive bases, not a sampler including zero. -/
example : (1/7 : ℝ) ≤
    (((ProbDistribution.uniform : ProbDistribution (Fin 14)).toPMF).toOuterMeasure
      {i | Favorable 15 (i.val+1)}).toReal := by
  convert (uniform_favorable_probability_lowerBound (N := 15)
    (by decide) (by decide) (not_primePow (by decide) (by decide))) using 1; norm_num

/-- Both independently known CRT bases feed the exact factor consumer. -/
example : factor 4 15 2 = some 3 := by decide
example : factor 11 15 2 = some 5 := by decide

end SQIRTests.ShorGoodBases
