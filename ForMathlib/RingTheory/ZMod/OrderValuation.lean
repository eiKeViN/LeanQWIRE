/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.GroupTheory.SpecificGroups.Cyclic.OrderValuation
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Order-valuation counting for units modulo odd prime powers -/

@[expose] public section
namespace ZMod

variable {p k : ℕ} [NeZero (p ^ k)]

/-- Every fixed two-adic order stratum contains at most half the prime-power units. -/
theorem two_mul_card_units_orderOf_multiplicity_eq_le
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) (d : ℕ) :
    2 * (Finset.univ.filter
      (fun x : (ZMod (p ^ k))ˣ => multiplicity 2 (orderOf x) = d)).card ≤
        Fintype.card (ZMod (p ^ k))ˣ := by
  let : IsCyclic (ZMod (p ^ k))ˣ := isCyclic_units_of_prime_pow p hp hp2 k
  have hpow : 2 < p ^ k := by
    have hpgt : 2 < p := by have := hp.two_le; omega
    exact hpgt.trans_le (le_self_pow₀ hp.one_lt.le hk.ne')
  apply IsCyclic.two_mul_card_orderOf_multiplicity_eq_le
  rw [card_units_eq_totient]
  exact Nat.totient_even hpow

/-- At least half the pairs have unequal two-adic local-order valuations, even if the
second component is an arbitrary finite family of labels. -/
theorem card_units_le_two_mul_card_orderOf_multiplicity_ne_prod {H : Type*} [Fintype H]
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) (f : H → ℕ) :
    Fintype.card ((ZMod (p ^ k))ˣ × H) ≤ 2 *
      (Finset.univ.filter
        (fun x : (ZMod (p ^ k))ˣ × H => multiplicity 2 (orderOf x.1) ≠ f x.2)).card := by
  let : IsCyclic (ZMod (p ^ k))ˣ := isCyclic_units_of_prime_pow p hp hp2 k
  have hpow : 2 < p ^ k := by
    have hpgt : 2 < p := by have := hp.two_le; omega
    exact hpgt.trans_le (le_self_pow₀ hp.one_lt.le hk.ne')
  apply IsCyclic.card_le_two_mul_card_orderOf_multiplicity_ne_prod
  rw [card_units_eq_totient]
  exact Nat.totient_even hpow

end ZMod
