/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

/-! # Halving an lcm with unequal 2-primary exponents -/
@[expose] public section
namespace Nat

private theorem two_mul_dvd_lcm_of_factorization_lt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.factorization 2 < b.factorization 2) : 2*a ∣ a.lcm b := by
  rw [← factorization_le_iff_dvd (mul_ne_zero (by decide) ha) (lcm_ne_zero ha hb)]
  intro p
  simp only [factorization_mul (by decide : 2 ≠ 0) ha,
    Nat.prime_two.factorization, Finsupp.coe_add, Pi.add_apply,
    factorization_lcm ha hb, Finsupp.sup_apply]
  by_cases hp : p = 2
  · subst p
    simp only [Finsupp.single_eq_same]
    omega
  · simp only [Finsupp.single_eq_of_ne hp, zero_add]
    exact le_sup_left

/-- Lower 2-primary depth fits into half the lcm, while higher depth cannot. -/
theorem half_lcm_divisibility_of_factorization_lt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.factorization 2 < b.factorization 2) :
    2 ∣ a.lcm b ∧ a ∣ a.lcm b / 2 ∧ ¬b ∣ a.lcm b / 2 := by
  have h2a := two_mul_dvd_lcm_of_factorization_lt ha hb h
  have h2 : 2 ∣ a.lcm b := dvd_trans (by exact ⟨a,rfl⟩) h2a
  refine ⟨h2, (dvd_div_iff_mul_dvd h2).mpr h2a, ?_⟩
  intro hn
  have hd := (dvd_div_iff_mul_dvd h2).mp hn
  have hf := ((factorization_le_iff_dvd (mul_ne_zero (by decide : 2 ≠ 0) hb)
    (lcm_ne_zero ha hb)).mpr hd) 2
  simp only [factorization_mul (by decide : 2 ≠ 0) hb,
    Nat.prime_two.factorization, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, factorization_lcm ha hb, Finsupp.sup_apply] at hf
  omega

end Nat
