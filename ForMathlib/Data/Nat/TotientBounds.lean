/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Elementary lower bounds for Euler's totient

Euler's product and a finite-set inequality give `n ≤ φ(n) (ω(n) + 1)`, where `ω(n)` is
the number of distinct prime factors. Bounding that number by the binary logarithm gives
an explicit lower bound that includes `n = 1`.
-/

@[expose] public section

namespace Finset

/-- Distinct natural numbers at least two have a controlled product of `p / (p - 1)`.
The cross-multiplied statement needs neither division nor a nonzero-product side condition. -/
theorem prod_le_card_add_one_mul_prod_sub_one (s : Finset ℕ)
    (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : 2 ≤ a := hs a (mem_insert_self a s)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    have hnot : a ∉ s := fun h => (hmax a h).false
    have hsub : s ⊆ Ico 2 a := fun p hp => mem_Ico.mpr ⟨hs' p hp, hmax p hp⟩
    have hcard : s.card + 2 ≤ a := by
      have h := card_le_card hsub
      simp only [Nat.card_Ico] at h
      omega
    have hfactor : a * (s.card + 1) ≤ (s.card + 2) * (a - 1) := by
      have : a - 1 + 1 = a := by omega
      nlinarith
    rw [prod_insert hnot, prod_insert hnot, card_insert_of_notMem hnot]
    calc
      a * (∏ p ∈ s, p) ≤ a * ((s.card + 1) * ∏ p ∈ s, (p - 1)) :=
        Nat.mul_le_mul_left a (ih hs')
      _ ≤ (s.card + 2) * (a - 1) * ∏ p ∈ s, (p - 1) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_right (∏ p ∈ s, (p - 1)) hfactor
      _ = (s.card + 1 + 1) * ((a - 1) * ∏ p ∈ s, (p - 1)) := by ring

end Finset

namespace Nat

/-- An elementary bound for the reciprocal density of numbers coprime to `n`. -/
theorem le_totient_mul_card_primeFactors_add_one (n : ℕ) :
    n ≤ n.totient * (n.primeFactors.card + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  have hprod : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by
      have := (prime_of_mem_primeFactors hp).two_le
      omega
  have hbound := Finset.prod_le_card_add_one_mul_prod_sub_one n.primeFactors
    (fun p hp => (prime_of_mem_primeFactors hp).two_le)
  have h := Nat.mul_le_mul_left n.totient hbound
  rw [← mul_assoc, totient_mul_prod_primeFactors] at h
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using h) hprod

/-- Every distinct prime factor contributes a factor of at least two. -/
theorem two_pow_card_primeFactors_le {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod
      (fun p hp => (prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (prod_primeFactors_dvd n)

/-- The number of distinct prime factors is bounded by the binary logarithm. -/
theorem card_primeFactors_le_log2 {n : ℕ} (hn : 0 < n) :
    n.primeFactors.card ≤ n.log2 := by
  exact (Nat.le_log2 (Nat.ne_of_gt hn)).mpr (two_pow_card_primeFactors_le hn)

/-- A division-free logarithmic lower bound for Euler's totient, including `n = 0, 1`. -/
theorem le_totient_mul_log2_add_one (n : ℕ) :
    n ≤ n.totient * (n.log2 + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  calc
    n ≤ n.totient * (n.primeFactors.card + 1) :=
      le_totient_mul_card_primeFactors_add_one n
    _ ≤ n.totient * (n.log2 + 1) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (card_primeFactors_le_log2 (Nat.pos_of_ne_zero hn)) 1)

/-- The bound may use the binary logarithm of any ambient upper bound. -/
theorem le_totient_mul_log2_add_one_of_le {n N : ℕ} (hnN : n ≤ N) :
    n ≤ n.totient * (N.log2 + 1) := by
  have hlog : n.log2 ≤ N.log2 := by
    simpa only [log2_eq_log_two] using (log_mono_right (b := 2) hnN)
  exact (le_totient_mul_log2_add_one n).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1))

/-- The density of coprime residues has an explicit real lower bound. -/
theorem one_div_log2_add_one_le_totient_div {n : ℕ} (hn : 0 < n) :
    1 / ((n.log2 : ℝ) + 1) ≤ (n.totient : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) hnR).mpr
  simpa only [one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
    (show (n : ℝ) ≤ (n.totient * (n.log2 + 1) : ℕ) by
      exact_mod_cast le_totient_mul_log2_add_one n)

/-- Probability-facing form with an ambient modulus or search-space bound. -/
theorem one_div_log2_add_one_le_totient_div_of_le {n N : ℕ} (hn : 0 < n)
    (hnN : n ≤ N) :
    1 / ((N.log2 : ℝ) + 1) ≤ (n.totient : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) hnR).mpr
  simpa only [one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
    (show (n : ℝ) ≤ (n.totient * (N.log2 + 1) : ℕ) by
      exact_mod_cast le_totient_mul_log2_add_one_of_le hnN)

/-- The weaker fourth-power bound often used in order-finding success estimates follows
from the elementary logarithmic bound. The ambient bound may equal `n`, and `n = 1` is allowed. -/
theorem exp_neg_two_div_log2_pow_four_le_totient_div_of_le {n N : ℕ}
    (hn : 0 < n) (hN : 1 < N) (hnN : n ≤ N) :
    Real.exp (-2) / (N.log2 : ℝ) ^ 4 ≤ (n.totient : ℝ) / n := by
  have hlog : 1 ≤ N.log2 :=
    (Nat.le_log2 (by omega : N ≠ 0)).mpr (by simpa using (show 2 ≤ N by omega))
  have hL : (1 : ℝ) ≤ N.log2 := by exact_mod_cast hlog
  have hL0 : (0 : ℝ) < N.log2 := by linarith
  have hp : (0 : ℝ) < (N.log2 : ℝ) ^ 4 := pow_pos hL0 _
  have hpow : (N.log2 : ℝ) ≤ (N.log2 : ℝ) ^ 4 := le_self_pow₀ hL (by decide)
  have hexp : Real.exp (-2) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    linarith [Real.add_one_le_exp (2 : ℝ)]
  apply le_trans _ (one_div_log2_add_one_le_totient_div_of_le hn hnN)
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ N.log2 + 1)
  nlinarith

/-- Specialization to a positive period strictly below a modulus. -/
theorem exp_neg_two_div_log2_pow_four_le_totient_div {r N : ℕ}
    (hr : 0 < r) (hN : 1 < N) (hrN : r < N) :
    Real.exp (-2) / (N.log2 : ℝ) ^ 4 ≤ (r.totient : ℝ) / r :=
  exp_neg_two_div_log2_pow_four_le_totient_div_of_le hr hN hrN.le

end Nat
