/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.BigOperators.Fin

/-! # A uniform lower bound for a finite Fourier sum

Centering the phases and using `1 - x²/2 ≤ cos x` gives an elementary bound.
There is no geometric-series division, so the zero-error case is included.
-/

@[expose] public section
open scoped BigOperators

namespace Real

/-- The second moment of consecutive integers about their midpoint. -/
theorem sum_range_centered_sq (n : Nat) :
    ∑ j ∈ Finset.range n, ((j : ℝ) - ((n : ℝ) - 1) / 2)^2 =
      (n : ℝ) * ((n : ℝ)^2 - 1) / 12 := by
  have h₁ : ∀ n : Nat, ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have h₂ : ∀ n : Nat, ∑ j ∈ Finset.range n, (j : ℝ)^2 =
      (n : ℝ) * (n - 1) * (2*n - 1) / 6 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    _ = ∑ j ∈ Finset.range n, ((j : ℝ)^2 - ((n : ℝ)-1) * j + ((n : ℝ)-1)^2/4) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- At most half a turn across a finite sample gives a positive centered real part. -/
theorem half_mul_le_sum_cos_centered {n : Nat} (hn : 0 < n) (a : ℝ)
    (ha : a^2 * (n : ℝ)^2 ≤ Real.pi^2) :
    (n : ℝ) / 2 ≤ ∑ j ∈ Finset.range n,
      Real.cos (a * ((j : ℝ) - ((n : ℝ)-1)/2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun j _ =>
    Real.one_sub_sq_div_two_le_cos (x := a * ((j : ℝ) - ((n : ℝ)-1)/2)))
  have he : (∑ j ∈ Finset.range n,
      (1 - (a * ((j : ℝ) - ((n : ℝ)-1)/2))^2/2)) =
      (n : ℝ) - a^2/2 * ((n : ℝ)*((n : ℝ)^2-1)/12) := by
    simp_rw [mul_pow]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [show (∑ j ∈ Finset.range n, a^2 * ((j : ℝ)-((n : ℝ)-1)/2)^2 / 2) =
        a^2/2 * ∑ j ∈ Finset.range n, ((j : ℝ)-((n : ℝ)-1)/2)^2 by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    rw [sum_range_centered_sq]
  rw [he] at hs
  have hpi : Real.pi^2 ≤ 12 := by
    have hp := Real.pi_lt_d2
    have hp₀ := Real.pi_pos
    nlinarith
  have hb : a^2 * (n : ℝ)^2 ≤ 12 := ha.trans hpi
  have hp := mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
    (show 0 ≤ 12 - a^2*(n : ℝ)^2 by linarith)
  nlinarith [sq_nonneg a]

end Real

namespace Complex

/-- The unnormalized finite Fourier sum has squared modulus at least `n²/4`
when the phase step times the number of samples is at most `π` in absolute value. -/
theorem normSq_sum_exp_mul_I_lowerBound {n : Nat} (hn : 0 < n) (a : ℝ)
    (ha : a^2 * (n : ℝ)^2 ≤ Real.pi^2) :
    (n : ℝ)^2 / 4 ≤ Complex.normSq
      (∑ j : Fin n, Complex.exp (((a * (j.val : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  let S : ℂ := ∑ j : Fin n, Complex.exp (((a * (j.val : ℝ) : ℝ) : ℂ) * Complex.I)
  let u : ℂ := Complex.exp (((-a * ((n : ℝ)-1)/2 : ℝ) : ℂ) * Complex.I)
  have hu : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [u, Complex.norm_exp_mul_I]
  have he : u * S = ∑ j : Fin n,
      Complex.exp (((a * ((j.val : ℝ) - ((n : ℝ)-1)/2) : ℝ) : ℂ) * Complex.I) := by
    change u * (∑ j : Fin n, Complex.exp (((a * (j.val : ℝ) : ℝ) : ℂ) * Complex.I)) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change Complex.exp (((-a * ((n : ℝ)-1)/2 : ℝ) : ℂ) * Complex.I) * _ = _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : (u*S).re = ∑ j ∈ Finset.range n,
      Real.cos (a * ((j : ℝ) - ((n : ℝ)-1)/2)) := by
    rw [he, Complex.re_sum]
    simp only [Complex.exp_ofReal_mul_I_re]
    exact Fin.sum_univ_eq_sum_range (fun j : Nat => Real.cos (a * ((j : ℝ) - ((n : ℝ)-1)/2))) n
  have h := Real.half_mul_le_sum_cos_centered hn a ha
  rw [← hre] at h
  have hn' : (0 : ℝ) ≤ n := by positivity
  have hsq : (n : ℝ)^2/4 ≤ (u*S).re^2 := by nlinarith
  have hnorm : (u*S).re^2 ≤ Complex.normSq (u*S) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (u*S).im]
  simpa only [Complex.normSq_mul, hu, one_mul, S] using hsq.trans hnorm

end Complex
