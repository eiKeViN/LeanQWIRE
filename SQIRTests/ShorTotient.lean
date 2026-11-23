/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ForMathlib.Data.Nat.TotientBounds
import ForMathlib.Data.ZMod.Order

/-! # Quantitative coprime-density interfaces for order finding -/

namespace SQIRTests.ShorTotient

/-- Period one is included, even though some traditional totient estimates exclude it. -/
example : (1 : ℝ) / ((Nat.log2 1 : ℝ) + 1) ≤ (Nat.totient 1 : ℝ) / 1 := by
  simpa only [Nat.cast_one] using
    Nat.one_div_log2_add_one_le_totient_div (n := 1) (by decide)

/-- Three distinct prime factors exercise the support-product estimate. -/
example : (30 : ℕ) ≤ (30 : ℕ).totient * ((30 : ℕ).primeFactors.card + 1) :=
  Nat.le_totient_mul_card_primeFactors_add_one 30

example : ((30 : ℕ).totient, Nat.log2 30) = (8, 4) := by
  decide

/-- The logarithmic bound also applies directly to the cardinality of coprime samples. -/
example (r N : ℕ) (hr : 0 < r) (hrN : r ≤ N) :
    (1 : ℝ) / ((Nat.log2 N : ℝ) + 1) ≤
      ((Finset.range r).filter (fun j => r.Coprime j)).card / (r : ℝ) := by
  simpa only [Nat.totient] using Nat.one_div_log2_add_one_le_totient_div_of_le hr hrN

/-- An actual modular order supplies all the hypotheses of the source-shaped estimate. -/
example {N a : ℕ} (hN : 1 < N) (ha : a.Coprime N) :
    Real.exp (-2) / (Nat.log2 N : ℝ) ^ 4 ≤
      ((orderOf (a : ZMod N)).totient : ℝ) / orderOf (a : ZMod N) := by
  let : NeZero N := ⟨by omega⟩
  exact Nat.exp_neg_two_div_log2_pow_four_le_totient_div
    (ZMod.orderOf_natCast_pos ha) hN (ZMod.orderOf_natCast_lt hN ha)

/-- The smallest ambient modulus permits period one without a separate analytic case. -/
example : Real.exp (-2) / (Nat.log2 2 : ℝ) ^ 4 ≤ (Nat.totient 1 : ℝ) / 1 := by
  simpa only [Nat.cast_one] using
    Nat.exp_neg_two_div_log2_pow_four_le_totient_div (r := 1) (N := 2)
      (by decide) (by decide) (by decide)

#print axioms Nat.le_totient_mul_log2_add_one
#print axioms Nat.exp_neg_two_div_log2_pow_four_le_totient_div

end SQIRTests.ShorTotient
