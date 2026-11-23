/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Main.Algorithm
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The original source success rate follows from the constructed algorithm

The proved inverse-logarithmic guarantee is stronger than the source's rate
`κ/(2*log2(N)^4)`, where `κ=4*exp(-2)/π²`. This algebraic comparison does not
assume the sharper source single-eigenphase probability theorem.
-/

@[expose] public section
namespace SQIR.Shor

/-- The exact constant used by source Shor/Main. -/
noncomputable def sourceKappa : ℝ := 4*Real.exp (-2)/Real.pi^2

theorem sourceKappa_pos : 0 < sourceKappa := by
  unfold sourceKappa
  exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sq_pos_of_pos Real.pi_pos)

/-- Elementary exponential and pi bounds suffice for the final source-rate comparison. -/
theorem sourceKappa_le_one_eighth : sourceKappa ≤ (1 : ℝ)/8 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : Real.exp (2 : ℝ) = Real.exp 1*Real.exp 1 := by
      rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    rw [he]
    nlinarith
  have hneg : Real.exp (-2) ≤ (1 : ℝ)/4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he2
  have hpi : (8 : ℝ) ≤ Real.pi^2 := by
    nlinarith [sq_nonneg (Real.pi-3), Real.pi_gt_three]
  unfold sourceKappa
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  nlinarith

/-- The complete per-good-base guarantee also covers the original source rate. -/
theorem source_perBase_rate_le {L : ℝ} (hL : 1 ≤ L) :
    sourceKappa/L^4 ≤ (1/4 : ℝ)/(L+1) := by
  have hL0 : 0 < L := by linarith
  have hpow : L ≤ L^4 := le_self_pow₀ hL (by decide)
  have hden : L+1 ≤ 2*L^4 := by linarith
  apply (div_le_div_iff₀ (pow_pos hL0 _) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right sourceKappa_le_one_eighth
    (by positivity : (0 : ℝ) ≤ L+1)
  nlinarith

/-- The half-of-bases factor yields exactly the final Main source-shaped estimate. -/
theorem source_body_rate_le {N : Nat} (hN : 1 < N) :
    sourceKappa/(2*(N.log2 : ℝ)^4) ≤ 1/(8*((N.log2 : ℝ)+1)) := by
  have hLnat : 1 ≤ N.log2 :=
    (Nat.le_log2 (by omega : N ≠ 0)).mpr (by simpa using (show 2 ≤ N by omega))
  have hL : (1 : ℝ) ≤ N.log2 := by exact_mod_cast hLnat
  calc
    _ = (1/2 : ℝ)*(sourceKappa/(N.log2 : ℝ)^4) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (1/2 : ℝ)*((1/4 : ℝ)/((N.log2 : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (source_perBase_rate_le hL) (by norm_num)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

namespace Algorithm

/-- The constructed, executable circuit sampler satisfies the original source Main bound. -/
theorem legacy_success {N : Nat} (hN : 1 < N) (hodd : Odd N) (hnot : ¬IsPrimePow N) :
    sourceKappa/(2*(N.log2 : ℝ)^4) ≤ ((body N hN).toOuterMeasure {o | o.isSome}).toReal :=
  (source_body_rate_le hN).trans (success hN hodd hnot)

/-- The original Main retry-failure rate holds for the actual constructed body. -/
theorem legacy_retry_failure {N : Nat} (hN : 1 < N) (hodd : Odd N)
    (hnot : ¬IsPrimePow N) (k : Nat) :
    (PMF.firstSuccess (body N hN) k none).toReal ≤
      (1-sourceKappa/(2*(N.log2 : ℝ)^4))^k :=
  PMF.firstSuccess_failure_bound _ _ (legacy_success hN hodd hnot) k

end Algorithm
end SQIR.Shor
