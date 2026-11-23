/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.ConstructedCircuit
public import SQIR.Shor.Main.SourceBounds

/-! # Exact order recovery independently of factor extraction

Every coprime base has a positive exact-order recovery probability, including
odd orders and period one. The event is equality of the actual executable
continued-fraction result with the existing multiplicative order.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Counting actual successful order-recovery inputs needs no factorability premise. -/
theorem recoverOrder_probability_of_grid_mass {a N m : Nat} [NeZero N]
    (hN : 1 < N) (ha : a.Coprime N) (hsize : orderOf (a : ZMod N)^2 < 2^m)
    (p : PMF (Fin (2^m))) (c : ℝ)
    (hpoint : ∀ j : Fin (orderOf (a : ZMod N)),
      j.val.Coprime (orderOf (a : ZMod N)) →
      c ≤ (p (SamplingGrid.sample (ZMod.orderOf_natCast_pos ha)
        (by nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]) j)).toReal) :
    ((orderOf (a : ZMod N)).totient : ℝ)*c ≤
      (p.toOuterMeasure {y | ContinuedFraction.recoverOrder y.val m a N =
        some (orderOf (a : ZMod N))}).toReal := by
  let r := orderOf (a : ZMod N)
  have hr : 0 < r := ZMod.orderOf_natCast_pos ha
  have hrQ : r ≤ 2^m := by nlinarith [Nat.le_mul_self r]
  have h := PMF.toOuterMeasure_toReal_ge_injective p (coprimePhases r)
    (SamplingGrid.sample hr hrQ) (SamplingGrid.sample_injective hr hrQ)
    {y | ContinuedFraction.recoverOrder y.val m a N = some r} c
    (by
      intro j hj
      exact recoverOrder_nearest hN ha hsize (Finset.mem_filter.mp hj).2)
    (by
      intro j hj
      exact hpoint j (Finset.mem_filter.mp hj).2)
  simpa only [card_coprimePhases] using h

namespace Constructed

/-- The actual synthesized circuit supplies its nearest-grid probability internally. -/
theorem orderRecovery_point {m n a N : Nat} [NeZero N]
    (hN : 1 < N) (hwidth : N < 2^n) (ha : a.Coprime N) (haN : a < N)
    (hrQ : orderOf (a : ZMod N) ≤ 2^m) (j : Fin (orderOf (a : ZMod N))) :
    (1 : ℝ)/(4*(orderOf (a : ZMod N) : ℝ)) ≤
      ((gridSampler m n a N)
        (SamplingGrid.sample (ZMod.orderOf_natCast_pos ha) hrQ j)).toReal := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  rw [sampler_eq_reference hN hwidth ha haN]
  simpa only [OrderFinding.cleanModularGridSampler] using
    (OrderFinding.gridSampler_nearest m (Arithmetic.Modular.program n N a)
      (Orbit.cleanModularOrbit n (Arithmetic.Modular.workspace n) a N)
      (Orbit.cleanModularOrbit_injective ha hwidth.le)
      (Orbit.implementsCleanModularMultiply_shift ha _
        (Arithmetic.Modular.program_implements hN hwidth haN ha)) hrQ j)

/-- Exact order is recovered with the proved coprime phase density times one quarter.
This applies to odd orders and to orders unusable for the final gcd reduction. -/
theorem orderRecovery_success {m n a N : Nat} [NeZero N]
    (hN : 1 < N) (hwidth : N < 2^n) (ha : a.Coprime N) (haN : a < N)
    (hsize : orderOf (a : ZMod N)^2 < 2^m) :
    ((orderOf (a : ZMod N)).totient : ℝ)/(4*(orderOf (a : ZMod N) : ℝ)) ≤
      ((gridSampler m n a N).toOuterMeasure
        {y | ContinuedFraction.recoverOrder y.val m a N =
          some (orderOf (a : ZMod N))}).toReal := by
  have h := recoverOrder_probability_of_grid_mass hN ha hsize (gridSampler m n a N)
    (1/(4*(orderOf (a : ZMod N) : ℝ)))
    (by intro j _; exact orderRecovery_point hN hwidth ha haN _ j)
  convert h using 1; ring

/-- Default widths and the proved totient bound give an order-only guarantee for every unit. -/
theorem orderRecovery_default_success {a N : Nat} [NeZero N]
    (hN : 1 < N) (ha : a.Coprime N) (haN : a < N) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      ((gridSampler (estimatorWidth N) (arithmeticWidth N) a N).toOuterMeasure
        {y | ContinuedFraction.recoverOrder y.val (estimatorWidth N) a N =
          some (orderOf (a : ZMod N))}).toReal := by
  have hphi := Nat.one_div_log2_add_one_le_totient_div_of_le
    (ZMod.orderOf_natCast_pos ha) (ZMod.orderOf_natCast_lt hN ha).le
  calc
    _ = (1/4 : ℝ)*(1/((N.log2 : ℝ)+1)) := by ring
    _ ≤ (1/4 : ℝ)*(((orderOf (a : ZMod N)).totient : ℝ)/(orderOf (a : ZMod N) : ℝ)) :=
      mul_le_mul_of_nonneg_left hphi (by norm_num)
    _ = ((orderOf (a : ZMod N)).totient : ℝ)/(4*(orderOf (a : ZMod N) : ℝ)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := orderRecovery_success hN (arithmeticWidth_bounds (by omega)).1 ha haN
      (order_sq_lt_estimator hN ha)

/-- Source Shor's exact-order rate, without either favorable-order factor premise. -/
theorem orderRecovery_legacy_success {a N : Nat} [NeZero N]
    (hN : 1 < N) (ha : a.Coprime N) (haN : a < N) :
    sourceKappa/(N.log2 : ℝ)^4 ≤
      ((gridSampler (estimatorWidth N) (arithmeticWidth N) a N).toOuterMeasure
        {y | ContinuedFraction.recoverOrder y.val (estimatorWidth N) a N =
          some (orderOf (a : ZMod N))}).toReal := by
  have hLnat : 1 ≤ N.log2 :=
    (Nat.le_log2 (by omega : N ≠ 0)).mpr (by simpa using (show 2 ≤ N by omega))
  have hL : (1 : ℝ) ≤ N.log2 := by exact_mod_cast hLnat
  exact (source_perBase_rate_le hL).trans (orderRecovery_default_success hN ha haN)

end Constructed
end SQIR.Shor
