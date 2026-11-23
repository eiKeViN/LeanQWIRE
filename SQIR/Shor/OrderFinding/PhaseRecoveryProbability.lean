/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.QPEGeneral.Sampling
public import SQIR.Shor.ContFrac.RegisterRecovery
public import SQIR.Shor.Widths
public import ForMathlib.Data.Nat.TotientBounds

/-! # Coprime phase counting meets the actual classical postprocessor

The quantum task is a point-mass bound on an injective nearest-grid map. The
classical task is already proved by `postprocess_nearest`; this file counts its
actual successful inputs, without a separate successful-recovery predicate.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor
open scoped BigOperators Classical

/-- Favorable eigenphase labels, including the correct r=1 convention. -/
def coprimePhases (r : Nat) : Finset (Fin r) :=
  Finset.univ.filter (fun j => j.val.Coprime r)

/-- The phase count is Mathlib's Euler totient, rather than a second count function. -/
@[simp] theorem card_coprimePhases (r : Nat) :
    (coprimePhases r).card = r.totient := by
  simp only [coprimePhases, Nat.totient, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range, Nat.coprime_comm]

/-- Finite-grid decoding and actual measured-register decoding have identical laws. -/
theorem postprocessRegister_law {a N m : Nat} (p : PMF (Register m)) :
    (p.map (Register.toFinBE m)).map (fun y => postprocess a N m y.val) =
      p.map (postprocessRegister a N) := by
  rw [PMF.map_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, Register.toFinBE_val, postprocessRegister]

/-- Each distinct coprime phase contributes its actual measurement mass to
successful checked factor extraction. No factor is reported from an assumed oracle. -/
theorem postprocess_success_of_grid_mass {a N m : Nat}
    [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N)
    (hsize : orderOf (a : ZMod N)^2 < 2^m)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1)
    (p : PMF (Fin (2^m))) (c : ℝ)
    (hpoint : ∀ j : Fin (orderOf (a : ZMod N)),
      j.val.Coprime (orderOf (a : ZMod N)) →
      c ≤ (p (SamplingGrid.sample (ZMod.orderOf_natCast_pos ha)
        (by nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]) j)).toReal) :
    ((orderOf (a : ZMod N)).totient : ℝ)*c ≤
      ((p.map (fun y => postprocess a N m y.val)).toOuterMeasure {o | o.isSome}).toReal := by
  let r := orderOf (a : ZMod N)
  have hr : 0 < r := ZMod.orderOf_natCast_pos ha
  have hrQ : r ≤ 2^m := by nlinarith [Nat.le_mul_self r]
  rw [PMF.toOuterMeasure_map_apply]
  have h := PMF.toOuterMeasure_toReal_ge_injective p (coprimePhases r)
    (SamplingGrid.sample hr hrQ) (SamplingGrid.sample_injective hr hrQ)
    {y | (postprocess a N m y.val).isSome} c
    (by
      intro j hj
      have hj' : j.val.Coprime r := (Finset.mem_filter.mp hj).2
      change (postprocess a N m (SamplingGrid.nearest (2^m) r j.val)).isSome = true
      rw [postprocess_nearest hapos hN ha hsize hj' heven hneg]
      rfl)
    (by
      intro j hj
      exact hpoint j (Finset.mem_filter.mp hj).2)
  simpa only [card_coprimePhases, Set.preimage_ofPred_eq] using h

/-- The customary point bound c/r yields the favorable phase fraction phi(r)/r.
All event and map terms refer to the executable postprocessor. -/
theorem postprocess_success_of_phase_mass {a N m : Nat}
    [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N)
    (hsize : orderOf (a : ZMod N)^2 < 2^m)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1)
    (p : PMF (Fin (2^m))) (c : ℝ)
    (hpoint : ∀ j : Fin (orderOf (a : ZMod N)),
      j.val.Coprime (orderOf (a : ZMod N)) →
      c/(orderOf (a : ZMod N) : ℝ) ≤
        (p (SamplingGrid.sample (ZMod.orderOf_natCast_pos ha)
          (by nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]) j)).toReal) :
    ((orderOf (a : ZMod N)).totient : ℝ)/(orderOf (a : ZMod N) : ℝ)*c ≤
      ((p.map (fun y => postprocess a N m y.val)).toOuterMeasure {o | o.isSome}).toReal := by
  have h := postprocess_success_of_grid_mass hapos hN ha hsize heven hneg p
    (c/(orderOf (a : ZMod N) : ℝ)) hpoint
  convert h using 1; ring

/-- Default widths and the proved totient estimate discharge both classical
precision and favorable-phase density obligations at the sampling boundary. -/
theorem postprocess_default_success_lowerBound {a N : Nat} [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1)
    (p : PMF (Fin (2^(estimatorWidth N)))) (c : ℝ) (hc : 0 ≤ c)
    (hpoint : ∀ j : Fin (orderOf (a : ZMod N)),
      j.val.Coprime (orderOf (a : ZMod N)) →
      c/(orderOf (a : ZMod N) : ℝ) ≤
        (p (SamplingGrid.sample (ZMod.orderOf_natCast_pos ha)
          (by have := order_sq_lt_estimator hN ha
              nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]) j)).toReal) :
    c/((N.log2 : ℝ)+1) ≤
      ((p.map (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
        {o | o.isSome}).toReal := by
  have hr := ZMod.orderOf_natCast_pos ha
  have hrN := ZMod.orderOf_natCast_lt hN ha
  have hphi := Nat.one_div_log2_add_one_le_totient_div_of_le hr hrN.le
  have hp := postprocess_success_of_phase_mass hapos hN ha (order_sq_lt_estimator hN ha)
    heven hneg p c hpoint
  have h := (mul_le_mul_of_nonneg_right hphi hc).trans hp
  simpa only [one_div_mul_eq_div] using h

end SQIR.Shor
