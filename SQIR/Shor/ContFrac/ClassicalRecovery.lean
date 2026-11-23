/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ContFrac.Basic
public import SQIR.Shor.QPEGeneral.Grid
public import SQIR.Shor.Reduction.Postprocess

/-! # Composition of exact sampled-grid, period recovery, and factor extraction

This executable classical consumer closes the representation bridges without
assuming that an order oracle returned the right answer. The quantum lower bound
for reaching such a favorable sample remains a separate mathematical obligation.
-/

@[expose] public section
namespace SQIR.Shor

/-- Classical postprocessing of an m-bit computational measurement. -/
def postprocess (a N m sample : Nat) : Option Nat :=
  (ContinuedFraction.recoverOrder sample m a N).bind (factorMod a N)

/-- Even an unfavorable or malformed sample cannot cause a spurious reported factor. -/
theorem postprocess_sound {a N m sample d : Nat}
    (h : postprocess a N m sample = some d) : ProperFactor N d := by
  cases hr : ContinuedFraction.recoverOrder sample m a N with
  | none => simp [postprocess, hr] at h
  | some r =>
    apply factorMod_sound
    simpa only [postprocess, hr, Option.bind_some] using h

/-- On intended odd inputs, short-circuiting failed recovery agrees exactly with
the source convention of passing exponent zero to the factor routine. -/
theorem postprocess_eq_factor_default {a N m sample : Nat}
    (ha : 0 < a) (hN : 0 < N) (hodd : Odd N) :
    postprocess a N m sample =
      factor a N ((ContinuedFraction.recoverOrder sample m a N).getD 0) := by
  cases hr : ContinuedFraction.recoverOrder sample m a N with
  | none => simp only [postprocess, hr, Option.bind_none, Option.getD_none,
      factor_zero_eq_none_of_odd a hodd]
  | some r =>
    simp only [postprocess, hr, Option.bind_some, Option.getD_some]
    exact factorMod_eq_factor ha hN

/-- The exact executable nearest grid feeds the source-sized order-recovery budget. -/
theorem recoverOrder_nearest {a N m j : Nat} (hN : 1 < N) (ha : a.Coprime N)
    (hsize : orderOf (a : ZMod N)^2 < 2^m)
    (hj : j.Coprime (orderOf (a : ZMod N))) :
    ContinuedFraction.recoverOrder
      (SamplingGrid.nearest (2^m) (orderOf (a : ZMod N)) j) m a N =
        some (orderOf (a : ZMod N)) := by
  let : NeZero N := ⟨by omega⟩
  apply ContinuedFraction.recoverOrder_eq_of_mem hN ha
  apply ContinuedFraction.mem_candidatesAtPrecision_of_mem
  simpa only [ContinuedFraction.reducedPeriod, hj.gcd_eq_one, Nat.div_one] using
    ContinuedFraction.reducedPeriod_mem (ZMod.orderOf_natCast_pos ha)
      (SamplingGrid.legendre_approximation (j := j) (ZMod.orderOf_natCast_pos ha) hsize)

/-- A coprime eigenphase index of a good base leads to an actual reported proper divisor. -/
theorem postprocess_nearest {a N m j : Nat} (hapos : 0 < a) (hN : 1 < N)
    (ha : a.Coprime N) (hsize : orderOf (a : ZMod N)^2 < 2^m)
    (hj : j.Coprime (orderOf (a : ZMod N)))
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    postprocess a N m (SamplingGrid.nearest (2^m) (orderOf (a : ZMod N)) j) =
      some (Nat.gcd (a^(orderOf (a : ZMod N)/2)-1) N) := by
  simp only [postprocess, recoverOrder_nearest hN ha hsize hj, Option.bind_some]
  rw [factorMod_eq_factor hapos (by omega)]
  exact factor_of_good_order hN ha heven hneg

end SQIR.Shor
