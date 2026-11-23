/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Main.ClassicalBody
public import SQIR.Shor.Reduction.GoodBases

/-! # Favorable-base counting and conditional quantum recovery compose

The immediate-gcd branch succeeds with probability one. Only favorable units
need the separate, actual circuit/order-recovery bound.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor
open scoped Classical

/-- A nonunit legal base reports its gcd independently of the measurement law. -/
theorem processBase_nonunit_success {a N m : Nat} (ha : ¬a.Coprime N)
    (p : PMF (Fin (2^m))) :
    (((p.map (fun y => processBase a N m y.val)).toOuterMeasure {o | o.isSome}).toReal) = 1 := by
  have hf : (fun y : Fin (2^m) => processBase a N m y.val) =
      Function.const (Fin (2^m)) (some (a.gcd N)) := by
    funext y
    exact processBase_of_not_coprime ha
  rw [hf, PMF.map_const, PMF.toOuterMeasure_pure_apply]
  simp

/-- Generic quantitative interface for the source body, with favorable mass and
the circuit estimate kept as separate mathematical obligations. -/
theorem classicalBody_favorable_lowerBound {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hgood : b ≤ ((baseSampler N hN).toOuterMeasure
      {i | GoodBases.Favorable N (baseValue i)}).toReal)
    (hunit : ∀ i : Fin (N-1), GoodBases.GoodOrder N (baseValue i) →
      c ≤ (((samples i).map (fun y => postprocess (baseValue i) N m y.val)).toOuterMeasure
        {o | o.isSome}).toReal) :
    b*c ≤ ((classicalBody hN m samples).toOuterMeasure {o | o.isSome}).toReal := by
  apply classicalBody_success_lowerBound hN m samples _ b c hb hc hgood
  intro i hi
  by_cases hiunit : (baseValue i).Coprime N
  · have horder : GoodBases.GoodOrder N (baseValue i) := by
      rcases hi with hgcd | horder
      · have h1 : (baseValue i).gcd N = 1 := hiunit
        simp only [ProperFactor, h1, lt_self_iff_false, false_and] at hgcd
      · exact horder
    have hf : (fun y : Fin (2^m) => processBase (baseValue i) N m y.val) =
        (fun y => postprocess (baseValue i) N m y.val) := by
      funext y
      exact processBase_of_coprime hiunit
    rw [hf]
    exact hunit i horder
  · rw [processBase_nonunit_success hiunit]
    exact hc1

/-- The constructed CRT bases already give a nonzero body-success bound on every
intended modulus. A sharper favorable-base count can use the preceding theorem. -/
theorem classicalBody_constructive_lowerBound {N : Nat} (hN : 1 < N)
    (hodd : Odd N) (hnot : ¬IsPrimePow N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hunit : ∀ i : Fin (N-1), GoodBases.GoodOrder N (baseValue i) →
      c ≤ (((samples i).map (fun y => postprocess (baseValue i) N m y.val)).toOuterMeasure
        {o | o.isSome}).toReal) :
    (2 : ℝ)/(N-1 : Nat)*c ≤
      ((classicalBody hN m samples).toOuterMeasure {o | o.isSome}).toReal := by
  let : NeZero (N-1) := ⟨by omega⟩
  apply classicalBody_favorable_lowerBound hN m samples (2/(N-1 : Nat)) c
    (by positivity) hc hc1
  · simpa only [baseSampler, baseValue] using
      (GoodBases.uniform_favorable_probability_lowerBound hN hodd hnot)
  · exact hunit

end SQIR.Shor
