/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.Abstract
public import SQIR.Shor.Main.Success
public import SQIR.Shor.Reduction.Counting

/-! # A complete sampled body parameterized by clean modular multiplier programs

This is the mathematical consumer for the forthcoming arithmetic implementation.
Its only circuit obligation is the valid-input, clean-workspace multiplication
contract. Eigenstates, probability estimates and classical recovery are derived.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Actual QPE/Born measurements on unit bases; nonunits need no quantum run. -/
def bodySamples {N : Nat} [NeZero N] (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w))
    (i : Fin (N-1)) : PMF (Fin (2^(estimatorWidth N))) :=
  if hi : (baseValue i).Coprime N then
    OrderFinding.cleanModularGridSampler (n := arithmeticWidth N) (w := w)
      (estimatorWidth N) hi (U i)
  else PMF.pure ⟨0, by positivity⟩

/-- Uniform base selection, actual native-circuit Born measurement, gcd precheck,
and executable continued-fraction/factor extraction. -/
def verifiedBody {N : Nat} [NeZero N] (hN : 1 < N) (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w)) : PMF (Option Nat) :=
  classicalBody hN (estimatorWidth N) (bodySamples w U)

/-- Every supported reported factor is proper, even for incorrect multiplier programs. -/
theorem verifiedBody_sound {N : Nat} [NeZero N] (hN : 1 < N) (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w)) {d : Nat}
    (hd : some d ∈ (verifiedBody hN w U).support) : ProperFactor N d := by
  unfold verifiedBody classicalBody sampleAndPostprocess at hd
  obtain ⟨i, _, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
  obtain ⟨y, _, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
  exact processBase_sound (baseValue_pos i) (baseValue_lt i) hy

/-- A clean modular implementation discharges every favorable-unit probability
premise; only the independently proved base-counting estimate remains to compose. -/
theorem verifiedBody_success_of_favorable_mass {N : Nat} [NeZero N]
    (hN : 1 < N) (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w))
    (hU : ∀ i, (baseValue i).Coprime N →
      Orbit.ImplementsCleanModularMultiply (n := arithmeticWidth N) (w := w)
        (U i) (baseValue i) N)
    (b : ℝ) (hb : 0 ≤ b)
    (hgood : b ≤ ((baseSampler N hN).toOuterMeasure
      {i | GoodBases.Favorable N (baseValue i)}).toReal) :
    b*((1/4 : ℝ)/((N.log2 : ℝ)+1)) ≤
      ((verifiedBody hN w U).toOuterMeasure {o | o.isSome}).toReal := by
  have hc1 : (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤ 1 := by
    have hlog : (0 : ℝ) ≤ N.log2 := by positivity
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  apply classicalBody_favorable_lowerBound hN (estimatorWidth N) (bodySamples w U)
    b ((1/4)/((N.log2 : ℝ)+1)) hb (by positivity) hc1 hgood
  intro i hi
  unfold bodySamples
  rw [dite_eq_left hi.1]
  exact OrderFinding.clean_modular_default_success (baseValue_pos i) hN hi.1
    (arithmeticWidth_bounds (by omega)).1.le hi.2.1 hi.2.2 (U i) (hU i hi.1)

/-- Complete single-round mathematical guarantee on the intended input domain.
The only implementation premise is actual modular multiplication with clean scratch. -/
theorem verifiedBody_success {N : Nat} [NeZero N]
    (hN : 1 < N) (hodd : Odd N) (hnot : ¬IsPrimePow N) (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w))
    (hU : ∀ i, (baseValue i).Coprime N →
      Orbit.ImplementsCleanModularMultiply (n := arithmeticWidth N) (w := w)
        (U i) (baseValue i) N) :
    (1 : ℝ)/(8*((N.log2 : ℝ)+1)) ≤
      ((verifiedBody hN w U).toOuterMeasure {o | o.isSome}).toReal := by
  let : NeZero (N-1) := ⟨by omega⟩
  have hgood : (1 : ℝ)/2 ≤ ((baseSampler N hN).toOuterMeasure
      {i | GoodBases.Favorable N (baseValue i)}).toReal := by
    simpa only [baseSampler, baseValue] using
      (GoodBases.uniform_favorable_probability_half hN hodd hnot)
  have h := verifiedBody_success_of_favorable_mass hN w U hU (1/2) (by norm_num) hgood
  convert h using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Fresh independent attempts amplify the actual body's proved success rate. -/
theorem verifiedBody_retry_failure {N : Nat} [NeZero N]
    (hN : 1 < N) (hodd : Odd N) (hnot : ¬IsPrimePow N) (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w))
    (hU : ∀ i, (baseValue i).Coprime N →
      Orbit.ImplementsCleanModularMultiply (n := arithmeticWidth N) (w := w)
        (U i) (baseValue i) N) (k : Nat) :
    (PMF.firstSuccess (verifiedBody hN w U) k none).toReal ≤
      (1-1/(8*((N.log2 : ℝ)+1)))^k :=
  PMF.firstSuccess_failure_bound _ _ (verifiedBody_success hN hodd hnot w U hU) k

/-- Repetition preserves the unconditional checked-factor output contract. -/
theorem verifiedBody_retry_sound {N : Nat} [NeZero N] (hN : 1 < N) (w : Nat)
    (U : Fin (N-1) → UnitaryProgram (arithmeticWidth N+w)) (k : Nat) {d : Nat}
    (hd : some d ∈ (PMF.firstSuccess (verifiedBody hN w U) k).support) : ProperFactor N d :=
  verifiedBody_sound hN w U (PMF.mem_support_firstSuccess_some _ k d hd)

end SQIR.Shor
