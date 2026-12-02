/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.PhaseRecoveryProbability

/-! # The source's base range, gcd precheck and sampled classical body

The quantum sampler is an explicit argument. Its circuit realization and success
estimate can be substituted without changing this classical sampling contract.
-/

@[expose] public section
namespace SQIR.Shor

/-- Source bases range over [1,N), including one. -/
def baseValue {N : Nat} (i : Fin (N-1)) : Nat := i.val+1

theorem baseValue_pos {N : Nat} (i : Fin (N-1)) : 0 < baseValue i := by
  simp only [baseValue]
  omega

theorem baseValue_lt {N : Nat} (i : Fin (N-1)) : baseValue i < N := by
  have := i.isLt
  simp only [baseValue]
  omega

/-- Actual source gcd precheck, followed by the verified finite postprocessor. -/
def processBase (a N m sample : Nat) : Option Nat :=
  if a.Coprime N then postprocess a N m sample else some (a.gcd N)

/-- Both branches report only checked proper divisors on the source's legal base range. -/
theorem processBase_sound {a N m sample d : Nat} (ha : 0 < a) (haN : a < N)
    (h : processBase a N m sample = some d) : ProperFactor N d := by
  unfold processBase at h
  split at h
  · exact postprocess_sound h
  · rename_i hc
    have hg := Nat.gcd_pos_of_pos_left N ha
    have hle := Nat.gcd_le_left N ha
    have hne : a.gcd N ≠ 1 := hc
    cases h
    exact ⟨by omega, by omega, Nat.gcd_dvd_right _ _⟩

@[simp] theorem processBase_of_coprime {a N m sample : Nat} (ha : a.Coprime N) :
    processBase a N m sample = postprocess a N m sample := by
  simp only [processBase, ite_eq_left ha]

@[simp] theorem processBase_of_not_coprime {a N m sample : Nat} (ha : ¬a.Coprime N) :
    processBase a N m sample = some (a.gcd N) := by
  simp only [processBase, ite_eq_right ha]

noncomputable section
open scoped BigOperators Classical

/-- The exact uniform source base distribution, on a type with no invalid entries. -/
def baseSampler (N : Nat) (hN : 1 < N) : PMF (Fin (N-1)) :=
  have : NeZero (N-1) := ⟨by omega⟩
  (ProbDistribution.uniform : ProbDistribution (Fin (N-1))).toPMF

@[simp] theorem baseSampler_apply_toReal {N : Nat} (hN : 1 < N) (i : Fin (N-1)) :
    (baseSampler N hN i).toReal = 1/(N-1 : Nat) := by
  simp [baseSampler, ProbDistribution.uniform_def]

/-- The source body's distribution for a supplied estimator sampler. -/
def classicalBody {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) : PMF (Option Nat) :=
  sampleAndPostprocess (baseSampler N hN) samples
    (fun i y => processBase (baseValue i) N m y.val)

/-- The noncoprime branch really bypasses the quantum sampler. The joint sampling
presentation has the same law, because that branch's output is constant. -/
theorem classicalBody_skip_nonunits {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) :
    classicalBody hN m samples = (baseSampler N hN).bind (fun i =>
      if (baseValue i).Coprime N then
        (samples i).map (fun y => postprocess (baseValue i) N m y.val)
      else PMF.pure (some ((baseValue i).gcd N))) := by
  unfold classicalBody sampleAndPostprocess
  congr 1
  funext i
  by_cases hi : (baseValue i).Coprime N
  · rw [ite_eq_left hi]
    congr 1
    funext y
    exact processBase_of_coprime hi
  · rw [ite_eq_right hi]
    change (samples i).map (fun y => processBase (baseValue i) N m y.val) = _
    have hf : (fun y : Fin (2^m) => processBase (baseValue i) N m y.val) =
        Function.const (Fin (2^m)) (some ((baseValue i).gcd N)) := by
      funext y
      exact processBase_of_not_coprime hi
    rw [hf, PMF.map_const]

/-- Conditional phase success and favorable-base mass compose for this actual body. -/
theorem classicalBody_success_lowerBound {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) (good : Set (Fin (N-1)))
    (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hgood : b ≤ ((baseSampler N hN).toOuterMeasure good).toReal)
    (hconditional : ∀ i ∈ good,
      c ≤ (((samples i).map (fun y => processBase (baseValue i) N m y.val)).toOuterMeasure
        {o | o.isSome}).toReal) :
    b*c ≤ ((classicalBody hN m samples).toOuterMeasure {o | o.isSome}).toReal :=
  sampleAndPostprocess_success_lowerBound_real _ _ _ good b c hb hc hgood hconditional

end
end SQIR.Shor
