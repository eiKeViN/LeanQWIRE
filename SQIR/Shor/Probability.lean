/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.LinearAlgebra.UnitaryGroup
public import ForPhyslib.QuantumInfo.Measurements.BornPMF
public import ForMathlib.Probability.ProbabilityMassFunction.FirstSuccess

/-! # Probability interfaces for Shor's sampled circuit and classical postprocessing

The physical register sampler feeds an actual `PMF.bind` and `PMF.map` program.
A successful order sample and a favorable classical base can be proved separately;
their event bounds compose, and independent retries have an exact failure power.
No QPE approximation bound, totient estimate or favorable-base estimate is assumed
as a library axiom: these are explicit hypotheses at the composition boundary.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor
open scoped BigOperators Classical
open ENNReal
variable {A X Y : Type*}

/-- Sample a classical base, sample its circuit outcome, then postprocess that pair. -/
def sampleAndPostprocess (bases : PMF A) (samples : A → PMF X)
    (process : A → X → Option Y) : PMF (Option Y) :=
  bases.bind (fun a => (samples a).map (process a))

/-- A normalized physical output vector supplies the circuit's actual Born sampler. -/
def quantumBody [Fintype X] (bases : PMF A) (ψ : A → X → ℂ)
    (hψ : ∀ a, ∑ x, Complex.normSq (ψ a x) = 1) (process : A → X → Option Y) : PMF (Option Y) :=
  sampleAndPostprocess bases (fun a => Born.pmf (ψ a) (hψ a)) process

/-- Actual unitary circuit families provide normalized output samplers directly from
normalized inputs; an output-normalization premise is discharged by unitarity. -/
def unitaryBody [Fintype X] [DecidableEq X] (bases : PMF A)
    (U : A → Matrix.unitaryGroup X ℂ) (ψ : A → X → ℂ)
    (hψ : ∀ a, ∑ x, Complex.normSq (ψ a x) = 1) (process : A → X → Option Y) : PMF (Option Y) :=
  quantumBody bases (fun a => (U a).val.mulVec (ψ a))
    (fun a => (Matrix.unitaryGroup.sum_normSq_mulVec (U a) (ψ a)).trans (hψ a)) process

/-- The program's success mass is exactly the finite sum used by the source algorithm. -/
theorem quantumBody_success_probability [Fintype A] [Fintype X]
    (bases : PMF A) (ψ : A → X → ℂ) (hψ : ∀ a, ∑ x, Complex.normSq (ψ a x) = 1)
    (process : A → X → Option Y) :
    ((quantumBody bases ψ hψ process).toOuterMeasure {o | o.isSome}).toReal =
      ∑ a, (bases a).toReal *
        ∑ x, if (process a x).isSome then Complex.normSq (ψ a x) else 0 := by
  classical
  rw [quantumBody, sampleAndPostprocess, PMF.toOuterMeasure_bind_toReal]
  apply Finset.sum_congr rfl
  intro a _
  rw [Born.map_event_probability]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (process a x).isSome = true <;> simp [h]

/-- Favorable-base mass times conditional order-recovery mass bounds whole-body success. -/
theorem sampleAndPostprocess_success_lowerBound (bases : PMF A) (samples : A → PMF X)
    (process : A → X → Option Y) (good : Set A) (a b : ℝ≥0∞)
    (hgood : a ≤ bases.toOuterMeasure good)
    (hbody : ∀ x ∈ good, b ≤ ((samples x).map (process x)).toOuterMeasure {o | o.isSome}) :
    a*b ≤ (sampleAndPostprocess bases samples process).toOuterMeasure {o | o.isSome} :=
  PMF.toOuterMeasure_bind_ge_product bases (fun x => (samples x).map (process x))
    good {o | o.isSome} a b hgood hbody

/-- The source-facing real form multiplies a favorable-base fraction and a
per-base success guarantee without ENNReal conversion obligations at call sites. -/
theorem sampleAndPostprocess_success_lowerBound_real (bases : PMF A) (samples : A → PMF X)
    (process : A → X → Option Y) (good : Set A) (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hgood : a ≤ (bases.toOuterMeasure good).toReal)
    (hbody : ∀ x ∈ good, b ≤ (((samples x).map (process x)).toOuterMeasure {o | o.isSome}).toReal) :
    a*b ≤ ((sampleAndPostprocess bases samples process).toOuterMeasure {o | o.isSome}).toReal :=
  PMF.toOuterMeasure_bind_toReal_ge_product bases (fun x => (samples x).map (process x))
    good {o | o.isSome} a b ha0 hb0 hgood hbody

/-- Retry failure bound for the actual composed base/circuit/postprocessing sampler. -/
theorem quantumBody_retry_failure [Fintype X]
    (bases : PMF A) (ψ : A → X → ℂ) (hψ : ∀ a, ∑ x, Complex.normSq (ψ a x) = 1)
    (process : A → X → Option Y) (ε : ℝ)
    (hsuccess : ε ≤ ((quantumBody bases ψ hψ process).toOuterMeasure {o | o.isSome}).toReal)
    (k : Nat) :
    (PMF.firstSuccess (quantumBody bases ψ hψ process) k none).toReal ≤ (1-ε)^k :=
  PMF.firstSuccess_failure_bound _ ε hsuccess k

end SQIR.Shor
