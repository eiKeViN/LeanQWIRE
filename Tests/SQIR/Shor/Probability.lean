/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.QPEGeneral.Sampling
public import SQIR.Examples.QPE.Basic

/-! # Probability interfaces exercised by an actual QPE and classical retry pipeline -/

@[expose] public section
noncomputable section
namespace SQIRTests.ShorProbability
open SQIR SQIR.Shor SQIR.Examples.QPE
open scoped BigOperators
open ENNReal

def target : Register 1 → ℂ := Pi.single (fun _ => true) 1

def initial : Register 3 → ℂ := joint (Pi.single (fun _ : Fin 2 => false) 1) target

/-- This is the actual emitted QPE program, with the identity's zero eigenphase. -/
def output : Register 3 → ℂ :=
  (circuit 2 (UnitaryProgram.skip 1)).lower.matrix.val.mulVec initial

theorem actual_output : output = Pi.single (![false,false,true] : Register 3) 1 := by
  have h := native_correct_exact 2 (UnitaryProgram.skip 1) target
    (fun _ : Fin 2 => false) (by simp [UnitaryProgram.matrix, SQIR.Examples.QFT.value])
  change output = _ at h
  rw [h]
  funext x
  have hx : x = (![false,false,true] : Register 3) ↔
      ((Register.splitAdd 2 1) x).1 = (fun _ => false) ∧
      ((Register.splitAdd 2 1) x).2 = (fun _ => true) := by
    constructor
    · intro h; subst x; decide
    · intro h
      apply (Register.splitAdd 2 1).injective
      have hs : (Register.splitAdd 2 1) (![false,false,true] : Register 3) =
          ((fun _ => false), (fun _ => true)) := by decide
      rw [hs]
      exact Prod.ext h.1 h.2
  simp only [joint, target, Pi.single_apply, hx, ite_and]
  split_ifs <;> simp

theorem output_normalized : ∑ x, Complex.normSq (output x) = 1 := by
  rw [actual_output]
  simp [Pi.single_apply]

/-- The sampler keeps the actual physical outcome before checking the classical base. -/
def process (favorable : Bool) (x : Register 3) : Option Nat :=
  if favorable then some (SQIR.Examples.QFT.value (((Register.splitAdd 2 1) x).1)) else none

def bases : PMF Bool := (ProbDistribution.uniform : ProbDistribution Bool).toPMF

def body : PMF (Option Nat) := quantumBody bases (fun _ => output)
  (fun _ => output_normalized) process

/-- Uniform base choice and actual Born measurement compose to success mass one half. -/
theorem body_success : (body.toOuterMeasure {o | o.isSome}).toReal = 1/2 := by
  rw [body, quantumBody_success_probability]
  simp [bases, ProbDistribution.uniform_def, process, actual_output, Pi.single_apply]

/-- All independent retries fail with the expected amplified upper bound. -/
theorem retry_bound (k : Nat) : (PMF.firstSuccess body k none).toReal ≤ (1/2 : ℝ)^k := by
  have h := PMF.firstSuccess_failure_bound body (1/2) (by rw [body_success]) k
  norm_num at h ⊢
  exact h

/-- The PMF marginal is the pre-existing QPE measurement API, not a surrogate score. -/
example (z : Register 2) :
    (((Born.pmf output output_normalized).map
      (fun x => ((Register.splitAdd 2 1) x).1)) z).toReal = outcomeProbability (n := 1) output z :=
  estimator_probability (k := 2) (n := 1) output output_normalized z

/-- Finite distribution transport is lossless for every physical outcome distribution. -/
example {α : Type*} [Fintype α] (d : ProbDistribution α) :
    ProbDistribution.ofPMF d.toPMF = d := ProbDistribution.ofPMF_toPMF d

end SQIRTests.ShorProbability
