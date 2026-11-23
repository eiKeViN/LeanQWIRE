/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.ConstructedCircuit
public import SQIR.Shor.ExtrShor.ExecutablePlan
public import SQIR.Shor.Main.VerifiedBody
public import SQIR.Shor.Main.Execution

/-! # Constructed Shor algorithm: no modular-implementation premise

The sampler below uses the generated native circuit on zero input. The
previous mathematical consumer is recovered by a proved equality of complete
sampling laws, after discharging its implementation contract internally.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor.Algorithm
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def programs (N : Nat) (i : Fin (N-1)) :
    UnitaryProgram (arithmeticWidth N+Arithmetic.Modular.workspace (arithmeticWidth N)) :=
  Arithmetic.Modular.program (arithmeticWidth N) N (baseValue i)

/-- Quantum runs are skipped when the classical gcd already supplies a factor. -/
def samples (N : Nat) (i : Fin (N-1)) : PMF (Fin (2^(estimatorWidth N))) :=
  if (baseValue i).Coprime N then
    Executable.gridSampler (estimatorWidth N) (arithmeticWidth N) (baseValue i) N
  else PMF.pure ⟨0, by positivity⟩

/-- Uniform source base, synthesized variable-power QPE, measurement and checked recovery. -/
def body (N : Nat) (hN : 1 < N) : PMF (Option Nat) :=
  classicalBody hN (estimatorWidth N) (samples N)

theorem programs_implement {N : Nat} (hN : 1 < N) (i : Fin (N-1))
    (hi : (baseValue i).Coprime N) :
    Orbit.ImplementsCleanModularMultiply (n := arithmeticWidth N)
      (w := Arithmetic.Modular.workspace (arithmeticWidth N)) (programs N i) (baseValue i) N :=
  Arithmetic.Modular.program_implements hN (arithmeticWidth_bounds (by omega)).1
    (baseValue_lt i) hi

/-- Every estimator event of the actual efficient circuit has the reference law. -/
theorem samples_eq_reference {N : Nat} [NeZero N] (hN : 1 < N) :
    samples N = bodySamples (Arithmetic.Modular.workspace (arithmeticWidth N)) (programs N) := by
  funext i
  by_cases hi : (baseValue i).Coprime N
  · simp only [samples, bodySamples, ite_eq_left hi, dite_eq_left hi, programs]
    rw [Executable.gridSampler_eq]
    exact Constructed.sampler_eq_reference hN (arithmeticWidth_bounds (by omega)).1 hi
      (baseValue_lt i)
  · simp only [samples, bodySamples, ite_eq_right hi, dite_eq_right hi]

/-- The supplied-program premise of the mathematics stage is now discharged. -/
theorem body_eq_reference {N : Nat} [NeZero N] (hN : 1 < N) :
    body N hN = verifiedBody hN (Arithmetic.Modular.workspace (arithmeticWidth N)) (programs N) := by
  unfold body verifiedBody
  rw [samples_eq_reference hN]

/-- Final one-round correctness on the source's intended factoring domain. -/
theorem success {N : Nat} (hN : 1 < N) (hodd : Odd N) (hnot : ¬IsPrimePow N) :
    (1 : ℝ)/(8*((N.log2 : ℝ)+1)) ≤ ((body N hN).toOuterMeasure {o | o.isSome}).toReal := by
  let : NeZero N := ⟨by omega⟩
  rw [body_eq_reference hN]
  exact verifiedBody_success hN hodd hnot _ (programs N) (programs_implement hN)

/-- Independent repetitions amplify the actual constructed algorithm, including k=0. -/
theorem retry_failure {N : Nat} (hN : 1 < N) (hodd : Odd N)
    (hnot : ¬IsPrimePow N) (k : Nat) :
    (PMF.firstSuccess (body N hN) k none).toReal ≤
      (1-1/(8*((N.log2 : ℝ)+1)))^k :=
  PMF.firstSuccess_failure_bound _ _ (success hN hodd hnot) k

/-- Every supported returned number is a proper divisor, without any input primality promise. -/
theorem output_sound {N : Nat} (hN : 1 < N) {d : Nat}
    (hd : some d ∈ (body N hN).support) : ProperFactor N d := by
  let : NeZero N := ⟨by omega⟩
  rw [body_eq_reference hN] at hd
  exact verifiedBody_sound hN _ (programs N) hd

theorem retry_output_sound {N : Nat} (hN : 1 < N) (k : Nat) {d : Nat}
    (hd : some d ∈ (PMF.firstSuccess (body N hN) k).support) : ProperFactor N d :=
  output_sound hN (PMF.mem_support_firstSuccess_some _ k d hd)

/-- The same bound applies at the external receipt interface under Born/freshness conformance. -/
theorem receipt_law {N : Nat} (hN : 1 < N) :
    (Execution.receiptPMF hN (estimatorWidth N) (samples N)).map
      (Execution.process N (estimatorWidth N)) = body N hN :=
  Execution.receipt_process_law hN _ _

end SQIR.Shor.Algorithm
