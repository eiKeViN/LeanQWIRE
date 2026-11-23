/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Main.Algorithm
import SQIR.Shor.CompleteResources

/-! # Final constructed factoring body and its emitted-circuit resource contract -/
namespace SQIRTests.ShorAlgorithm
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

private theorem not_primePow {N : Nat} (h3 : 3 ∣ N) (h5 : 5 ∣ N) : ¬IsPrimePow N := by
  rw [isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, _, hp⟩
  have h₃ := hp 3 ⟨by decide, h3⟩
  have h₅ := hp 5 ⟨by decide, h5⟩
  omega

/-- The actual generated uniform-base algorithm needs no circuit implementation premise. -/
example : (1/32 : ℝ) ≤ ((Algorithm.body 15 (by decide)).toOuterMeasure {o | o.isSome}).toReal := by
  have h := Algorithm.success (N := 15) (by decide) (by decide)
    (not_primePow (by decide) (by decide))
  simpa only [show Nat.log2 15 = 3 from by decide, Nat.cast_ofNat,
    show (1 : ℝ)/(8*(3+1)) = 1/32 from by norm_num] using h

/-- Repeated prime factors are allowed: no squarefree-modulus hypothesis is hidden. -/
example : (1/48 : ℝ) ≤ ((Algorithm.body 45 (by decide)).toOuterMeasure {o | o.isSome}).toReal := by
  have h := Algorithm.success (N := 45) (by decide) (by decide)
    (not_primePow (by decide) (by decide))
  simpa only [show Nat.log2 45 = 5 from by decide, Nat.cast_ofNat,
    show (1 : ℝ)/(8*(5+1)) = 1/48 from by norm_num] using h

example (k : Nat) :
    (PMF.firstSuccess (Algorithm.body 15 (by decide)) k none).toReal ≤ (31/32 : ℝ)^k := by
  have h := Algorithm.retry_failure (N := 15) (by decide) (by decide)
    (not_primePow (by decide) (by decide)) k
  simpa only [show Nat.log2 15 = 3 from by decide, Nat.cast_ofNat,
    show (1 : ℝ)-1/(8*(3+1)) = 31/32 from by norm_num] using h

example (a : Nat) :
    (Executable.circuit (estimatorWidth 15) (arithmeticWidth 15) a 15).length ≤
      ResourceBounds.circuitBudget (2*arithmeticWidth 15) (arithmeticWidth 15) :=
  ResourceBounds.default_circuit_bound (by decide)

example : Constructed.qubits (estimatorWidth 15) (arithmeticWidth 15) = 32 := by decide

#print axioms Algorithm.success
#print axioms Algorithm.retry_failure
#print axioms Algorithm.output_sound
#print axioms ResourceBounds.default_circuit_bound

end SQIRTests.ShorAlgorithm
