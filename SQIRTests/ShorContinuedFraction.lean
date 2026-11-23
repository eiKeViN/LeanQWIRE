/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.ContinuedFraction
public meta import SQIR.Shor.ContinuedFraction

/-! # Classical order-finding postprocessing acceptance examples -/

namespace SQIRTests.ShorContinuedFraction
open SQIR.Shor.ContinuedFraction

/-- Eight measured bits produce the source-sized eighteen candidate positions. -/
example : (candidatesAtPrecision 85 8).length = 18 := by decide

/-- A genuinely rounded 1/3 eigenphase is recovered through the complete arithmetic bridge. -/
example : 3 ∈ candidatesAtPrecision 85 8 := by
  apply nearest_sample_period_mem_precision (j := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Exact source-style scan equivalence holds for every sample, not only selected examples. -/
example (sample m base modulus : Nat) :
    firstAcceptedAtPrecision sample m (validatesOrder base modulus) =
      recoverOrder sample m base modulus :=
  firstAcceptedAtPrecision_validatesOrder_eq_recoverOrder sample m base modulus

/-- The actual candidate list stays ordered across the terminating repeated tail. -/
example (sample m : Nat) : (candidatesAtPrecision sample m).Pairwise (· ≤ ·) :=
  candidatesAtPrecision_pairwise sample m

/- Runtime assertions exercise the actual rational evaluator and modular validator. -/
#guard firstAcceptedAtPrecision 85 8 (fun r => decide (0 < r) && (2^r % 7 == 1)) == some 3
#guard firstAcceptedAtPrecision 64 8 (fun r => decide (0 < r) && (2^r % 15 == 1)) == some 4
#guard recoverOrder 85 8 2 7 == some 3
#guard recoverOrder 64 8 2 15 == some 4

/-- Without coprimality the sample determines a reduced denominator, not necessarily the order. -/
example : reducedPeriod 2 4 = 2 := by decide
#guard (candidatesAtPrecision 128 8).contains 2
#guard !((candidatesAtPrecision 128 8).contains 4)
#guard firstAcceptedAtPrecision 128 8 (fun r => decide (0 < r) && (2^r % 15 == 1)) == none
#guard recoverOrder 128 8 2 15 == none

/- Empty precision retains the mathematically consistent zero convergent. -/
#guard candidatesAtPrecision 0 0 == [1,1]

end SQIRTests.ShorContinuedFraction
