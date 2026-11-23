/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Main.SourceBounds

/-! # Exact source-rate comparison on the constructed algorithm -/
namespace SQIRTests.ShorSourceBounds
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

/-- The smallest logarithmic boundary has no zero-denominator exceptional case. -/
example : sourceKappa ≤ (1 : ℝ)/8 := by
  have h := source_perBase_rate_le (L := 1) (by norm_num)
  norm_num at h ⊢
  exact h

private theorem fifteen_not_primePow : ¬IsPrimePow 15 := by
  rw [isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, hp, huniq⟩
  have h3 := huniq 3 ⟨by decide, by decide⟩
  have h5 := huniq 5 ⟨by decide, by decide⟩
  omega

/-- The exact old rate applies to the new complete emitted-circuit sampler. -/
example : sourceKappa/(2*(3 : ℝ)^4) ≤
    ((Algorithm.body 15 (by decide)).toOuterMeasure {o | o.isSome}).toReal := by
  have h := Algorithm.legacy_success (N := 15) (by decide) (by decide) fifteen_not_primePow
  simpa only [show Nat.log2 15 = 3 by decide, Nat.cast_ofNat] using h

#print axioms sourceKappa_le_one_eighth
#print axioms Algorithm.legacy_success
#print axioms Algorithm.legacy_retry_failure

end SQIRTests.ShorSourceBounds
