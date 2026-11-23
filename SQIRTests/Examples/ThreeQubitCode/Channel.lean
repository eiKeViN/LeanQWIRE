/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.ThreeQubitCode.Channel

/-! # Logical coherence and syndrome-factorization regressions -/

namespace SQIRTests.ThreeQubitChannel
open SQIR SQIR.Examples.ThreeQubitCode

/-- The actual corrected output retains imaginary logical coherence in the right syndrome. -/
theorem bit_flip_imaginary_coherence :
    (BitFlip.circuit .q1).channel
      (MatrixMap.conj inputEmbedding (Matrix.single false true Complex.I))
      (outputBasis .q1 false) (outputBasis .q1 true) = Complex.I := by
  rw [BitFlip.channel_correct]
  change MatrixMap.conj (outputEmbedding .q1) (Matrix.single false true Complex.I)
    (Fin.cons false (outputAncillas .q1)) (Fin.cons true (outputAncillas .q1)) = _
  simp [outputEmbedding_conj_apply]

/-- Phase correction restores all four logical matrix entries, without renormalizing. -/
example (ρ : Matrix Bool Bool ℂ) :
    logicalReduction ((PhaseFlip.circuit .q2).channel
      (MatrixMap.conj inputEmbedding ρ)) = ρ :=
  PhaseFlip.logical_channel_correct .q2 ρ

/-- Syndrome positions are not silently discarded from the complete output specification. -/
example : outputAncillas .q1 = ![false, false, true, false] := rfl

end SQIRTests.ThreeQubitChannel
