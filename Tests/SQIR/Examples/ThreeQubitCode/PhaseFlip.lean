/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.ThreeQubitCode.PhaseFlip

/-! # Physical phase-code regressions with complex coherence and syndrome labels -/

@[expose] public section
namespace SQIRTests.ThreeQubitPhaseFlip
open SQIR SQIR.Examples.ThreeQubitCode

/-- Actual native recovery length includes all three decomposed Toffolis and both H layers. -/
example : (PhaseFlip.circuit .q2).length = 65 := by decide

/-- An imaginary relative amplitude survives a Z error at the third data position. -/
theorem imaginary_coherence :
    (PhaseFlip.circuit .q2).matrix.val.mulVec
      (ket (inputBasis false) + Complex.I • ket (inputBasis true)) =
      ket (![false, false, false, true, true] : Register 5) +
        Complex.I • ket (![true, false, false, true, true] : Register 5) := by
  simpa [outputBasis, syndrome] using PhaseFlip.correct .q2 1 Complex.I

/-- A Z on the first data wire emits the source's 01 syndrome, not 10. -/
theorem first_error_syndrome :
    (PhaseFlip.circuit .q0).matrix.val.mulVec (ket (inputBasis true)) =
      ket (![true, false, false, false, true] : Register 5) := by
  simpa [outputBasis, syndrome] using PhaseFlip.correct_basis .q0 true

/-- With no error the two recovery ancillas remain zero. -/
theorem no_error :
    (PhaseFlip.circuit .none).matrix.val.mulVec
      (ket (inputBasis false) - ket (inputBasis true)) =
      ket (inputBasis false) - ket (inputBasis true) := by
  simpa [outputBasis, inputBasis, syndrome, sub_eq_add_neg] using
    PhaseFlip.correct .none 1 (-1)

end SQIRTests.ThreeQubitPhaseFlip
