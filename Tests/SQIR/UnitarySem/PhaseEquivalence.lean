/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.PhaseConjugation
public import Tests.SQIR.UnitarySem.Phases

/-! # Scalar-aware amplitude versus density regression -/

namespace SQIRTests.PhaseEquivalence

open SQIR

/-- X–S–X and S† share a channel, although their exact amplitudes differ by i. -/
theorem x_S_x_phaseEquivalent : Circuit.PhaseEquivalent
    ([.x 0, Gate.S 0, .x 0] : Circuit 1) [Gate.Sdg 0] := by
  simpa only [Gate.S, Gate.Sdg] using Circuit.x_phase_x_phaseEquivalent (1 / 2) (0 : Fin 1)

theorem x_S_x_channel :
    Circuit.channel ([.x 0, Gate.S 0, .x 0] : Circuit 1) =
      Circuit.channel ([Gate.Sdg 0] : Circuit 1) :=
  x_S_x_phaseEquivalent.channel_eq

/-- The phase-insensitive relation must not collapse to exact matrix equality. -/
theorem x_S_x_still_not_exact :
    Circuit.matrix ([.x 0, Gate.S 0, .x 0] : Circuit 1) ≠
      Circuit.matrix ([Gate.Sdg 0] : Circuit 1) :=
  SQIRTests.Phases.x_S_x_not_Sdg

theorem x_S_x_in_context (pre post : Circuit 1) : Circuit.PhaseEquivalent
    (pre ++ [.x 0, Gate.S 0, .x 0] ++ post)
    (pre ++ [Gate.Sdg 0] ++ post) :=
  x_S_x_phaseEquivalent.context pre post

end SQIRTests.PhaseEquivalence
