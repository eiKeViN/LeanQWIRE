/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.GateIdentities
public import SQIR.UnitaryOps.ProjectorEquations
public import SQIR.Equivalences.PhaseConjugation

/-! # Structural and projector equations on reordered coordinates and spectators -/

@[expose] public section
namespace SQIRTests.CoreEquivalences
open SQIR

/-- Routing from 4 through 1 reaches target 3; coordinates 0 and 2 remain spectators. -/
theorem swap_routes_nonadjacent_control :
    ((UnitaryProgram.SWAP (4 : Fin 5) 1 (by decide)).seq
      ((UnitaryProgram.cnot 1 3 (by decide)).seq
        (UnitaryProgram.SWAP 4 1 (by decide)))).matrix =
      (UnitaryProgram.cnot 4 3 (by decide)).matrix :=
  SQIR.CoreEquivalences.swap_extends_cnot 4 1 3 (by decide) (by decide) (by decide)

/-- X on a control is transported with the target correction, retaining the exact scalar. -/
theorem corrected_control_flip :
    Circuit.matrix [.x (4 : Fin 5), .cx 4 1 (by decide)] =
      Circuit.matrix [.cx 4 1 (by decide), .x 4, .x 1] :=
  SQIR.CoreEquivalences.x_cnot_control 4 1 (by decide)

/-- On a selected true subspace the entire real phase is retained, including spectator entries. -/
theorem selected_phase (θ : ℝ) :
    (UnitaryProgram.Rz (3 : Fin 5) θ).matrix.val * Measurement.projector 3 true =
      Complex.exp ((θ : ℂ) * Complex.I) • Measurement.projector 3 true := by
  simpa using SQIR.CoreEquivalences.phase_projector (3 : Fin 5) true θ

/-- An unselected false control block is exactly its projector, even for a nontrivial body. -/
theorem disabled_has_no_scalar (θ φ lam : ℝ) :
    Measurement.projector (2 : Fin 5) false *
        (NativeCircuit.controlAt 2 [.single 4 θ φ lam, .cnot 1 3 (by decide)]
          (by simp [NativeCircuit.Fresh, NativeGate.Fresh, NativeGate.support])).matrix.val =
      Measurement.projector 2 false :=
  SQIR.CoreEquivalences.control_projector_false _ _ _

/-- A true target is transported to false when the separately selected control is true. -/
theorem selected_cnot_toggles :
    Measurement.projector (1 : Fin 5) false * Measurement.projector 4 true *
        (Gate.cx 4 1 (by decide)).matrix.val =
      Measurement.projector 4 true * (Gate.cx 4 1 (by decide)).matrix.val *
        Measurement.projector 1 true := by
  simpa using SQIR.CoreEquivalences.projector_cnot_target
    (4 : Fin 5) 1 true true (by decide)

end SQIRTests.CoreEquivalences
