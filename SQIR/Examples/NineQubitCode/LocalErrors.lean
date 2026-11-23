/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.NineQubitCode.Basic

/-! # Single-coordinate Pauli errors are genuine local physical operators -/

@[expose] public section
namespace SQIR.Examples.NineQubitCode
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The offset convention used by the pinned source. -/
def physical (j q : Fin 3) : Fin 9 := ⟨j.val * 3 + q.val, by omega⟩

def onePhaseBitError (j q : Fin 3) : Error :=
  ⟨j, [q], Function.update (fun _ => none) j (some q)⟩

private theorem triple_local (j q : Fin 3) (U : Matrix.unitaryGroup Bool ℂ) :
    tripleMatrix (if j = 0 then Matrix.unitaryAt q U else 1)
      (if j = 1 then Matrix.unitaryAt q U else 1)
      (if j = 2 then Matrix.unitaryAt q U else 1) = Matrix.unitaryAt (physical j q) U := by
  fin_cases j
  · have hq : q.castAdd 6 = physical 0 q := by apply Fin.ext; simp [physical]
    simpa [tripleMatrix, hq] using
      (Register.unitaryAt_left (m := 3) (n := 6) q U).symm
  · have hq : (q.castAdd 3).natAdd 3 = physical 1 q := by apply Fin.ext; simp [physical]
    simp [tripleMatrix]
    rw [← Register.unitaryAt_left, ← Register.unitaryAt_right, hq]
  · have hq : (q.natAdd 3).natAdd 3 = physical 2 q := by apply Fin.ext; simp [physical]; omega
    simp [tripleMatrix]
    rw [← Register.unitaryAt_right, ← Register.unitaryAt_right, hq]

/-- Identity error is exactly the identity full-register operator. -/
theorem noError_matrix : (applyError noError).matrix = 1 := by
  simp [applyError, noError, localPhases, blockPhase, blockFlip, tripleProgram,
    UnitaryProgram.matrix, Circuit.matrix_append]

/-- The source's one-bit error applies X at the actual selected coordinate. -/
theorem oneBitError_matrix (j q : Fin 3) :
    (applyError (oneBitError j q)).matrix = (Gate.x (physical j q)).matrix := by
  have hh := triple_local j q (qubitUnitary Qubit.X)
  fin_cases j
  all_goals simpa [applyError, oneBitError, localPhases, blockPhase, blockFlip,
    tripleProgram, UnitaryProgram.matrix, Circuit.matrix_append, Gate.matrix,
    tripleMatrix, Function.update] using hh

/-- The source's one-phase error applies Z at the actual selected coordinate. -/
theorem onePhaseError_matrix (j q : Fin 3) :
    (applyError (onePhaseError j q)).matrix = (Gate.z (physical j q)).matrix := by
  have hh := triple_local j q (qubitUnitary Qubit.Z)
  fin_cases j
  all_goals simpa [applyError, onePhaseError, localPhases, blockPhase, blockFlip,
    tripleProgram, UnitaryProgram.matrix, Circuit.matrix_append, Gate.matrix,
    tripleMatrix, Function.update] using hh

/-- Source execution order is Z then X, so the exact matrix is X multiplied by Z. -/
theorem onePhaseBitError_matrix (j q : Fin 3) :
    (applyError (onePhaseBitError j q)).matrix =
      (Gate.x (physical j q)).matrix * (Gate.z (physical j q)).matrix := by
  have hh := triple_local j q (qubitUnitary Qubit.X * qubitUnitary Qubit.Z)
  fin_cases j
  all_goals simpa [applyError, onePhaseBitError, localPhases, blockPhase, blockFlip,
    tripleProgram, UnitaryProgram.matrix, Circuit.matrix_append, Gate.matrix,
    tripleMatrix, Function.update, Matrix.unitaryAt_mul] using hh

end SQIR.Examples.NineQubitCode
