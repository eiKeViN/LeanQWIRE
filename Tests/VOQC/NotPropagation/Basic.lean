/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VOQC.NotPropagation.Basic

/-! # Executable finite-frame and scalar-phase regressions -/
namespace VOQCTests.NotPropagation
open SQIR

example : VOQC.notPropagation ([.x 2,.h 0,.x 2] : Circuit 3) = [.h 0] := by decide +kernel

example : VOQC.notPropagation ([.x 0,.h 0] : Circuit 2) = [.h 0,.z 0] := by decide +kernel

example : VOQC.notPropagation ([.x 0,.phase (1/4) 0] : Circuit 2) =
    [.phase (7/4) 0,.x 0] := by decide +kernel

example : VOQC.notPropagation ([.x 0,.phase (-(1/4)) 0,.x 0] : Circuit 2) =
    [.phase (9/4) 0] := by decide +kernel

-- All four pending-control/target combinations through CNOT.
example : VOQC.notPropagation ([.cx 0 1 (by decide)] : Circuit 2) =
    [.cx 0 1 (by decide)] := by decide +kernel
example : VOQC.notPropagation ([.x 1,.cx 0 1 (by decide)] : Circuit 2) =
    [.cx 0 1 (by decide),.x 1] := by decide +kernel
example : VOQC.notPropagation ([.x 0,.cx 0 1 (by decide)] : Circuit 2) =
    [.cx 0 1 (by decide),.x 0,.x 1] := by decide +kernel
example : VOQC.notPropagation ([.x 0,.x 1,.cx 0 1 (by decide)] : Circuit 2) =
    [.cx 0 1 (by decide),.x 0] := by decide +kernel

def cascade : Circuit 4 :=
  [.x 0,.cx 0 2 (by decide),.h 1,.cx 2 3 (by decide),.phase (1/4) 3,
    .h 3,.x 0,.x 2]

example : VOQC.notPropagation cascade =
    [.cx 0 2 (by decide),.h 1,.cx 2 3 (by decide),.phase (7/4) 3,.h 3,.z 3] := by
  decide +kernel

example : (VOQC.notPropagation ([.x 0,.cx 0 1 (by decide)] : Circuit 2)).length = 3 := by
  decide +kernel

-- Scalar equivalence is essential: X Z X has the opposite zero-basis amplitude.
def scalarInput : Circuit 1 := [.x 0,.phase 1 0,.x 0]
example : VOQC.notPropagation scalarInput = [.phase 1 0] := by decide +kernel

theorem scalar_difference : (VOQC.notPropagation scalarInput).matrix ≠ scalarInput.matrix := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 1) ℂ =>
    U.val (fun _ => false) (fun _ => false)) h
  norm_num [scalarInput,VOQC.notPropagation,VOQC.NotPropagation.run,
    VOQC.NotPropagation.step,VOQC.NotPropagation.toggle,VOQC.NotPropagation.frame,
    VOQC.NotPropagation.frameList,VOQC.NotPropagation.positions,
    Circuit.matrix_cons,Circuit.matrix_nil,Gate.matrix,
    ← Matrix.unitaryAt_mul,← qubitUnitary_mul,Qubit.phaseQ_one_eq_Z,Qubit.X,Qubit.Z,
    qubitUnitary,finTwoEquiv,Matrix.unitaryAt_apply,Matrix.mul_apply] at he

example : (VOQC.notPropagation scalarInput).channel = scalarInput.channel :=
  VOQC.notPropagation_channel scalarInput

example : VOQC.notPropagationRaw 2 [.x 0,.cx 0 1] = some [.cx 0 1,.x 0,.x 1] := by
  decide +kernel
example : VOQC.notPropagationRaw 2 [.phase 0 2] = none := by decide +kernel
example : VOQC.notPropagationRaw 2 [.cx 1 1] = none := by decide +kernel

example : VOQC.Respects (fun c t : Fin 4 => c < t) (VOQC.notPropagation cascade) := by
  apply VOQC.notPropagation_respects
  simp [VOQC.Respects,cascade,VOQC.GateAllowed]

end VOQCTests.NotPropagation
