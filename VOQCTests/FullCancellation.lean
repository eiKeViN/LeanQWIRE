/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC

/-! # Executable checks of the complete source-family cancellation entry point

Each family has a literal and a gapped fixture. The expected outputs are instruction lists,
independent of matrix evaluation. Additional rejection cases exercise the first-reference guards,
phase periodicity, genuine adjoints, and checking before removal of an identity phase.
-/

@[expose] public section

namespace VOQCTests.FullCancellation

open SQIR

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def phaseH : Circuit 4 :=
  [.phase (1/4) 1, .h 1, .cx 0 1 (by decide), .h 1, .phase (-(1/4)) 1]

def phaseC : Circuit 4 :=
  [.phase (1/4) 1, .cx 0 1 (by decide), .phase (1/2) 1,
    .cx 0 1 (by decide), .phase (-(1/4)) 1]

def phaseControl : Circuit 4 :=
  [.phase (1/4) 0, .cx 0 1 (by decide), .phase (-(1/4)) 0]

def xTarget : Circuit 4 := [.x 1, .cx 0 1 (by decide), .x 1]

def cnotPhase : Circuit 4 := [.cx 0 1 (by decide), .phase (1/4) 0, .cx 0 1 (by decide)]

def cnotTarget : Circuit 4 :=
  [.cx 0 1 (by decide), .cx 2 1 (by decide), .cx 0 1 (by decide)]

def cnotControl : Circuit 4 :=
  [.cx 0 1 (by decide), .cx 0 2 (by decide), .cx 0 1 (by decide)]

def cnotH : Circuit 4 :=
  [.cx 0 1 (by decide), .h 1, .cx 1 2 (by decide), .h 1, .cx 0 1 (by decide)]

def cnotSwap : Circuit 4 :=
  [.cx 0 1 (by decide), .phase (1/4) 1, .cx 0 1 (by decide),
    .phase (1/2) 1, .cx 0 1 (by decide)]

/-- All nine named dispatch families recognize their actual indexed gate inputs. -/
theorem all_families_match :
    (VOQC.phaseHRule (1/4) (1 : Fin 4) phaseH.tail).isSome = true ∧
    (VOQC.phaseCRule (1/4) (1 : Fin 4) phaseC.tail).isSome = true ∧
    (VOQC.phaseControlRule (1/4) (0 : Fin 4) phaseControl.tail).isSome = true ∧
    (VOQC.xTargetRule (1 : Fin 4) xTarget.tail).isSome = true ∧
    (VOQC.cnotPhaseRule (0 : Fin 4) 1 (by decide) cnotPhase.tail).isSome = true ∧
    (VOQC.cnotTargetRule (0 : Fin 4) 1 (by decide) cnotTarget.tail).isSome = true ∧
    (VOQC.cnotControlRule (0 : Fin 4) 1 (by decide) cnotControl.tail).isSome = true ∧
    (VOQC.cnotHRule (0 : Fin 4) 1 (by decide) cnotH.tail).isSome = true ∧
    (VOQC.cnotSwapRule (0 : Fin 4) 1 (by decide) cnotSwap.tail).isSome = true := by decide +kernel

theorem phaseH_result : VOQC.cancelGates phaseH = [.h 1, .cx 0 1 (by decide), .h 1] := by decide +kernel

theorem phaseC_result : VOQC.cancelGates phaseC =
    [.cx 0 1 (by decide), .phase (1/2) 1, .cx 0 1 (by decide)] := by decide +kernel

theorem phaseControl_result : VOQC.cancelGates phaseControl = [.cx 0 1 (by decide)] := by decide +kernel

theorem xTarget_result : VOQC.cancelGates xTarget = [.cx 0 1 (by decide)] := by decide +kernel

theorem cnotPhase_result : VOQC.cancelGates cnotPhase = [.phase (1/4) 0] := by decide +kernel

theorem cnotTarget_result : VOQC.cancelGates cnotTarget = [.cx 2 1 (by decide)] := by decide +kernel

theorem cnotControl_result : VOQC.cancelGates cnotControl = [.cx 0 2 (by decide)] := by decide +kernel

theorem cnotH_result : VOQC.cancelGates cnotH = [.h 1, .cx 1 2 (by decide), .h 1] := by decide +kernel

theorem cnotSwap_result : VOQC.cancelGates cnotSwap =
    [.phase (1/2) 1, .cx 0 1 (by decide), .phase (1/4) 1] := by decide +kernel

/-- The phase-H rule allows gaps acting on the CNOT control. -/
def gappedPhaseH : Circuit 4 :=
  [.phase (1/4) 1, .x 0, .h 1, .h 0, .cx 0 1 (by decide),
    .z 0, .h 1, .phase (-(1/4)) 1]

def gappedPhaseC : Circuit 4 :=
  [.phase (1/4) 1, .x 0, .cx 0 1 (by decide), .h 2, .phase (1/2) 1,
    .x 2, .cx 0 1 (by decide), .phase (-(1/4)) 1]

def gappedPhaseControl : Circuit 4 :=
  [.phase (1/4) 0, .h 1, .cx 0 1 (by decide), .x 1, .phase (-(1/4)) 0]

def gappedXTarget : Circuit 4 := [.x 1, .h 0, .cx 0 1 (by decide), .x 0, .x 1]

def gappedCnotPhase : Circuit 4 :=
  [.cx 0 1 (by decide), .h 2, .phase (1/4) 0, .x 2, .cx 0 1 (by decide)]

def gappedCnotTarget : Circuit 4 :=
  [.cx 0 1 (by decide), .h 3, .cx 2 1 (by decide), .x 3, .cx 0 1 (by decide)]

def gappedCnotControl : Circuit 4 :=
  [.cx 0 1 (by decide), .h 3, .cx 0 2 (by decide), .x 3, .cx 0 1 (by decide)]

/-- The last gap may act on the outer control; it must return to the unprocessed suffix. -/
def gappedCnotH : Circuit 4 :=
  [.cx 0 1 (by decide), .h 3, .h 1, .x 3, .cx 1 2 (by decide),
    .phase (1/4) 0, .h 1, .cx 0 1 (by decide)]

def gappedCnotSwap : Circuit 4 :=
  [.cx 0 1 (by decide), .h 3, .phase (1/4) 1, .x 3, .cx 0 1 (by decide),
    .phase (1/4) 0, .phase (1/2) 1, .cx 0 1 (by decide)]

theorem gappedPhaseH_result : VOQC.cancelGates gappedPhaseH =
    [.x 0, .h 1, .h 0, .cx 0 1 (by decide), .phase 1 0, .h 1] := by decide +kernel

theorem gappedPhaseC_result : VOQC.cancelGates gappedPhaseC =
    [.x 0, .cx 0 1 (by decide), .h 2, .phase (1/2) 1, .x 2, .cx 0 1 (by decide)] := by decide +kernel

theorem gappedPhaseControl_result : VOQC.cancelGates gappedPhaseControl =
    [.h 1, .cx 0 1 (by decide), .x 1] := by decide +kernel

theorem gappedXTarget_result : VOQC.cancelGates gappedXTarget =
    [.h 0, .cx 0 1 (by decide), .x 0] := by decide +kernel

theorem gappedCnotPhase_result : VOQC.cancelGates gappedCnotPhase =
    [.phase (1/4) 0, .h 2, .x 2] := by decide +kernel

theorem gappedCnotTarget_result : VOQC.cancelGates gappedCnotTarget =
    [.h 3, .cx 2 1 (by decide), .x 3] := by decide +kernel

theorem gappedCnotControl_result : VOQC.cancelGates gappedCnotControl =
    [.h 3, .cx 0 2 (by decide), .x 3] := by decide +kernel

theorem gappedCnotH_result : VOQC.cancelGates gappedCnotH =
    [.phase (1/4) 0, .h 3, .h 1, .x 3, .cx 1 2 (by decide), .h 1] := by decide +kernel

/-- The H rule itself returns the final target-free gap to the suffix, as upstream. -/
theorem gappedCnotH_rule_payload :
    (VOQC.cnotHRule (0 : Fin 4) 1 (by decide) gappedCnotH.tail).map
      (fun r => (r.before, r.rest)) =
      some ([.h 3, .h 1, .x 3, .cx 1 2 (by decide), .h 1],
        [.phase (1/4) 0, .cx 0 1 (by decide)]) := by decide +kernel

theorem gappedCnotSwap_result : VOQC.cancelGates gappedCnotSwap =
    [.h 3, .phase (1/2) 1, .x 3, .cx 0 1 (by decide), .phase (1/4) 1, .phase (1/4) 0] := by decide +kernel

/-- Overlap guards are essential: an X on the control is not the target-X rule. -/
theorem reject_wrong_orientation :
    (VOQC.xTargetRule (0 : Fin 4) [.cx 0 1 (by decide)]).isSome = false := by decide +kernel

theorem reject_phase_on_target :
    (VOQC.phaseControlRule (1/4) (1 : Fin 4) [.cx 0 1 (by decide)]).isSome = false := by decide +kernel

theorem reject_h_control_feedback :
    (VOQC.cnotHRule (0 : Fin 4) 1 (by decide)
      [.h 1, .cx 1 0 (by decide), .h 1]).isSome = false := by decide +kernel

theorem reject_control_in_phase_gap :
    (VOQC.phaseCRule (1/4) (1 : Fin 4)
      [.cx 0 1 (by decide), .h 0, .phase (1/2) 1, .cx 0 1 (by decide)]).isSome = false := by decide +kernel

theorem reject_control_in_cnot_gap :
    (VOQC.cnotTargetRule (0 : Fin 4) 1 (by decide)
      [.h 0, .cx 2 1 (by decide)]).isSome = false := by decide +kernel

def blockedFeedback : Circuit 4 :=
  [.cx 0 1 (by decide), .h 1, .cx 1 0 (by decide), .h 1, .cx 0 1 (by decide)]

theorem blockedFeedback_result : VOQC.cancelGates blockedFeedback = blockedFeedback := by decide +kernel

theorem phase_target_stays_blocked : VOQC.cancelGates
    ([.phase (1/4) 1, .cx 0 1 (by decide), .phase (-(1/4)) 1] : Circuit 4) =
      [.phase (1/4) 1, .cx 0 1 (by decide), .phase (7/4) 1] := by decide +kernel

theorem negative_periodic_phase :
    VOQC.cancelGates ([.phase (-(9/4)) 0] : Circuit 1) = [.phase (7/4) 0] := by decide +kernel

theorem zero_periodic_phases :
    VOQC.cancelGates ([.phase (-2) 0, .phase 4 0] : Circuit 1) = [] := by decide +kernel

theorem canonical_Z : VOQC.cancelGates ([.z 0] : Circuit 1) = [.phase 1 0] := by decide +kernel

theorem T_twice_result :
    VOQC.cancelGates ([Gate.T 0, Gate.T 0] : Circuit 1) = [Gate.S 0] := by decide +kernel

theorem T_twice_not_removed :
    VOQC.cancelGates ([Gate.T 0, Gate.T 0] : Circuit 1) ≠ [] := by decide +kernel

theorem true_adjoint_pair :
    VOQC.cancelGates ([Gate.T 0, Gate.Tdg 0] : Circuit 1) = [] := by decide +kernel

/-- Checking precedes algebraic identity removal; the invalid operand cannot disappear. -/
theorem malformed_zero_phase : VOQC.cancelGatesRaw 0 [.phase 0 0] = none := by decide +kernel

theorem malformed_zero_phase_after_valid_gate :
    VOQC.cancelGatesRaw 1 [.h 0, .phase 0 1] = none := by decide +kernel

theorem empty_zero_width : VOQC.cancelGates ([] : Circuit 0) = [] := rfl

end VOQCTests.FullCancellation
