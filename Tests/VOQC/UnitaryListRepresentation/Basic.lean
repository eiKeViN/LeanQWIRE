/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VOQC.UnitaryListRepresentation.Basic
import VOQC.GateCancellation.FullCancellation

/-! # Executable source matchers and a concrete nontrivial LCR optimization -/

namespace VOQCTests.UnitaryListRepresentation
open SQIR
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

example : VOQC.removePrefix
    ([.h 2,.cx 0 1 (by decide),.x 3,.h 2] : Circuit 4)
    [.cx 0 1 (by decide),.h 2] = some [.x 3,.h 2] := by decide +kernel

example : VOQC.removeSuffix
    ([.h 2,.cx 0 1 (by decide),.x 3,.h 2] : Circuit 4)
    [.cx 0 1 (by decide),.h 2] = some [.h 2,.x 3] := by decide +kernel

-- First-touch guards deliberately reject overlapping instructions, even when
-- another semantic commutation theorem might exist for the same pair.
example : VOQC.removePrefix ([.x 1,.cx 0 1 (by decide)] : Circuit 3)
    [.cx 0 1 (by decide)] = none := by decide +kernel
example : VOQC.removeSuffix ([.cx 0 1 (by decide),.h 0] : Circuit 3)
    [.cx 0 1 (by decide)] = none := by decide +kernel
example : VOQC.removePrefix ([.cx 1 0 (by decide)] : Circuit 3)
    [.cx 0 1 (by decide)] = none := by decide +kernel

example : VOQC.equalb ([.h 1,.x 0] : Circuit 3) [.x 0,.h 1] = true := by decide +kernel
example : VOQC.equalb ([.h 0,.x 0] : Circuit 3) [.x 0,.h 0] = false := by decide +kernel
example : VOQC.replacePattern ([.h 0,.x 2,.h 0,.h 1] : Circuit 3) [.h 0,.h 0] [] =
    some [.x 2,.h 1] := by decide +kernel

example : VOQC.getMatchingPrefix ([.x 0,.h 1] : Circuit 3) [.h 1,.x 0] =
    ([.x 0,.h 1],[],[]) := by decide +kernel

-- An unmatched X blocks the overlapping H; the independent H still joins the prefix.
example : VOQC.getMatchingPrefix ([.x 0,.h 0,.h 1] : Circuit 3) [.h 0,.x 0,.h 1] =
    ([.h 1],[.x 0,.h 0],[.h 0,.x 0]) := by decide +kernel

example : VOQC.getMatchingPrefix
    ([.cx 0 1 (by decide),.x 1,.h 2] : Circuit 3) [.x 1,.cx 0 1 (by decide),.h 2] =
      ([.h 2],[.cx 0 1 (by decide),.x 1],[.x 1,.cx 0 1 (by decide)]) := by decide +kernel

def body : Circuit 3 := [.cx 0 1 (by decide),.h 0,.phase (1/4) 0,.cx 0 1 (by decide)]
def left : Circuit 3 := [.cx 0 1 (by decide),.h 0,.phase (1/4) 0]
def center : Circuit 3 := [.h 0,.phase (1/4) 0]
def right : Circuit 3 := [.h 0,.phase (1/4) 0,.cx 0 1 (by decide)]

/-- The actual cancellation optimizer produces shorter repeated centers and fixed boundaries. -/
theorem actual_lcr : VOQC.lcr body VOQC.cancelGates = some (left,center,right) := by decide +kernel

/-- The generic projective loop theorem is instantiated with the actual executable optimizer. -/
theorem every_iteration (k : Nat) :
    Circuit.PhaseEquivalent (left ++ center.repeat k ++ right) (body.repeat (k+2)) :=
  VOQC.lcr_correct (fun c => Circuit.PhaseEquivalent.of_matrix_eq (VOQC.cancelGates_matrix c)) actual_lcr k

example (k : Nat) : (left ++ center.repeat k ++ right).channel = (body.repeat (k+2)).channel :=
  (every_iteration k).channel_eq

example : (left ++ center.repeat 10 ++ right).length = 26 ∧ (body.repeat 12).length = 48 := by
  decide +kernel

example : VOQC.lcr ([] : Circuit 0) VOQC.cancelGates = some ([],[],[]) := by decide +kernel

-- Rotation fusion can prevent the required repeated suffix from being present.
example : VOQC.lcr ([.h 0,.phase (1/4) 0,.h 0] : Circuit 2) VOQC.cancelGates = none := by
  decide +kernel

example : VOQC.Respects (fun c t : Fin 3 => c < t) left ∧
    VOQC.Respects (fun c t : Fin 3 => c < t) center ∧
    VOQC.Respects (fun c t : Fin 3 => c < t) right := by
  apply VOQC.lcr_respects (fun c t : Fin 3 => c < t)
    (fun c hc => VOQC.cancelGates_respects c _ hc) _ actual_lcr
  simp [body,VOQC.Respects,VOQC.GateAllowed]

end VOQCTests.UnitaryListRepresentation
