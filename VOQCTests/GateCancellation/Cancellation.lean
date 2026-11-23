/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC

/-! # Executable gate cancellation and semantic regressions -/

@[expose] public section

namespace VOQCTests

open SQIR

/-- The matching H pair is separated by a genuine operation on another qubit. -/
def separated : Circuit 3 := [.h 0, .x 1, .h 0, .z 2]

theorem separated_result : VOQC.cancel separated = [.x 1, .z 2] := by decide

/-- Cancelling X exposes an outer pair of H gates on the same operand. -/
def cascading : Circuit 1 := [.h 0, .x 0, .x 0, .h 0]

theorem cascading_result : VOQC.cancel cascading = [] := by decide

/-- Repeated operations on three different wires may cross one another. -/
def interleaved : Circuit 3 := [.h 0, .x 1, .z 2, .h 0, .x 1, .z 2]

theorem interleaved_result : VOQC.cancel interleaved = [] := by decide

/-- Both CNOT operands must be disjoint from every skipped gate. -/
def cnotSeparated : Circuit 4 :=
  [.cx 0 1 (by decide), .h 2, .z 3, .cx 0 1 (by decide)]

theorem cnotSeparated_result : VOQC.cancel cnotSeparated = [.h 2, .z 3] := by decide

/-- An overlapping X blocks cancellation of the two H gates. -/
def blocked : Circuit 1 := [.h 0, .x 0, .h 0]

theorem blocked_result : VOQC.cancel blocked = blocked := by decide

/-- An X on the CNOT control cannot be skipped by this conservative pass. -/
def blockedCnot : Circuit 2 := [.cx 0 1 (by decide), .x 0, .cx 0 1 (by decide)]

theorem blockedCnot_result : VOQC.cancel blockedCnot = blockedCnot := by decide

/-- Reversing control/target does not form an equal CNOT pair. -/
def oppositeCnot : Circuit 2 := [.cx 0 1 (by decide), .cx 1 0 (by decide)]

theorem oppositeCnot_result : VOQC.cancel oppositeCnot = oppositeCnot := by decide

/-- A twelve-gate fixture exercises repeated nonadjacent unary and binary cancellations. -/
def combined : Circuit 4 :=
  [.h 0, .x 1, .z 2, .h 0, .x 1, .z 2,
    .cx 0 1 (by decide), .h 2, .z 3, .cx 0 1 (by decide), .h 2, .z 3]

theorem combined_result : VOQC.cancel combined = [] := by decide

theorem combined_count : combined.length = 12 := rfl

/-- The actual unoptimized network is the identity on every complex amplitude. -/
theorem combined_matrix : combined.matrix = 1 := by
  rw [← VOQC.cancel_matrix combined, combined_result]
  rfl

/-- The smaller output has the exact matrix of the original four-gate network. -/
theorem separated_matrix : separated.matrix = Circuit.matrix ([.x 1, .z 2] : Circuit 3) := by
  rw [← VOQC.cancel_matrix separated, separated_result]

/-- The external API checks operand bounds before running the proved pass. -/
theorem raw_separated :
    VOQC.cancelRaw 3 [.h 0, .x 1, .h 0, .z 2] = some [.x 1, .z 2] := by decide

/-- Even a cancellable-looking malformed pair is rejected rather than erased. -/
theorem raw_out_of_range : VOQC.cancelRaw 1 [.h 7, .h 7] = none := by decide

theorem raw_aliased_cnot : VOQC.cancelRaw 2 [.cx 0 0, .cx 0 0] = none := by decide

/-- Empty input at register width zero needs no artificial operand. -/
theorem empty_zero : VOQC.cancel ([] : Circuit 0) = [] := rfl

end VOQCTests
