/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.NonUnitaryListRepresentation
public import VOQC.GateCancellation.FullCancellation

/-! # Actual nested lists, canonicalization and first-measurement guards -/

@[expose] public section
namespace VOQCTests.NonUnitary
open SQIR VOQC

def nested : ComList 3 := .uc [] (.uc [.x 2] (.uc [.h 1]
  (.measure 0 (.uc [] (.uc [.x 0] .nil)) .nil (.uc [] .nil))))

theorem canonical_word : ComList.canonicalize nested =
    .uc [.x 2,.h 1] (.measure 0 (.uc [.x 0] .nil) .nil .nil) := by decide +kernel

theorem canonical_channel : (ComList.canonicalize nested).denote = nested.denote :=
  ComList.canonicalize_denote nested

theorem source_operation_count : nested.countOps = 7 := by decide +kernel

def skipped_other_measurement : ComList 3 :=
  .uc [.h 2] (.measure 1 (.uc [.x 2] .nil) .nil (.measure 0 .nil .nil .nil))

theorem next_skips_independent_branches :
    (ComList.nextMeasurement 0 skipped_other_measurement).isSome = true := by decide +kernel

theorem nested_branch_is_a_blocker :
    (ComList.nextMeasurement 0
      (.measure (1 : Fin 3) (.uc [.x 0] .nil) .nil (.measure 0 .nil .nil .nil))).isSome = false := by
  decide +kernel

theorem controlled_use_is_a_blocker :
    (ComList.nextMeasurement 0
      (.uc [.cx (0 : Fin 3) 2 (by decide)] (.measure 0 .nil .nil .nil))).isSome = false := by
  decide +kernel

/-- A real optimizer, applied to every block, preserves the complete measured program channel. -/
theorem optimized_blocks_channel (p : ComList 3) :
    (p.mapBlocks VOQC.cancelGates).denote = p.denote := by
  apply NUList.eval_mapBlocks
  intro c
  simp only [ComList.block_channel,VOQC.cancelGates_channel]

end VOQCTests.NonUnitary
