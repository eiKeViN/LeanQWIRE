/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RemoveZRotationBeforeMeasure.Basic

/-! # Actual phase-removal output and interference barriers -/

@[expose] public section
namespace VOQCTests.RemoveZRotationBeforeMeasure
open SQIR VOQC

def gapped : ComList 3 :=
  .uc [.x 2,.phase (3/7) 0,.cx 1 2 (by decide)]
    (.measure 0 (.uc [.x 0] .nil) (.uc [.h 1] .nil) .nil)

theorem gapped_output : removeZBeforeMeasure gapped =
    .uc [.x 2,.cx 1 2 (by decide)]
      (.measure 0 (.uc [.x 0] .nil) (.uc [.h 1] .nil) .nil) := by decide +kernel

theorem gapped_channel : (removeZBeforeMeasure gapped).denote = gapped.denote :=
  removeZBeforeMeasure_channel gapped

def nested : ComList 3 := .uc [.phase (-5/4) 0]
  (.measure 1 (.uc [.h 2] .nil) (.uc [.x 2] .nil) (.measure 0 .nil .nil .nil))

theorem nested_output : removeZBeforeMeasure nested = .uc []
    (.measure 1 (.uc [.h 2] .nil) (.uc [.x 2] .nil) (.measure 0 .nil .nil .nil)) := by
  decide +kernel

def blocked : ComList 1 := .uc [.phase (1/2) 0,.h 0] (.measure 0 .nil .nil .nil)

theorem h_blocks_phase_removal : removeZBeforeMeasure blocked = blocked := by decide +kernel

theorem other_measurement_is_insufficient :
    removeZBeforeMeasure (.uc [.phase (1/2) (0 : Fin 2)] (.measure 1 .nil .nil .nil)) =
      .uc [.phase (1/2) 0] (.measure 1 .nil .nil .nil) := by decide +kernel

theorem at_most_one_phase_per_block :
    removeZBeforeMeasure (.uc [.phase (1/2) (0 : Fin 1),.phase (1/4) 0]
      (.measure 0 .nil .nil .nil)) =
      .uc [.phase (1/2) 0,.phase (1/4) 0] (.measure 0 .nil .nil .nil) := by decide +kernel

theorem separate_blocks_remove_recursively :
    removeZBeforeMeasure (.measure (0 : Fin 2)
      (.uc [.z 1] (.measure 1 .nil .nil .nil))
      (.uc [.phase (-1/3) 1] (.measure 1 .nil .nil .nil)) .nil) =
      .measure 0 (.uc [] (.measure 1 .nil .nil .nil))
        (.uc [] (.measure 1 .nil .nil .nil)) .nil := by decide +kernel

/-- No measurement means that a relative phase on an unmeasured qubit must remain. -/
theorem unmeasured_phase_retained :
    removeZBeforeMeasure (.uc [.phase (1/2) (0 : Fin 1)] .nil) =
      .uc [.phase (1/2) 0] .nil := by decide +kernel

end VOQCTests.RemoveZRotationBeforeMeasure
