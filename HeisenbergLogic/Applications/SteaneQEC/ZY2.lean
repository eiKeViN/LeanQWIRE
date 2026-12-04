/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SteaneQEC.ZX1

/-! # A closed source Steane feedback certificate

The certificate leaves import their predecessor to bound cold-build memory by one kernel
reduction at a time. The checked Boolean is the actual complete measured program.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.SteaneQEC

open Measurement Stabilizer Automation

-- Avoid overlapping the exact computation with subsequent declaration elaboration.
set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Kernel-checked whole-program certificate: Logical Z input, with the source Y realization at data wire 2. -/
theorem z_y2_checked : certificate false (yError 2) = true := by
  exact (certificate_eq_afterEncoding _ _).trans (by decide +kernel)

/-- Logical Z input, with the source Y realization at data wire 2. Every retained measurement branch satisfies the recovered code assertions. -/
theorem z_y2 :
    MTriple (program (yError 2)) (denote (precondition false))
      (denote [⟨.truth, target false⟩]) :=
  Automation.finalize_sound z_y2_checked

end HeisenbergLogic.Applications.SteaneQEC
