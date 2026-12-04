/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SteaneQEC.XZ3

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

/-- Kernel-checked whole-program certificate: Logical X input, with the source X error at data wire 4. -/
theorem x_x4_checked : certificate true ([.x 4]) = true := by
  exact (certificate_eq_afterEncoding _ _).trans (by decide +kernel)

/-- Logical X input, with the source X error at data wire 4. Every retained measurement branch satisfies the recovered code assertions. -/
theorem x_x4 :
    MTriple (program ([.x 4])) (denote (precondition true))
      (denote [⟨.truth, target true⟩]) :=
  Automation.finalize_sound x_x4_checked

end HeisenbergLogic.Applications.SteaneQEC
