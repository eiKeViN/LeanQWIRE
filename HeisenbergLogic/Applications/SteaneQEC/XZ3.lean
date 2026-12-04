/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SteaneQEC.ZY2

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

/-- Kernel-checked whole-program certificate: Logical X input, with the source Z error at data wire 3. -/
theorem x_z3_checked : certificate true ([.z 3]) = true := by
  exact (certificate_eq_afterEncoding _ _).trans (by decide +kernel)

/-- Logical X input, with the source Z error at data wire 3. Every retained measurement branch satisfies the recovered code assertions. -/
theorem x_z3 :
    MTriple (program ([.z 3])) (denote (precondition true))
      (denote [⟨.truth, target true⟩]) :=
  Automation.finalize_sound x_z3_checked

end HeisenbergLogic.Applications.SteaneQEC
