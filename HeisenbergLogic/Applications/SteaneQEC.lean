/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SteaneQEC.XY6

/-! # All eight source measured Steane QEC cases

Each imported theorem proves its actual complete shared-encoder, error, syndrome extraction
and classical-correction program. Serial certificate imports keep cold builds within the
memory required by a single closed kernel reduction.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.SteaneQEC

open Measurement Stabilizer Automation

/-- All eight published logical-basis/error cases have actual closed certificates. -/
theorem source_cases_checked : cases.all (fun (b, e) => certificate b e) = true := by
  simp only [cases, List.all_cons, List.all_nil, z_id_checked, z_z0_checked, z_x1_checked, z_y2_checked, x_z3_checked, x_x4_checked, x_y5_checked, x_y6_checked, Bool.and_true]

end HeisenbergLogic.Applications.SteaneQEC
