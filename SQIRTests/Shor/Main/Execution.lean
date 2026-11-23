/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Main.Execution
public meta import SQIR.Shor.Main.Execution

/-! # Untrusted runner receipts feed checked executable factor extraction -/
namespace SQIRTests.ShorExecution
open SQIR.Shor SQIR.Shor.Execution

/- Neither malformed bases nor truncated/wrapped measurements are silently accepted. -/
#guard process 15 8 ⟨0,64⟩ == none
#guard process 15 8 ⟨15,64⟩ == none
#guard process 15 8 ⟨2,256⟩ == none
#guard process 15 8 ⟨2,64⟩ == some 3
#guard process 21 8 ⟨2,43⟩ == some 7
#guard process 15 8 ⟨3,7⟩ == some 3
#guard runMeasured 15 8 [⟨0,64⟩,⟨2,128⟩,⟨2,64⟩,⟨5,7⟩] == some 3
#guard runMeasured 15 8 [⟨0,64⟩,⟨2,128⟩] == none

example {N m d : Nat} (receipts : List Measurement)
    (h : runMeasured N m receipts = some d) : ProperFactor N d :=
  runMeasured_sound receipts h

end SQIRTests.ShorExecution
