/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import HeisenbergLogic.Automation.Checkpoints

/-! # Exact execution checkpoints retain complete branch data and zero witnesses -/

namespace HeisenbergLogic.Tests.Checkpoints

open HeisenbergLogic HeisenbergLogic.Automation HeisenbergLogic.Measurement
open HeisenbergLogic.Stabilizer

example {n : Nat} (p q : Program n) (b : GeneratorBranch n)
    (mid : List (GeneratorBranch n)) (hp : forwardBranch p b = some mid) :
    forward (.seq p q) [b] = (forward q mid).map (fun out => merge (out ++ [])) :=
  forward_singleton_seq_of_prefix hp

/-- The finite checkpoint contains the literal classical predicate. -/
example : branchCode (⟨.truth, []⟩ : GeneratorBranch 1) ≠
    branchCode (⟨.falsity, []⟩ : GeneratorBranch 1) := by
  decide

example : branchCodes ([⟨.truth, []⟩, ⟨.falsity, []⟩] : List (GeneratorBranch 1)) ≠
    branchCodes ([⟨.falsity, []⟩, ⟨.truth, []⟩] : List (GeneratorBranch 1)) := by decide

example : branchCodes ([deadBranch, deadBranch] : List (GeneratorBranch 1)) ≠
    branchCodes ([deadBranch] : List (GeneratorBranch 1)) := by decide

/-- A code checkpoint lifts to exact data equality, without choosing an interpretation. -/
example {n : Nat} (actual : Option (List (GeneratorBranch n)))
    (expected : List (GeneratorBranch n))
    (h : actual.map branchCodes = some (branchCodes expected)) : actual = some expected :=
  eq_some_of_branchCodes h

/-- The checkpoint distinguishes row order and the finite scalar phase. -/
example : branchCode (⟨.truth, [PhasedPauli.atom 0 .x, PhasedPauli.atom 0 .z]⟩ :
    GeneratorBranch 1) ≠ branchCode
      (⟨.truth, [PhasedPauli.atom 0 .z, PhasedPauli.atom 0 .x]⟩ : GeneratorBranch 1) := by
  decide

example : branchCode (⟨.truth, [⟨0, fun _ => .x⟩]⟩ : GeneratorBranch 1) ≠
    branchCode (⟨.truth, [⟨2, fun _ => .x⟩]⟩ : GeneratorBranch 1) := by decide

end HeisenbergLogic.Tests.Checkpoints
