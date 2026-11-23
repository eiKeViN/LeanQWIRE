/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Teleport
public import SQIR.Syntax.Frontend

/-! # SQIR measured teleportation regressions -/
@[expose] public section
namespace SQIRTests.Teleport
open SQIR SQIR.Examples.Teleport

/-- Actual H/CX primitives realize the coherent correction stage. -/
theorem correction_order : correction.erase = [.cx 1 2, .h 2, .cx 0 2, .h 2] := by decide

/-- Arbitrary complex coherences are transported by the measured and reset program. -/
example (ρ : Matrix Bool Bool ℂ) : program.denote (MatrixMap.conj inputEmbedding ρ) =
    MatrixMap.conj outputEmbedding ρ := density_correct ρ

/-- Different measurement histories remain separate despite their identical final vector. -/
example : program.outcomes (input (fun b => if b then Complex.I else 1)) =
    List.replicate 4 (correctedState (fun b => if b then Complex.I else 1) false false) := by
  apply outcomes_correct
  intro h
  have hh := congrFun h false
  norm_num at hh

/-- A normalized computational input still has four equiprobable Bell outcomes. -/
example (q a : Bool) : branchProbability (fun b => if b then 0 else 1) q a = 1/4 := by
  apply normalized_branch_probability
  norm_num

end SQIRTests.Teleport
