/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Encoders
public import HeisenbergLogic.Automation.Check

/-! # Conventional encoded logical-generator specifications

The explicitly propagated encoder rows are checked against the source's conventional stabilizer
generators and logical X/Z rows. The exact generator implication, combined with the encoder
theorems, yields closed whole-input encoding specifications for actual SQIR circuits.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications

open Stabilizer

/-- Eight Shor code generators followed by the selected encoded logical generator. -/
def shor9CodeRows (xInput : Bool) : List (PhasedPauli 9) :=
  [⟨0, ![.z,.z,.i,.i,.i,.i,.i,.i,.i]⟩,
   ⟨0, ![.i,.z,.z,.i,.i,.i,.i,.i,.i]⟩,
   ⟨0, ![.i,.i,.i,.z,.z,.i,.i,.i,.i]⟩,
   ⟨0, ![.i,.i,.i,.i,.z,.z,.i,.i,.i]⟩,
   ⟨0, ![.i,.i,.i,.i,.i,.i,.z,.z,.i]⟩,
   ⟨0, ![.i,.i,.i,.i,.i,.i,.i,.z,.z]⟩,
   ⟨0, ![.x,.x,.x,.x,.x,.x,.i,.i,.i]⟩,
   ⟨0, ![.i,.i,.i,.x,.x,.x,.x,.x,.x]⟩,
   ⟨0, fun _ => if xInput then .z else .x⟩]

/-- Six Steane code generators followed by the selected encoded logical generator. -/
def steane7CodeRows (xInput : Bool) : List (PhasedPauli 7) :=
  [⟨0, ![.i,.i,.i,.x,.x,.x,.x]⟩,
   ⟨0, ![.i,.x,.x,.i,.i,.x,.x]⟩,
   ⟨0, ![.x,.i,.x,.i,.x,.i,.x]⟩,
   ⟨0, ![.i,.i,.i,.z,.z,.z,.z]⟩,
   ⟨0, ![.i,.z,.z,.i,.i,.z,.z]⟩,
   ⟨0, ![.z,.i,.z,.i,.z,.i,.z]⟩,
   ⟨0, fun _ => if xInput then .x else .z⟩]

/-- The computed Shor rows imply the conventional source code specification. -/
theorem shor9_code_checked : ∀ b : Bool,
    Automation.quantumCheck (shor9Rows b) (shor9CodeRows b) = true := by
  intro b
  cases b <;> decide +kernel

/-- The computed Steane rows imply the conventional source code specification. -/
theorem steane7_code_checked : ∀ b : Bool,
    Automation.quantumCheck (steane7Rows b) (steane7CodeRows b) = true := by
  intro b
  cases b <;> decide +kernel

/-- Conventional Shor generators also recover every explicitly propagated source row. -/
theorem shor9_code_reverse_checked : ∀ b : Bool,
    Automation.quantumCheck (shor9CodeRows b) (shor9Rows b) = true := by
  intro b
  cases b <;> decide +kernel

/-- The corresponding converse generator check for Steane's conventional representation. -/
theorem steane7_code_reverse_checked : ∀ b : Bool,
    Automation.quantumCheck (steane7CodeRows b) (steane7Rows b) = true := by
  intro b
  cases b <;> decide +kernel

/-- The two Shor representations have exactly the same simultaneous fixed-point meaning. -/
theorem shor9_code_equiv (b : Bool) (ψ : SQIR.Register 9 → ℂ) :
    SatisfiesAll ((shor9Rows b).map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((shor9CodeRows b).map PhasedPauli.matrix) ψ :=
  ⟨Automation.quantumCheck_sound (shor9_code_checked b) ψ,
    Automation.quantumCheck_sound (shor9_code_reverse_checked b) ψ⟩

/-- The two Steane representations likewise preserve every satisfying vector. -/
theorem steane7_code_equiv (b : Bool) (ψ : SQIR.Register 7 → ℂ) :
    SatisfiesAll ((steane7Rows b).map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((steane7CodeRows b).map PhasedPauli.matrix) ψ :=
  ⟨Automation.quantumCheck_sound (steane7_code_checked b) ψ,
    Automation.quantumCheck_sound (steane7_code_reverse_checked b) ψ⟩

theorem shor9_code_triple (b : Bool) :
    TripleAll shor9Encoder ((initialRows 9 b).map PhasedPauli.matrix)
      ((shor9CodeRows b).map PhasedPauli.matrix) := by
  intro ψ hψ
  exact Automation.quantumCheck_sound (shor9_code_checked b) _ (shor9_triple b ψ hψ)

theorem steane7_code_triple (b : Bool) :
    TripleAll steane7Encoder ((initialRows 7 b).map PhasedPauli.matrix)
      ((steane7CodeRows b).map PhasedPauli.matrix) := by
  intro ψ hψ
  exact Automation.quantumCheck_sound (steane7_code_checked b) _ (steane7_triple b ψ hψ)

end HeisenbergLogic.Applications
