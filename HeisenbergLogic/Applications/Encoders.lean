/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Basic
public import HeisenbergLogic.Applications.EncodingCircuits
public import SQIR.Examples.NineQubitCode.Basic
public import Mathlib.Data.Fin.Embedding

/-! # Shor and Steane encoder assertion clients

The Shor circuit is a flat named-gate view of the existing SQIR nine-qubit encoder, with an
exact matrix bridge. Steane uses the source's actual bounded H/CNOT instruction sequence;
an embedding places its data wires in a larger register without changing spectators.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications

open SQIR Stabilizer

/-- The named H/CNOT list obtained by flattening the existing three-block SQIR encoder. -/
def shor9Encoder : Circuit 9 :=
  SQIR.Examples.NineQubitCode.outerEncode ++
  [.h 0, .cx 0 1 (by decide), .cx 0 2 (by decide),
   .h 3, .cx 3 4 (by decide), .cx 3 5 (by decide),
   .h 6, .cx 6 7 (by decide), .cx 6 8 (by decide)]

/-- This client runs the same exact amplitude operator as the established SQIR encoder. -/
theorem shor9Encoder_matrix :
    shor9Encoder.matrix = SQIR.Examples.NineQubitCode.encode.matrix := by
  have hc : shor9Encoder.toNative = SQIR.Examples.NineQubitCode.encode.lower := by
    simp only [SQIR.Examples.NineQubitCode.encode,
      SQIR.Examples.NineQubitCode.tripleProgram, UnitaryProgram.lower,
      Circuit.toProgram, NativeCircuit.lower_toProgram]
    rfl
  rw [← Circuit.matrix_toNative, hc, UnitaryProgram.lower_correct]

/-- Explicit Shor output generators, with the logical input distinguished at row zero. -/
def shor9Rows (xInput : Bool) : List (PhasedPauli 9) :=
  [⟨0, if xInput then ![.z,.i,.i,.z,.i,.i,.z,.i,.i]
      else ![.x,.x,.x,.i,.i,.i,.i,.i,.i]⟩,
   ⟨0, ![.z,.z,.i,.i,.i,.i,.i,.i,.i]⟩,
   ⟨0, ![.z,.i,.z,.i,.i,.i,.i,.i,.i]⟩,
   ⟨0, ![.x,.x,.x,.x,.x,.x,.i,.i,.i]⟩,
   ⟨0, ![.i,.i,.i,.z,.z,.i,.i,.i,.i]⟩,
   ⟨0, ![.i,.i,.i,.z,.i,.z,.i,.i,.i]⟩,
   ⟨0, ![.x,.x,.x,.i,.i,.i,.x,.x,.x]⟩,
   ⟨0, ![.i,.i,.i,.i,.i,.i,.z,.z,.i]⟩,
   ⟨0, ![.i,.i,.i,.i,.i,.i,.z,.i,.z]⟩]

/-- Explicit Steane output generators in source input-generator order. -/
def steane7Rows (xInput : Bool) : List (PhasedPauli 7) :=
  [⟨0, if xInput then ![.x,.x,.x,.i,.i,.i,.i] else ![.z,.i,.i,.i,.i,.z,.z]⟩,
   ⟨0, ![.z,.z,.i,.i,.z,.z,.i]⟩,
   ⟨0, ![.z,.i,.z,.i,.z,.i,.z]⟩,
   ⟨0, ![.i,.i,.i,.z,.z,.z,.z]⟩,
   ⟨0, ![.i,.x,.x,.x,.x,.i,.i]⟩,
   ⟨0, ![.x,.i,.x,.x,.i,.x,.i]⟩,
   ⟨0, ![.x,.x,.i,.x,.i,.i,.x]⟩]

/-- Both computational/logical-X source encoder checks run the actual symbolic transformer. -/
theorem shor9_computed : ∀ b : Bool,
    Automation.forwardRows shor9Encoder (initialRows 9 b) = some (shor9Rows b) := by
  intro b
  apply forwardRows_eq_of_forall₂
  cases b <;> (repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil)
  all_goals rw [forward_eq_reference]; decide +kernel

/-- Both source Steane encoder initializations have exact computed output generators. -/
theorem steane7_computed : ∀ b : Bool,
    Automation.forwardRows steane7Encoder (initialRows 7 b) = some (steane7Rows b) := by
  intro b
  apply forwardRows_eq_of_forall₂
  cases b <;> (repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil)
  all_goals rw [forward_eq_reference]; decide +kernel

/-- The Shor client establishes every displayed output constraint for all satisfying inputs. -/
theorem shor9_triple (b : Bool) :
    TripleAll shor9Encoder ((initialRows 9 b).map PhasedPauli.matrix)
      ((shor9Rows b).map PhasedPauli.matrix) := Automation.forwardRows_sound (shor9_computed b)

/-- The Steane client likewise proves the complete simultaneous source postcondition. -/
theorem steane7_triple (b : Bool) :
    TripleAll steane7Encoder ((initialRows 7 b).map PhasedPauli.matrix)
      ((steane7Rows b).map PhasedPauli.matrix) := Automation.forwardRows_sound (steane7_computed b)

end HeisenbergLogic.Applications
