/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.PropagateClassical.Basic

/-! # Classical propagation: nested branches, reset continuation and complex coherences -/

@[expose] public section
namespace VOQCTests.PropagateClassical
open SQIR VOQC VOQC.Classical

example : unitary (0 : Fin 3) false [.cx 0 1 (by decide)] = ([],some false) := by decide
example : unitary (0 : Fin 3) true [.cx 0 1 (by decide)] = ([.x 1],some true) := by decide
example : unitary (0 : Fin 3) false [.phase (-1/4) 0,.x 0,.cx 0 2 (by decide)] =
    ([.phase (-1/4) 0,.x 0,.x 2],some true) := rfl
example : unitary (0 : Fin 3) false [.h 0,.cx 0 1 (by decide)] =
    ([.h 0,.cx 0 1 (by decide)],none) := by decide
example : unitary (1 : Fin 3) false [.cx 0 1 (by decide),.cx 1 2 (by decide)] =
    ([.cx 0 1 (by decide),.cx 1 2 (by decide)],none) := by decide

/-- Remeasuring the known bit removes the unreachable branch, including nested measurements. -/
example : through (0 : Fin 3) false
    (.measure 0 (.uc [.h 1] .nil) (.uc [.x 2] .nil) .nil) =
    (.uc [.x 2] .nil,some false) := by decide

/-- Another measured bit can preserve a common output value and enable the continuation. -/
example : through (0 : Fin 3) false
    (.measure 1 (.uc [.x 0] .nil) (.uc [.x 0] .nil) (.uc [.cx 0 2 (by decide)] .nil)) =
    (.measure 1 (.uc [.x 0] .nil) (.uc [.x 0] .nil) (.uc [.x 2] .nil),some true) := by decide

/-- Disagreement between branch outputs prevents an unsound unconditional CNOT rewrite. -/
example : through (0 : Fin 3) false
    (.measure 1 (.uc [.x 0] .nil) .nil (.uc [.cx 0 2 (by decide)] .nil)) =
    (.measure 1 (.uc [.x 0] .nil) .nil (.uc [.cx 0 2 (by decide)] .nil),none) := by decide

/-- Source example 1: a measured control reduces CNOT independently in both branches. -/
def source1 : ComList 3 := .uc [.x 1]
  (.measure 1 (.uc [.h 2,.cx 1 0 (by decide)] .nil)
    (.uc [.cx 1 2 (by decide)] .nil) .nil)
example : (track source1).canonicalize = .uc [.x 1]
    (.measure 1 (.uc [.h 2,.x 0] .nil) .nil .nil) := by decide

/-- Source reset/reset example: both first-measurement branches return classical zero. -/
def source2 : ComList 3 :=
  .measure 0 (.uc [.x 0] .nil) .nil (.measure 0 (.uc [.x 0] .nil) .nil .nil)
example : (track source2).canonicalize = .measure 0 (.uc [.x 0] .nil) .nil .nil := by decide

/-- Reset followed by a known-zero controlled gate, then H which loses knowledge. -/
def source3 : ComList 3 := .measure 0 (.uc [.x 0] .nil) .nil
  (.uc [.h 1,.cx 0 1 (by decide)] (.uc [.h 0]
    (.measure 0 (.uc [.x 0] .nil) .nil .nil)))
example : (track source3).canonicalize = .measure 0 (.uc [.x 0] .nil) .nil
    (.uc [.h 1,.h 0] (.measure 0 (.uc [.x 0] .nil) .nil .nil)) := by decide

/-- Both branches establish classical one, making the subsequent reset-to-one redundant. -/
def source4 : ComList 3 := .measure 1
  (.uc [.x 2,.z 1,.cx 2 0 (by decide)] .nil)
  (.uc [.h 0,.x 1,.cx 1 2 (by decide)] .nil)
  (.measure 1 .nil (.uc [.x 1] .nil) .nil)
example : (track source4).canonicalize = .measure 1
    (.uc [.x 2,.z 1,.cx 2 0 (by decide)] .nil)
    (.uc [.h 0,.x 1,.x 2] .nil) .nil := by decide

/-- Source nested-measurement example, retaining the negative branch phase exactly. -/
def source5 : ComList 3 := .measure 0
  (.measure 0 (.uc [.phase (1/4) 0] .nil) (.uc [.phase (-1/4) 0] .nil) .nil)
  (.measure 0 (.uc [.phase (1/2) 0] .nil) (.uc [.phase (-1/2) 0] .nil) .nil) .nil
example : (track source5).canonicalize = .measure 0 (.uc [.phase (1/4) 0] .nil)
    (.uc [.phase (-1/2) 0] .nil) .nil := rfl

/-- No measurement means no premise from which to remove an arbitrary coherent CNOT. -/
example : track (.uc [.cx 0 1 (by decide)] .nil : ComList 3) =
    .uc [.cx 0 1 (by decide)] .nil := by decide

/-- An explicitly non-Hermitian imaginary spectator coherence lies inside the q=0 subspace. -/
def imaginarySpectator : Matrix (Register 3) (Register 3) ℂ := fun x y =>
  if x 0 = false ∧ y 0 = false ∧ x 1 = false ∧ y 1 = true then Complex.I else 0

example : Measurement.branch (0 : Fin 3) false imaginarySpectator = imaginarySpectator := by
  ext x y
  simp only [Measurement.branch_apply,imaginarySpectator]
  split_ifs <;> simp_all

example (p : ComList 3) : (track p).denote imaginarySpectator = p.denote imaginarySpectator :=
  track_apply p imaginarySpectator

/-- The restricted one-bit API applies equally to imaginary, unnormalized matrices. -/
example (p : ComList 3) :
    (through 0 false p).1.denote imaginarySpectator = p.denote imaginarySpectator := by
  have he := congrArg (fun E => E imaginarySpectator) (through_correct 0 false p)
  have hp : Measurement.branch (0 : Fin 3) false imaginarySpectator = imaginarySpectator := by
    ext x y
    simp only [Measurement.branch_apply,imaginarySpectator]
    split_ifs <;> simp_all
  simpa only [LinearMap.comp_apply,hp] using he

#print axioms VOQC.Classical.unitary_correct
#print axioms VOQC.Classical.through_correct
#print axioms VOQC.Classical.through_known
#print axioms VOQC.Classical.track_correct

end VOQCTests.PropagateClassical
