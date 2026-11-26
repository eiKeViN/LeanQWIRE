/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Clifford
public meta import HeisenbergLogic.Automation.Clifford
public meta import HeisenbergLogic.Symbolic.Propagation
public meta import HeisenbergLogic.Stabilizer.Row
public meta import HeisenbergLogic.Pauli.Product

/-! # Direct Clifford row propagation checks

Exact kernel cases retain signs and phases. The runtime cross-check independently exercises
both the direct finite-phase implementation and the existing additive coefficient transformer.
-/

@[expose] public section

namespace HeisenbergLogicTests.Clifford

open HeisenbergLogic HeisenbergLogic.Stabilizer HeisenbergLogic.Automation

theorem h_y_sign :
    (Clifford.forward [SQIR.Gate.h (0 : Fin 1)] ⟨0, ![.y]⟩).map PhasedPauli.code =
      some (2, [.y]) := by decide +kernel

theorem s_squared_x_sign :
    (Clifford.forward [SQIR.Gate.S (0 : Fin 1), SQIR.Gate.S 0] ⟨0, ![.x]⟩).map
      PhasedPauli.code = some (2, [.x]) := by decide +kernel

theorem imaginary_phase_retained :
    (Clifford.forward [SQIR.Gate.h (0 : Fin 1)] ⟨1, ![.y]⟩).map PhasedPauli.code =
      some (3, [.y]) := by decide +kernel

theorem cnot_yy_sign :
    (Clifford.forward [SQIR.Gate.cx (0 : Fin 2) 1 (by decide)] ⟨0, ![.y, .y]⟩).map
      PhasedPauli.code = some (2, [.x, .z]) := by decide +kernel

theorem t_rejected :
    Clifford.forward [SQIR.Gate.T (0 : Fin 1)] (PhasedPauli.atom 0 .x) = none := by
  decide +kernel

theorem unsupported_empty_rows_rejected :
    Clifford.forwardRows [SQIR.Gate.T (0 : Fin 1)] [] = none := by decide +kernel

def allWords : List (PauliString 2) :=
  [Pauli.i, .x, .y, .z].flatMap fun p => [Pauli.i, .x, .y, .z].map fun q => ![p, q]

def allRows : List (PhasedPauli 2) :=
  (List.finRange 4).flatMap fun phase => allWords.map fun word => ⟨phase, word⟩

def gates : List (SQIR.Gate 2) :=
  [.h 0, .h 1, .x 0, .x 1, .z 0, .z 1, .phase 0 0, .phase 1 0,
    .phase (1 / 2) 0, .cx 0 1 (by decide), .cx 1 0 (by decide)]

def agreesWithAdditive : Bool :=
  gates.all fun g => allRows.all fun row =>
    let additive := (Symbolic.forward [g] row.toAssertion).bind PhasedPauli.ofAssertion?
    let direct := Clifford.forward [g] row
    decide (additive.map PhasedPauli.code = direct.map PhasedPauli.code)

/-- info: true -/
#guard_msgs in
#eval agreesWithAdditive

/-- info: 704 -/
#guard_msgs in
#eval gates.length * allRows.length

end HeisenbergLogicTests.Clifford
