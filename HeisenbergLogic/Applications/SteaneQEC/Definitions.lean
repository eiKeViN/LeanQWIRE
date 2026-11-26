/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Check
public import HeisenbergLogic.Applications.EncodingCircuits

/-! # Source Steane syndrome extraction and classical correction

The eight source cases use seven data wires and a resettable eighth ancilla. Six stored
syndrome signs select the actual X/Z correction circuits. The selected Y error uses the
source's S;X;Z;S realization, retaining its actual circuit rather than a phase-quotiented gate.
The claims concern the source's explicit logical-basis/error cases.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.SteaneQEC

open Measurement Stabilizer Automation

/-- Sequentially execute every listed measured program. -/
def sequence : List (Program 8) → Program 8
  | [] => .unitary []
  | p :: ps => .seq p (sequence ps)

/-- Extract one syndrome into its classical destination, then reset the ancilla. -/
def extract (c : SQIR.Circuit 8) (destination : Nat) : Program 8 :=
  sequence [.unitary c, .measure 7 destination,
    .ite (.reg destination true) [] [.x 7]]

/-- All six source stabilizer-syndrome circuits, with one reused ancilla. -/
def syndromeBlocks : List (Program 8) := [
  extract [.cx 0 7 (by decide), .cx 2 7 (by decide),
    .cx 4 7 (by decide), .cx 6 7 (by decide)] 0,
  extract [.cx 1 7 (by decide), .cx 2 7 (by decide),
    .cx 5 7 (by decide), .cx 6 7 (by decide)] 1,
  extract [.cx 3 7 (by decide), .cx 4 7 (by decide),
    .cx 5 7 (by decide), .cx 6 7 (by decide)] 2,
  extract [.h 7, .cx 7 0 (by decide), .cx 7 2 (by decide),
    .cx 7 4 (by decide), .cx 7 6 (by decide), .h 7] 3,
  extract [.h 7, .cx 7 1 (by decide), .cx 7 2 (by decide),
    .cx 7 5 (by decide), .cx 7 6 (by decide), .h 7] 4,
  extract [.h 7, .cx 7 3 (by decide), .cx 7 4 (by decide),
    .cx 7 5 (by decide), .cx 7 6 (by decide), .h 7] 5]

/-- Sequential execution of the six source extraction blocks. -/
def syndromes : Program 8 := sequence syndromeBlocks

/-- Classical source signs encode the complement of the three-bit error position. -/
def syndromeCondition (offset : Nat) (q : Fin 7) : ClassicalPred :=
  .conj (.reg (offset + 2) (!(q.val + 1).testBit 2))
    (.conj (.reg (offset + 1) (!(q.val + 1).testBit 1))
      (.reg offset (!(q.val + 1).testBit 0)))

/-- Apply X or Z on the unique data coordinate indicated by the three syndrome bits. -/
def correction (offset : Nat) (z : Bool) : Program 8 :=
  sequence (List.ofFn fun q : Fin 7 =>
    .ite (syndromeCondition offset q)
      (if z then [.z (Fin.castAdd 1 q)] else [.x (Fin.castAdd 1 q)]) [])

/-- Error, six extraction blocks and two classical correction groups. -/
def recoveryBlocks (error : SQIR.Circuit 8) : List (Program 8) :=
  .unitary error :: syndromeBlocks ++ [correction 0 false, correction 3 true]

/-- Source encoder, chosen Pauli error, extraction and classical correction. -/
def program (error : SQIR.Circuit 8) : Program 8 :=
  .seq (.unitary (steaneEncoder (Fin.castAddEmb 1))) (sequence (recoveryBlocks error))

/-- The eight input constraints: one logical-basis coordinate and seven zero ancillas. -/
def initial (logicalX : Bool) : List (PhasedPauli 8) :=
  List.ofFn fun q : Fin 8 => PhasedPauli.atom q (if logicalX && decide (q = 0) then .x else .z)

/-- The six Steane stabilizers, chosen logical observable and reset ancilla. -/
def target (logicalX : Bool) : List (PhasedPauli 8) := [
  ⟨0, ![.i, .i, .i, .x, .x, .x, .x, .i]⟩,
  ⟨0, ![.i, .x, .x, .i, .i, .x, .x, .i]⟩,
  ⟨0, ![.x, .i, .x, .i, .x, .i, .x, .i]⟩,
  ⟨0, ![.i, .i, .i, .z, .z, .z, .z, .i]⟩,
  ⟨0, ![.i, .z, .z, .i, .i, .z, .z, .i]⟩,
  ⟨0, ![.z, .i, .z, .i, .z, .i, .z, .i]⟩,
  ⟨0, fun q => if q = 7 then .i else if logicalX then .x else .z⟩,
  PhasedPauli.atom 7 .z]

/-- Source Y realization; its exact global phase is retained by actual SQIR execution. -/
def yError (q : Fin 8) : SQIR.Circuit 8 := [.S q, .x q, .z q, .S q]

/-- The eight source logical-basis/error pairs, in their published order. -/
def cases : List (Bool × SQIR.Circuit 8) := [
  (false, []), (false, [.z 0]), (false, [.x 1]), (false, yError 2),
  (true, [.z 3]), (true, [.x 4]), (true, yError 5), (true, yError 6)]

/-- The executable input assertion of one source logical-basis case. -/
def precondition (logicalX : Bool) : List (GeneratorBranch 8) := [⟨.truth, initial logicalX⟩]

/-- The actual whole-program Boolean certificate for one source case. -/
def certificate (logicalX : Bool) (error : SQIR.Circuit 8) : Bool :=
  Automation.finalize (program error) (precondition logicalX) (target logicalX)

end HeisenbergLogic.Applications.SteaneQEC
