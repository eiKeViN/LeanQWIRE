/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Row
public import SQIR.Syntax.Basic
public import Mathlib.Data.Fin.Embedding

/-! # Executable encoding circuits and input generators

The source Steane circuit uses bounded embedded coordinates, so its data operations can be
reused with an additional untouched syndrome ancilla. Initial generators are phase-aware rows.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open SQIR Stabilizer

/-- Initial computational Z generators, with an optional logical-X input at wire zero. -/
def initialRows (n : Nat) (xInput : Bool := false) : List (PhasedPauli n) :=
  List.ofFn fun q => PhasedPauli.atom q (if xInput && decide (q.val = 0) then .x else .z)

/-- Source Steane encoding on seven embedded data coordinates. -/
def steaneEncoder {n : Nat} (w : Fin 7 ↪ Fin n) : Circuit n :=
  [.h (w 4), .h (w 5), .h (w 6),
   .cx (w 0) (w 1) (w.injective.ne (by decide)),
   .cx (w 0) (w 2) (w.injective.ne (by decide)),
   .cx (w 6) (w 0) (w.injective.ne (by decide)),
   .cx (w 6) (w 1) (w.injective.ne (by decide)),
   .cx (w 6) (w 3) (w.injective.ne (by decide)),
   .cx (w 5) (w 0) (w.injective.ne (by decide)),
   .cx (w 5) (w 2) (w.injective.ne (by decide)),
   .cx (w 5) (w 3) (w.injective.ne (by decide)),
   .cx (w 4) (w 1) (w.injective.ne (by decide)),
   .cx (w 4) (w 2) (w.injective.ne (by decide)),
   .cx (w 4) (w 3) (w.injective.ne (by decide))]

/-- Source encoding with no spectator coordinates. -/
def steane7Encoder : Circuit 7 := steaneEncoder (Function.Embedding.refl _)

end HeisenbergLogic.Applications
