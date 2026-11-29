/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.CapCup

/-! # Process/state duality as actual ZX diagrams

The first block of the resulting state retains the input computational-basis label.
The second block carries the output label. Bending wires uses unnormalized pair
states and effects and retains every complex amplitude, without conjugation.
-/
@[expose] public section
namespace VyZX

/-- Bend each input wire into an output, ordered before the original outputs. -/
def ZX.procToState {n m : Nat} (d : ZX n m) : ZX 0 (n + m) :=
  (pairState n).compose ((wires n).stack d)

/-- Bend the state's first block back into inputs, preserving the remaining output block. -/
def ZX.stateToProc {n m : Nat} (s : ZX 0 (n + m)) : ZX n m :=
  ((((wires n).stack s).cast (Nat.add_zero n) (Nat.add_assoc n n m).symm).compose
    ((pairEffect n).stack (wires m))).cast rfl (Nat.zero_add m)

end VyZX
