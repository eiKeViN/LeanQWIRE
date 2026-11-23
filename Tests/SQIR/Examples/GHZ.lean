/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.GHZ
public import SQIR.Syntax.Frontend

/-! # SQIR GHZ source-order and semantic regressions -/

@[expose] public section
namespace SQIRTests.GHZ
open SQIR SQIR.Examples.GHZ

/-- The actual list follows the source adjacent-CNOT cascade, rather than a star. -/
theorem four_wire_order : (circuit 4 4 (by omega)).erase =
    [.h 0, .cx 0 1, .cx 1 2, .cx 2 3] := by decide

/-- Prefix preparation preserves an explicit spectator wire. -/
theorem spectator_order : (circuit 5 3 (by omega)).erase =
    [.h 0, .cx 0 1, .cx 1 2] := by decide

/-- Width zero is a valid empty identity in the intrinsic syntax. -/
theorem empty_correct :
    (circuit 0 0 (by omega)).matrix.val.mulVec (Pi.single (zero 0) 1) =
      Pi.single (zero 0) 1 := correct 0 0 (by omega)

/-- The actual emitted instructions prepare the state for every positive width. -/
theorem arbitrary_native (n : Nat) :
    (NativeCircuit.matrix (circuit (n+1) (n+1) (by omega)).toProgram.lower).val.mulVec
      (Pi.single (zero (n+1)) 1) =
      (1 / Real.sqrt 2 : ℂ) • Pi.single (zero (n+1)) 1 +
      (1 / Real.sqrt 2 : ℂ) • Pi.single (onesPrefix (n+1) (n+1)) 1 := by
  simpa [state] using native_correct (n+1) (n+1) (by omega)

/-- A nonempty GHZ ones component retains zero spectators. -/
theorem partial_prefix : onesPrefix 5 3 = ![true,true,true,false,false] := by decide

end SQIRTests.GHZ
