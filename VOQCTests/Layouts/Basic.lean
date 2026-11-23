/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import VOQC.Layouts.IO

@[expose] public section
namespace VOQCTests.Layouts
open VOQC

/-- Physical position p stores logical table[p], including non-self-inverse permutations. -/
example : ((Layout.checkList (n := 3) [2,0,1]).map Layout.toList) = some [2,0,1] := by decide
example : ((Layout.checkList (n := 3) [2,0,1]).map (fun l => (l 2).val)) = some 0 := by decide
example : Layout.checkList (n := 3) [0,0,2] = none := by decide
example : Layout.checkList (n := 3) [0,1,3] = none := by decide
example : Layout.checkList (n := 3) [0,1] = none := by decide
example : (Layout.checkList (n := 0) []).isSome = true := by decide

example (lay : Layout 5) : Layout.checkList (Layout.toList lay) = some lay :=
  Layout.checkList_roundtrip lay
example (xs : List Nat) : (Layout.checkList (n := 5) xs).isSome = true ↔
    xs.length = 5 ∧ (∀ v ∈ xs, v < 5) ∧ xs.Nodup := Layout.checkList_valid_iff xs

example : Layout.toList (Layout.swapPhysical (1 : Layout 4) 0 3) = [3,1,2,0] := by decide
example (lay : Layout 4) : Layout.swapPhysical (Layout.swapPhysical lay 0 3) 0 3 = lay := by simp

/-- The frame is the actual quantum operator, with multiplication in the physical-swap direction. -/
example (lay : Layout 4) :
    Layout.matrix (Layout.swapPhysical lay 0 3) =
      (SQIR.UnitaryProgram.SWAP 0 3 (by decide)).matrix * Layout.matrix lay := by
  rw [Layout.matrix_swapPhysical, Layout.matrix_swap_eq_program 0 3 (by decide)]

end VOQCTests.Layouts
