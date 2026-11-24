/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.CLArith.Compare

/-! # Source arithmetic on noncontiguous words and dirty spectators -/

namespace VQOTests.CLArith
open SQIR VQO.CLArith

def scattered : AdderLayout 10 3 where
  carry := 9
  addend := ![2, 0, 4]
  target := ![5, 3, 7]

theorem scattered_valid : scattered.Valid := by decide
theorem scattered_flag : ComparatorValid scattered 1 := by decide
theorem scattered_control : scattered.Fresh 1 := by decide

def state (a b : Nat) (flag : Bool := false) : Register 10 := fun q =>
  if q = 2 then a.testBit 0 else
  if q = 0 then a.testBit 1 else
  if q = 4 then a.testBit 2 else
  if q = 5 then b.testBit 0 else
  if q = 3 then b.testBit 1 else
  if q = 7 then b.testBit 2 else
  if q = 1 then flag else q = 6

example : read scattered.addend (state 7 3) == 7 := by decide
example : read scattered.target ((adder01 scattered).eval (state 7 3)) == 2 := by decide
example : read scattered.addend ((adder01 scattered).eval (state 7 3)) == 7 := by decide
example : (adder01 scattered).eval (state 7 3) 9 == false := by decide
example : (adder01 scattered).eval (state 7 3) 6 == true := by decide
example : read scattered.target ((subtractor01 scattered).eval (state 7 3)) == 4 := by decide

-- Source comparator01 toggles on strict >, including an initially true flag.
example : (comparator01 scattered 1).eval (state 7 3 true) 1 == false := by decide
example : (comparator01 scattered 1).eval (state 3 3 true) 1 == true := by decide
example : (comparator01 scattered 1).eval (state 2 3) 1 == false := by decide
example : read scattered.addend ((comparator01 scattered 1).eval (state 7 3)) == 7 := by decide
example : read scattered.target ((comparator01 scattered 1).eval (state 7 3)) == 3 := by decide
example : (comparator01 scattered 1).eval (state 7 3) 6 == true := by decide

-- Constant preparation and unpreparation include truncation of an oversized constant.
example : read scattered.target ((constantAdder scattered 13).eval (state 0 7)) == 4 := by decide
example : read scattered.addend ((constantAdder scattered 13).eval (state 0 7)) == 0 := by decide
example : (constantAdder scattered 13).eval (state 0 7) 6 == true := by decide
example : read scattered.target ((one_cl_cu_adder scattered 1 13).eval (state 0 7)) == 7 := by decide
example : read scattered.target ((one_cl_cu_adder scattered 1 13).eval (state 0 7 true)) == 4 := by decide
example : (one_cl_cu_adder scattered 1 13).eval (state 0 7 true) 1 == true := by decide


/-- The concrete emitted native list has the exact physical basis action. -/
example : (comparator01Native scattered 1 scattered_flag).realize.matrix.val.mulVec
    (Pi.single (state 7 3 true) 1) =
      Pi.single (Function.update (state 7 3 true) 1 false) 1 := by
  exact comparator01Native_basis scattered 1 scattered_flag (state 7 3 true) (by rfl)

/-- Empty source words are the zero-width identity, with the carry restored. -/
def empty : AdderLayout 1 0 where
  carry := 0
  addend := Fin.elim0
  target := Fin.elim0

example : (adder01 empty).eval (fun _ => true) 0 := by decide
example : read empty.target ((constantAdder empty 19).eval (fun _ => false)) == 0 := by decide

end VQOTests.CLArith
