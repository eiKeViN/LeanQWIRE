/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.CLArith.Multiply

/-! # Classical products, truncation and source fixed-point rounding -/

namespace VQOTests.CLArith.Multiply
open SQIR VQO.CLArith
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def two : MultiplyLayout 9 2 := ⟨⟨0,![1,2],![5,6]⟩,![3,4]⟩
theorem two_valid : two.Valid := by decide
theorem two_swapped : two.swapInputs.Valid := by decide

def input (a b t : Nat) : Register 9 := fun q =>
  if q=1 then a.testBit 0 else if q=2 then a.testBit 1 else
  if q=3 then b.testBit 0 else if q=4 then b.testBit 1 else
  if q=5 then t.testBit 0 else if q=6 then t.testBit 1 else false

-- Independent natural arithmetic includes a nonzero accumulator and overflow.
example : read two.adder.target ((cl_nat_mult two.adder 3).eval (input 3 0 1)) ==
    (1+3*3)%4 := by decide
example : read two.adder.target ((cl_full_mult two).eval (input 3 3 1)) ==
    (1+3*3)%4 := by decide
example : read two.adder.addend ((cl_full_mult two).eval (input 3 3 1)) == 3 := by decide
example : read two.multiplier ((cl_full_mult two).eval (input 3 3 1)) == 3 := by decide

def extra : Fin 2 → Fin 9 := ![7,8]
example : (cl_full_mult_out_place two extra).Valid :=
  cl_full_mult_out_place_valid two two_valid extra (by decide) (by decide) (by decide)
example : (clf_full_mult two extra).Valid := clf_full_mult_valid two two_valid extra
example : (cl_nat_con_add_mult two).Valid :=
  cl_nat_con_add_mult_valid two two_valid two_swapped

-- This edge distinguishes the source's repeated finite cut from unrestricted C/4.
example : fixedConstant 3 16 1 == 0 := by decide
example : fixedConstant 3 16 2 == 0 := by decide
example : (16/4 : Nat) == 4 := by decide

def fixed : AdderLayout 10 3 := ⟨0,![1,2,3],![7,8,9]⟩
def fixedControls : Fin 3 → Fin 10 := ![4,5,6]
def fixedInput : Register 10 := fun q => q=6

example : read fixed.target ((cl_flt_mult fixed fixedControls 16).eval fixedInput)=0 := by
  rw [cl_flt_mult_value fixed (by decide) fixedControls (by decide) 16 fixedInput
    (by decide) (by decide)]
  decide

-- Quantified input restoration is a general circuit theorem, including dirty spectators.
example (x : Register 9) :
    read two.adder.addend ((cl_full_mult two).eval x)=read two.adder.addend x ∧
      read two.multiplier ((cl_full_mult two).eval x)=read two.multiplier x :=
  cl_full_mult_inputs two two_valid x

example : (cl_full_multNative two two_valid).realize.matrix.val.mulVec
    (Pi.single (input 3 3 1) 1)=Pi.single ((cl_full_mult two).eval (input 3 3 1)) 1 :=
  productNative_basis _ _ _

end VQOTests.CLArith.Multiply
