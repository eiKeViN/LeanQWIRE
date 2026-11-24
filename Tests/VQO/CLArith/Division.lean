/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.CLArith.Division

/-! # Full finite-word remainder and separate-output cleanup contracts -/

namespace VQOTests.CLArith.Division
open SQIR VQO.CLArith
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def two : DivisionLayout 10 2 := ⟨⟨0,![1,2],![3,4]⟩,![5,6]⟩
theorem two_valid : two.Valid := by decide
def output : Fin 2 → Fin 10 := ![7,8]
def input (a : Nat) : Register 10 := fun q =>
  if q=3 then a.testBit 0 else if q=4 then a.testBit 1 else q=9

-- The generic theorem checks all inputs and all moduli, including zero and overflow.
example (a M : Nat) : read two.work.target ((cl_div_mod two M).eval (input a)) =
    read two.work.target (input a)%M :=
  cl_div_mod_remainder two two_valid M (input a) (by rfl)
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

example : read two.work.target ((cl_div_mod two 2).eval (input 3))=3%2 := by
  rw [cl_div_mod_remainder two two_valid 2 (input 3) (by rfl) (by decide) (by decide)]
  decide
example : read two.work.target ((cl_div_mod two 0).eval (input 3))=3%0 := by decide
example : read two.work.target ((cl_div_mod two 13).eval (input 3))=3%13 := by
  rw [cl_div_mod_remainder two two_valid 13 (input 3) (by rfl) (by decide) (by decide)]
  decide

-- A one-bit actual circuit checks the quotient decision and complete threshold cleanup.
def one : DivisionLayout 4 1 := ⟨⟨0,![1],![2]⟩,![3]⟩
def oneInput : Register 4 := fun q => q=2
example : (cl_div_mod one 1).eval oneInput = (fun q : Fin 4 => decide (q=3)) := by decide
example : read one.quotient ((cl_div_mod one 1).eval oneInput) == 1/1 := by decide

theorem remainder_output : OracleOutputValid (cl_div_mod two 2) two.work.target output := by decide
theorem quotient_output : OracleOutputValid (cl_div_mod two 2) two.quotient output := by decide

example : read output ((cl_moder two output 2).eval (input 3))=3%2 := by
  rw [cl_moder_value two two_valid output 2 remainder_output (input 3)
    (by rfl) (by decide) (by decide) (by decide)]
  decide

-- Both source oracles restore every coordinate outside their globally fresh output.
example (x : Register 10) (q : Fin 10) (hq : ∀ i, q≠output i) :
    (cl_moder two output 2).eval x q=x q :=
  cl_moder_frame two two_valid output 2 remainder_output x q hq
example (x : Register 10) (q : Fin 10) (hq : ∀ i, q≠output i) :
    (cl_div two output 2).eval x q=x q :=
  cl_div_frame two two_valid output 2 quotient_output x q hq

end VQOTests.CLArith.Division
