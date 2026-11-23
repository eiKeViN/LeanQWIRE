/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Arithmetic.RippleResources
public meta import SQIR.Shor.Arithmetic.RippleResources

/-! # Physical ripple arithmetic, restored spectators and native carry extraction -/
namespace SQIRTests.ShorRipple
open SQIR SQIR.Shor SQIR.Shor.Arithmetic.Ripple
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private def pairs : List (Fin 6×Fin 6) := [(1,3),(2,4)]
private theorem pairs_disjoint : ((0:Fin 6)::wires pairs).Nodup := by decide

private def input : Register 6 := ![true,false,true,true,false,true]
private def output : Register 6 := ![true,false,true,false,false,true]

/-- 2+1+incoming-carry=4, so the two-bit target is 0; the dirty spectator remains true. -/
private theorem actual_adder_output : (adder 0 pairs).eval input=output := by decide

example : value (pairs.map Prod.snd) ((adder 0 pairs).eval input)=0 := by decide
example : (adder 0 pairs).eval input 0=true ∧ (adder 0 pairs).eval input 5=true := by decide

/-- Equality of the entire physical output vector, not just the arithmetic word. -/
example : ((adder 0 pairs).compileSymbolic (valid_adder 0 pairs pairs_disjoint)).realize.matrix.val.mulVec
    (Pi.single input 1)=Pi.single output 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis,actual_adder_output]

private def carryPairs : List (Fin 7×Fin 7) := [(2,4),(3,5)]
private theorem carry_disjoint : ((1:Fin 7)::0::wires carryPairs).Nodup := by decide
private def carryInput : Register 7 := ![true,false,true,true,false,false,true]
private def carryOutput : Register 7 := ![true,true,true,true,false,false,true]

/-- 3+0+incoming-carry overflows two bits; every input and scratch coordinate is restored. -/
private theorem actual_carry_output : (carryOracle 0 1 carryPairs).eval carryInput=carryOutput := by decide

example : ((carryOracle 0 1 carryPairs).compileSymbolic
    (valid_carryOracle 0 1 carryPairs carry_disjoint)).realize.matrix.val.mulVec
      (Pi.single carryInput 1)=Pi.single carryOutput 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis,actual_carry_output]

/-- Dirty output flags are XORed, not overwritten. -/
example : (carryOracle 0 1 carryPairs).eval (![true,true,true,true,false,false,true] : Register 7)=
    (![true,false,true,true,false,false,true] : Register 7) := by decide

/-- Width zero is an identity adder; its overflow oracle copies the incoming carry. -/
example (x : Register 2) : (adder 0 []).eval x=x := rfl
example : (carryOracle 0 1 []).eval (![true,false] : Register 2)=
    (![true,true] : Register 2) := by decide

#guard ((adder 0 pairs).compileSymbolic (valid_adder 0 pairs pairs_disjoint)).length ≤ 1020
#guard ((carryOracle 0 1 carryPairs).compileSymbolic
  (valid_carryOracle 0 1 carryPairs carry_disjoint)).length ≤ 1035

end SQIRTests.ShorRipple
