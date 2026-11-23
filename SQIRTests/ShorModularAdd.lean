/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Arithmetic.ModularAdd
import SQIR.Shor.ReversibleSymbolic
public meta import SQIR.Shor.Arithmetic.ModularAdd

/-! # Actual comparison, modular reduction and clean native output -/
namespace SQIRTests.ShorModularAdd
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
open Ripple Compare Modular
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

private def pairs : List (Fin 8×Fin 8) := [(2,4),(3,5)]
private theorem pairs_valid : ((1:Fin 8)::0::wires pairs).Nodup := by decide
private def compareInput : Register 8 := ![false,true,true,false,true,true,true,false]
private def compareOutput : Register 8 := ![false,false,true,false,true,true,true,false]

/-- 1≤3 toggles an initially dirty flag, preserving both words and spectators. -/
private theorem compare_actual : (comparator 0 1 pairs).eval compareInput=compareOutput := by
  rw [comparator_eval 0 1 pairs pairs_valid compareInput (by decide)]
  decide

example : ((comparator 0 1 pairs).compileSymbolic (valid_comparator 0 1 pairs pairs_valid)).realize.matrix.val.mulVec
    (Pi.single compareInput 1)=Pi.single compareOutput 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis,compare_actual]

private def subtractInput : Register 8 := ![false,true,true,true,true,false,true,false]
private def subtractOutput : Register 8 := ![false,true,true,true,false,true,true,false]

/-- Borrowing wraps 1−3 to two, without changing the dirty flag or spectators. -/
example : (subtractor 0 pairs).eval subtractInput=subtractOutput := by
  have hv : value (pairs.map Prod.snd) ((subtractor 0 pairs).eval subtractInput)=
      value (pairs.map Prod.snd) subtractOutput := by
    rw [subtractor_value 0 pairs pairs_valid.tail subtractInput (by decide)]
    decide
  have ht := (WordOps.value_eq_iff _ _ _).mp hv
  funext q
  by_cases hq : q∈pairs.map Prod.snd
  · exact ht q hq
  · rw [subtractor_frame 0 pairs pairs_valid.tail subtractInput q hq]
    fin_cases q <;> simp_all [pairs,subtractInput,subtractOutput]

private def modularInput : Register (total 2) := workingState 2 false false 3 3 2 2
private def modularOutput : Register (total 2) := workingState 2 false false 3 3 1 2

/-- Two plus two modulo three wraps, erases the comparison flag and preserves the input. -/
private theorem modular_actual : (modAdder 2).eval modularInput=modularOutput := by
  exact eval_modAdder (by decide) (by decide) (by decide) (by decide) (by decide)

example : ((modAdder 2).compileSymbolic (valid_modAdder 2)).realize.matrix.val.mulVec
    (Pi.single modularInput 1)=Pi.single modularOutput 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis,modular_actual]

/-- The no-subtraction branch also cleans its flag, including a zero addend. -/
example : (modAdder 2).eval (workingState 2 false false 2 3 2 0)=
    workingState 2 false false 2 3 2 0 := by
  exact eval_modAdder (by decide) (by decide) (by decide) (by decide) (by decide)

end SQIRTests.ShorModularAdd
