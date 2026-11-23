/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.ExtrShor.QASM
public meta import SQIR.Shor.ExtrShor.QASM

/-! # Exact-angle export, checked operands and backend integer significance -/
namespace SQIRTests.ShorAssembly
open SQIR SQIR.Shor
open QWIRE.QASM

def exampleGates : SymbolicNative.Circuit 3 :=
  [.single 0 (-1/3) 0 (1/2), .cnot 0 2 (by decide)]

#guard Assembly.decodeGate (n := 3) (.cx (.indexed "q" 0) (.indexed "q" 0)) == none
#guard Assembly.decodeGate (n := 3) (.cx (.indexed "q" 0) (.indexed "q" 3)) == none
#guard Assembly.decodeGate (n := 3) (.cx (.indexed "foreign" 0) (.indexed "q" 1)) == none
#guard Assembly.decodeAngle (.binary .div .pi (.natural 3)) == none

example : (Assembly.encodeCircuit exampleGates).mapM (Assembly.decodeGate (n := 3)) =
    some exampleGates := Assembly.decode_encode_circuit _

#guard decide (Assembly.measurementOps 3 = [
  .quantum (.measure (.indexed "q" 0) (.indexed "c" 2)),
  .quantum (.measure (.indexed "q" 1) (.indexed "c" 1)),
  .quantum (.measure (.indexed "q" 2) (.indexed "c" 0))])

example : Examples.QFT.value (![true,false,false] : Register 3) = 4 := by decide

#guard (Assembly.render 2 (by decide) exampleGates).isOk
#guard (Assembly.render 0 (by decide) exampleGates).isOk
#guard !(Assembly.render 0 (by decide) ([] : SymbolicNative.Circuit 0)).isOk

end SQIRTests.ShorAssembly
