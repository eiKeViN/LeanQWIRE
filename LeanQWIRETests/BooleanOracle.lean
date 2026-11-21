module

import LeanQWIRE.QASM.Reversible

/-! Kernel-evaluated regression checks for recursive oracle compilation and local lowering. -/

namespace LeanQWIRETests.BooleanOracle

open LeanQWIRE LeanQWIRE.Oracle

def sample : BoolExpr 2 :=
  .xor (.and (.var 0) (.not (.var 1))) (.var 0)

example : (BoolExpr.const true : BoolExpr 0).physical.basis (((), false), ()) =
    (((), true), ()) := by rfl

example : (BoolExpr.const true : BoolExpr 0).toOpenQASM.qubits = 1 := by decide

example : sample.compile.length = 8 := by decide
example : sample.physical.gateCount = 8 := by decide

example : Network.run sample.compile ((![true, false], true), sample.clean) =
    ((![true, false], true), sample.clean) := by decide

example : Network.run sample.compile ((![true, true], false), sample.clean) =
    ((![true, true], true), sample.clean) := by decide

example : sample.physical.basis
      (((registerEquiv 2).symm ![true, true], false), sample.clean) =
    (((registerEquiv 2).symm ![true, true], true), sample.clean) := by decide

example : sample.physical.dagger.basis
      (((registerEquiv 2).symm ![true, true], true), sample.clean) =
    (((registerEquiv 2).symm ![true, true], false), sample.clean) := by decide

example (x : Assignment 2) (t : Bool) :
    sample.physical.inState sample.stateEquiv ((x, t), sample.clean) =
      ((x, t ^^ sample.eval x), sample.clean) := by
  rw [sample.physical_correct, sample.compile_correct]

example : sample.toOpenQASM.qubits = 5 := by decide

example : (sample.physicalSerializable.named.emit
    (QASM.allocate sample.compiledWire 0).1).1 =
      [QASM.Instruction.cnot 0 3, .cnot 1 4, .single .x 4, .ccx 3 4 2,
        .single .x 4, .cnot 1 4, .cnot 0 3, .cnot 0 2] := by decide

end LeanQWIRETests.BooleanOracle
