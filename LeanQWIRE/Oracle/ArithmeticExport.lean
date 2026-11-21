/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.ArithmeticPhysical
public import LeanQWIRE.QASM.Reversible

/-! # Named OpenQASM export of the physical ripple-adder body

The body includes its carry register. Its caller supplies the clean carry input;
`ripplePhysicalOracleCircuit` proves correctness of the complete initialization/cleanup wrapper.
-/

@[expose] public section

namespace LeanQWIRE.Oracle.Arithmetic

def ripplePhysicalSerializable (n : ℕ) : QASM.Serializable (ripplePhysicalCircuit n) :=
  (ripplePhysical n).serializable (rippleWire_isQuantum n)

/-- Emit the local-gate body and its exact final physical wire layout. -/
def rippleToOpenQASM (n : ℕ) : QASM.Exported (rippleWire n) :=
  QASM.exportCircuit (ripplePhysicalCircuit n) (ripplePhysicalSerializable n)

/-- Inspectable named instructions, before textual rendering. -/
def rippleInstructions (n : ℕ) : List QASM.Instruction :=
  (((ripplePhysical n).toStatic (rippleWire_isQuantum n)).emit
    (QASM.allocate (rippleWire n) 0).1).1

theorem rippleInstructions_length (n : ℕ) : (rippleInstructions n).length = 9 * n + 1 := by
  unfold rippleInstructions
  rw [Reversible.emit_length, ripplePhysical_gateCount]

/-- Named export retains the physical body's complete density-matrix semantics. -/
theorem ripple_export_correspondence (n : ℕ) (mode : Mode) :
    (ripplePhysicalSerializable n).named.lower.denote mode =
      MatrixMap.submatrix ℂ
        (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n))).symm := by
  rw [(ripplePhysicalSerializable n).correct, ripplePhysicalCircuit_denote]

end LeanQWIRE.Oracle.Arithmetic
