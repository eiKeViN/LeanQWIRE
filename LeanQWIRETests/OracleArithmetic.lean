/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.ArithmeticExport
public import Mathlib.Data.Fin.VecNotation
import Lean.Util.CollectAxioms

/-! # Executable ripple-network regressions and axiom checks -/

@[expose] public section

namespace LeanQWIRETests

open LeanQWIRE.Oracle LeanQWIRE.Oracle.Arithmetic

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- Three-bit overflow is computed by the actual synthesized gate sequence. -/
theorem ripple_network_overflow :
    let result := Network.run (rippleNetwork 3)
      (((![true, true, true], ![true, false, false], false),
        (![false, false, false], false)), carryClean 3)
    value result.1.2.1 = 0 ∧ result.1.2.2 = true ∧ result.2 = carryClean 3 := by
  decide

/-- Nonzero targets are XOR-updated, and all work is restored: `(5+6+1) XOR 3 = 7`. -/
theorem ripple_network_nonzero_targets :
    let result := Network.run (rippleNetwork 3)
      (((![true, false, true], ![false, true, true], true),
        (![true, true, false], true)), carryClean 3)
    value result.1.2.1 = 7 ∧ result.1.2.2 = false ∧ result.2 = carryClean 3 := by
  decide

/-- The zero-width base case copies carry-in rather than dropping it. -/
theorem ripple_network_zero_width :
    let result := Network.run (rippleNetwork 0)
      (((Fin.elim0, Fin.elim0, true), (Fin.elim0, false)), carryClean 0)
    result.1.2.2 = true ∧ result.2 = carryClean 0 := by
  decide

/-- Actual physical routing exports the expected ten instructions for one full-adder stage. -/
theorem ripple_one_bit_export : rippleInstructions 1 =
    [.cnot 2 3, .cnot 0 3, .cnot 1 3,
      .ccx 2 0 5, .ccx 2 1 5, .ccx 0 1 5, .cnot 5 4,
      .ccx 0 1 5, .ccx 2 1 5, .ccx 2 0 5] := by
  decide

theorem ripple_one_bit_qubits : (rippleToOpenQASM 1).qubits = 6 := by decide

end LeanQWIRETests

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``LeanQWIRE.Oracle.Arithmetic.ripple_correct,
      ``LeanQWIRE.Oracle.Arithmetic.rippleNetwork_correct,
      ``LeanQWIRE.Oracle.Arithmetic.rippleOracleCircuit_denote,
      ``LeanQWIRE.Oracle.Arithmetic.rippleOracleCircuit_valid,
      ``LeanQWIRE.Oracle.Arithmetic.ripplePhysical_correct,
      ``LeanQWIRE.Oracle.Arithmetic.ripplePhysicalOracleCircuit_denote,
      ``LeanQWIRE.Oracle.Arithmetic.ripplePhysicalOracleCircuit_valid,
      ``LeanQWIRE.Oracle.Arithmetic.ripple_export_correspondence,
      ``LeanQWIRE.Oracle.Reversible.toCircuit_denote,
      ``LeanQWIRETests.ripple_network_overflow,
      ``LeanQWIRETests.ripple_network_nonzero_targets,
      ``LeanQWIRETests.ripple_network_zero_width,
      ``LeanQWIRETests.ripple_one_bit_export] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"{n}: {axioms}"
