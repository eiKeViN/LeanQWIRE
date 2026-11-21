/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Physical
public import LeanQWIRE.Prepare

/-! # Complete Boolean oracle interface with hidden, verified scratch allocation -/

@[expose] public section

namespace LeanQWIRE.Oracle

/-- The public oracle interface contains only the source register and the result target. -/
def dataWire (n : ℕ) : Wire := .tensor (register n) .qubit

def dataEquiv (n : ℕ) : (dataWire n).Basis ≃ Assignment n × Bool :=
  Equiv.prodCongr (registerEquiv n) (Equiv.refl Bool)

/-- The required source-preserving target-XOR permutation in the actual wire basis. -/
def BoolExpr.dataPerm {n : ℕ} (e : BoolExpr n) : Equiv.Perm (dataWire n).Basis :=
  Network.onWire (dataEquiv n) (oraclePerm e)

set_option backward.isDefEq.respectTransparency false in
theorem BoolExpr.circuit_clean_action {n : ℕ} (e : BoolExpr n)
    (x : (dataWire n).Basis) :
    Network.onWire e.stateEquiv (Network.run e.compile) (x, e.clean) =
      (e.dataPerm x, e.clean) := by
  apply e.stateEquiv.injective
  simp only [Network.onWire, Equiv.trans_apply, Equiv.apply_symm_apply]
  change Network.run e.compile ((registerEquiv n x.1, x.2), e.clean) = _
  rw [e.compile_correct]
  change (((registerEquiv n) x.1, x.2 ^^ e.eval ((registerEquiv n) x.1)), e.clean) =
    ((dataEquiv n) ((dataEquiv n).symm ((oraclePerm e) ((dataEquiv n) x))), e.clean)
  rw [Equiv.apply_symm_apply]
  rfl

/-- Compile an expression, initialize its recursive scratch, and verify its complete cleanup. -/
def BoolExpr.oracleCircuit {n : ℕ} (e : BoolExpr n) : Circuit (dataWire n) (dataWire n) :=
  Circuit.withWorkspace (dataWire n) e.work e.work_isQuantum e.clean e.physicalCircuit

/-- Coherent correctness for arbitrary input matrices, including entangled superpositions. -/
theorem BoolExpr.oracleCircuit_denote {n : ℕ} (e : BoolExpr n) (mode : Mode) :
    e.oracleCircuit.denote mode = MatrixMap.submatrix ℂ e.dataPerm.symm := by
  exact Circuit.withWorkspace_denote (dataWire n) e.work e.work_isQuantum e.clean
    e.physicalCircuit (Network.onWire e.stateEquiv (Network.run e.compile)) e.dataPerm
    e.physicalCircuit_denote e.circuit_clean_action mode

/-- Every ancilla assertion inserted by Boolean compilation is semantically valid. -/
theorem BoolExpr.oracleCircuit_valid {n : ℕ} (e : BoolExpr n) :
    e.oracleCircuit.ValidAncilla := by
  rw [Circuit.ValidAncilla, e.oracleCircuit_denote, e.oracleCircuit_denote]

end LeanQWIRE.Oracle
