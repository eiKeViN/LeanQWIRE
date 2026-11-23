/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeLowering
public import SQIR.UnitaryOps.NativeControlAt

/-! # Coherent control using an existing fresh program coordinate

The source-style interface retains register width. Freshness is checked against the actual
lowered native instruction operands, and the result is assembled from native CU/Toffoli lists.
-/

@[expose] public section
namespace SQIR

/-- The selected existing coordinate is absent from every native body instruction. -/
def UnitaryProgram.Fresh {n : Nat} (q : Fin n) (p : UnitaryProgram n) : Prop :=
  NativeCircuit.Fresh q p.lower

/-- Source-style coherent control synthesizes native gates without allocating another qubit. -/
noncomputable def UnitaryProgram.controlAt {n : Nat} (q : Fin n) (p : UnitaryProgram n)
    (hq : p.Fresh q) : UnitaryProgram n :=
  NativeCircuit.toProgram (NativeCircuit.controlAt q p.lower hq)

/-- The resulting program controls the complete original operator, preserving every scalar phase. -/
theorem UnitaryProgram.controlAt_matrix_apply {n : Nat} (q : Fin n) (p : UnitaryProgram n)
    (hq : p.Fresh q) (a b : Register n) :
    (p.controlAt q hq).matrix.val a b =
      if a q then p.matrix.val a b else (1 : Matrix (Register n) (Register n) ℂ) a b := by
  change NativeCircuit.Fresh q p.lower at hq
  simp only [controlAt, NativeCircuit.toProgram_matrix]
  simpa only [UnitaryProgram.lower_correct] using
    NativeCircuit.controlAt_matrix_apply q p.lower hq a b

/-- Every emitted native instruction is retained when the synthesized program is lowered again. -/
theorem UnitaryProgram.lower_controlAt {n : Nat} (q : Fin n) (p : UnitaryProgram n)
    (hq : p.Fresh q) :
    (p.controlAt q hq).lower = NativeCircuit.controlAt q p.lower hq := by
  exact NativeCircuit.lower_toProgram _

end SQIR
