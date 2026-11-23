/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Structural
public import SQIR.DensitySem.UnitaryChannel
public import SQIR.UnitaryOps.NativeCU
public import SQIR.UnitaryOps.NativeEmbedding
public import Mathlib.Data.Fin.Embedding

/-! # Lowering structural unitary programs to native U3/CNOT instruction lists

Control is synthesized instruction-by-instruction through native CU and Toffoli decompositions.
Parallel blocks and relabeling rewrite actual operand indices. The resulting list contains only
one-qubit U3 and CNOT leaves. Exact real-angle arithmetic is mathematical: this lowering is not
advertised as an executable floating-point extractor.
-/

@[expose] public section
namespace SQIR

/-- Apply source controlled-gate synthesis to each native instruction, in execution order. -/
noncomputable def NativeCircuit.control {n : Nat} (c : NativeCircuit n) :
    NativeCircuit (n + 1) := c.flatMap NativeGate.control

/-- Native controlled synthesis preserves coherent control of the whole input operator. -/
theorem NativeCircuit.matrix_control {n : Nat} (c : NativeCircuit n) :
    NativeCircuit.matrix (NativeCircuit.control c) =
      Matrix.unitaryTransport (Register.splitSucc n) (Qubit.booleanControllize c.matrix) := by
  induction c with
  | nil => simp [control]
  | cons g gs ih =>
    simp only [control, List.flatMap_cons, NativeCircuit.matrix_append]
    change NativeCircuit.matrix (NativeCircuit.control gs) *
      NativeCircuit.matrix (NativeGate.control g) = _
    rw [ih, NativeGate.control_matrix, ← Matrix.unitaryTransport_mul,
      ← Qubit.booleanControllize_mul]
    rfl

/-- Compile every structural operation to explicit bounded native operands. -/
noncomputable def UnitaryProgram.lower : {n : Nat} → UnitaryProgram n → NativeCircuit n
  | _, .skip _ => []
  | _, .single q θ φ lam => [.single q θ φ lam]
  | _, .cnot c t hct => [.cnot c t hct]
  | _, .seq first second => first.lower ++ second.lower
  | _, .par (m := m) (n := n) left right =>
    NativeCircuit.map (Fin.castAddEmb n) left.lower ++
      NativeCircuit.map (Fin.natAddEmb m) right.lower
  | _, .controlled body => NativeCircuit.control body.lower
  | _, .rename e body => NativeCircuit.map e.toEmbedding body.lower

/-- Re-encoding one native leaf introduces no structural or semantic escape. -/
@[simp] theorem NativeGate.lower_toProgram {n : Nat} (g : NativeGate n) :
    g.toProgram.lower = [g] := by cases g <;> rfl

/-- Native lists are fixed by the syntax embedding followed by structural lowering. -/
@[simp] theorem NativeCircuit.lower_toProgram {n : Nat} (c : NativeCircuit n) :
    (NativeCircuit.toProgram c).lower = c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [NativeCircuit.toProgram, UnitaryProgram.lower, NativeGate.lower_toProgram,
      List.singleton_append, ih]

/-- Every general unitary program is connected to an actual native one-qubit/CNOT gate list. -/
theorem UnitaryProgram.lower_correct {n : Nat} (p : UnitaryProgram n) :
    NativeCircuit.matrix p.lower = p.matrix := by
  induction p with
  | skip n => rfl
  | single q θ φ lam => simp [lower, NativeCircuit.matrix, NativeGate.matrix, matrix]
  | cnot c t hct => simp [lower, NativeCircuit.matrix, NativeGate.matrix, matrix]
  | seq p q ih jh => simp only [lower, NativeCircuit.matrix_append, matrix, ih, jh]
  | par p q ih jh =>
    simp only [lower, NativeCircuit.matrix_append, NativeCircuit.matrix_map_left,
      NativeCircuit.matrix_map_right, ih, jh, matrix]
    rw [← Matrix.unitaryTransport_mul, ← Matrix.unitaryTensor_mul]
    simp
  | controlled p ih => simp only [lower, NativeCircuit.matrix_control, ih, matrix]
  | rename e p ih => simp only [lower, NativeCircuit.matrix_map_relabel, ih, matrix]

/-- The compiled circuit has the same action on every matrix, including coherences. -/
theorem UnitaryProgram.lower_channel {n : Nat} (p : UnitaryProgram n) :
    MatrixMap.conj (NativeCircuit.matrix p.lower).val = p.channel := by
  rw [lower_correct]
  rfl

/-- Compiling an adjoint yields an exact inverse to the original compiled native operator. -/
theorem UnitaryProgram.lower_dagger {n : Nat} (p : UnitaryProgram n) :
    NativeCircuit.matrix p.dagger.lower = (NativeCircuit.matrix p.lower)⁻¹ := by
  rw [lower_correct, matrix_dagger, lower_correct]

end SQIR
