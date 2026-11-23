/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.UnitaryProgram
public import SQIR.UnitarySem.Basic
public import SQIR.Syntax.RegisterSplit
public import SQIR.UnitaryOps.Relabel
public import SQIR.UnitarySem.Native
public import ForMathlib.LinearAlgebra.Matrix.UnitaryTransport
public import ForPhyslib.QuantumInfo.States.Pure.Rotations
public import ForPhyslib.QuantumInfo.States.Pure.Qubit
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact structured-program matrices and native representation bridges
-/

@[expose] public section
namespace SQIR
/-- Full-register amplitude semantics; execution order is left-to-right. -/
noncomputable def UnitaryProgram.matrix : {n : Nat} → UnitaryProgram n →
    Matrix.unitaryGroup (Register n) ℂ
  | _, .skip _ => 1
  | _, .single q θ φ lam => Matrix.unitaryAt q (qubitUnitary (Qubit.U3 θ φ lam))
  | _, .cnot c t hct => Matrix.unitaryPerm (Register.cnot c t hct)
  | _, .seq first second => second.matrix * first.matrix
  | _, .par (m := m) (n := n) left right =>
    Matrix.unitaryTransport (Register.splitAdd m n) (Matrix.unitaryTensor left.matrix right.matrix)
  | _, .controlled (n := n) body =>
    Matrix.unitaryTransport (Register.splitSucc n) (Qubit.booleanControllize body.matrix)
  | _, .rename e body => Matrix.unitaryTransport (Register.relabel e).symm body.matrix

/-- Each flat native instruction embeds as an actual primitive program node. -/
def NativeGate.toProgram {n : Nat} : NativeGate n → UnitaryProgram n
  | .single q θ φ lam => .single q θ φ lam
  | .cnot c t hct => .cnot c t hct

@[simp] theorem NativeGate.toProgram_matrix {n : Nat} (g : NativeGate n) :
    g.toProgram.matrix = g.matrix := by cases g <;> rfl

/-- A flat native gate list embeds without changing instruction order. -/
def NativeCircuit.toProgram {n : Nat} : NativeCircuit n → UnitaryProgram n
  | [] => .skip n
  | g :: gs => .seq g.toProgram (NativeCircuit.toProgram gs)

@[simp] theorem NativeCircuit.toProgram_matrix {n : Nat} (c : NativeCircuit n) :
    (NativeCircuit.toProgram c).matrix = NativeCircuit.matrix c := by
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [toProgram, UnitaryProgram.matrix, ih, NativeGate.toProgram_matrix,
      NativeCircuit.matrix_cons]

/-- Named rational gate circuits and general-angle programs share one exact operator convention. -/
noncomputable def Circuit.toProgram {n : Nat} (c : Circuit n) : UnitaryProgram n :=
  NativeCircuit.toProgram c.toNative

@[simp] theorem Circuit.toProgram_matrix {n : Nat} (c : Circuit n) :
    c.toProgram.matrix = c.matrix := by
  simp [toProgram]


end SQIR
