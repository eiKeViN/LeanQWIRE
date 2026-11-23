/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic
public import ForPhyslib.QuantumInfo.States.Pure.Rotations

/-! # Flat native SQIR instructions with arbitrary real U3 parameters

Unlike structural program operations, every instruction acts on explicit register positions.
The denotation retains each global phase; no opaque whole-register matrix is a syntax leaf.
-/

@[expose] public section
namespace SQIR

inductive NativeGate (n : Nat) where
  | single (q : Fin n) (θ φ lam : ℝ)
  | cnot (control target : Fin n) (distinct : control ≠ target)

abbrev NativeCircuit (n : Nat) := List (NativeGate n)

noncomputable def NativeGate.matrix {n : Nat} : NativeGate n →
    Matrix.unitaryGroup (Register n) ℂ
  | .single q θ φ lam => Matrix.unitaryAt q (qubitUnitary (Qubit.U3 θ φ lam))
  | .cnot c t hct => Matrix.unitaryPerm (Register.cnot c t hct)

noncomputable def NativeCircuit.matrix {n : Nat} : NativeCircuit n →
    Matrix.unitaryGroup (Register n) ℂ
  | [] => 1
  | g :: gs => NativeCircuit.matrix gs * g.matrix

@[simp] theorem NativeCircuit.matrix_nil {n : Nat} : matrix ([] : NativeCircuit n) = 1 := rfl
@[simp] theorem NativeCircuit.matrix_cons {n : Nat} (g : NativeGate n) (gs : NativeCircuit n) :
    matrix (g :: gs) = matrix gs * g.matrix := rfl

theorem NativeCircuit.matrix_append {n : Nat} (cs ds : NativeCircuit n) :
    matrix (cs ++ ds) = matrix ds * matrix cs := by
  induction cs with
  | nil => simp
  | cons g gs ih => simp only [List.cons_append, matrix_cons, ih, mul_assoc]

/-- Named rational gates elaborate into ordinary U3/CNOT native instructions. -/
noncomputable def nativeGateOfGate {n : Nat} : Gate n → NativeGate n
  | .h q => .single q (Real.pi / 2) 0 Real.pi
  | .x q => .single q Real.pi 0 Real.pi
  | .z q => .single q 0 0 Real.pi
  | .phase a q => .single q 0 0 ((a : ℝ) * Real.pi)
  | .cx c t hct => .cnot c t hct

@[simp] theorem nativeGateOfGate_matrix {n : Nat} (g : Gate n) :
    (nativeGateOfGate g).matrix = g.matrix := by
  cases g with
  | h q => simp only [nativeGateOfGate, NativeGate.matrix, Gate.matrix, Qubit.U3_H]
  | x q => simp only [nativeGateOfGate, NativeGate.matrix, Gate.matrix, Qubit.U3_X]
  | z q =>
    simp only [nativeGateOfGate, NativeGate.matrix, Gate.matrix, Qubit.U3_phase]
    congr 2
    have hz := Qubit.phaseQ_one_eq_Z
    simpa [Qubit.phaseQ] using hz
  | phase a q => simp only [nativeGateOfGate, NativeGate.matrix, Gate.matrix, Qubit.U3_phase, Qubit.phaseQ]
  | cx c t hct => rfl

/-- Named circuits lower instruction by instruction, retaining the concrete native gate list. -/
noncomputable def Circuit.toNative {n : Nat} (c : Circuit n) : NativeCircuit n :=
  c.map nativeGateOfGate

@[simp] theorem Circuit.matrix_toNative {n : Nat} (c : Circuit n) :
    c.toNative.matrix = c.matrix := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [toNative, List.map_cons, NativeCircuit.matrix_cons, Circuit.matrix_cons,
      nativeGateOfGate_matrix]
    rw [← ih]
    rfl

@[simp] theorem Circuit.length_toNative {n : Nat} (c : Circuit n) :
    c.toNative.length = c.length := List.length_map _

end SQIR
