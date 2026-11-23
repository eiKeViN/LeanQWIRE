/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Native
public import SQIR.UnitaryOps.RegisterOperators
public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.UnitaryOps.NativeCnotControl
public import ForPhyslib.QuantumInfo.States.Pure.ControlledRotations

/-! # Actual native instruction synthesis of coherent controls

Controlled U3 expands into six explicit U3/CNOT instructions. Controlled CNOT expands
into the checked fifteen-instruction Toffoli decomposition. Pair insertion connects the
local decomposition to arbitrary distinct positions in a full register.
-/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

private theorem transport_qubit (U : Matrix.unitaryGroup Qubit ℂ) :
    Matrix.unitaryTransport finTwoEquiv.symm U = qubitUnitary U := rfl

private def pairQubitEquiv : (Bool × Bool) ≃ (Bool × Qubit) :=
  Equiv.prodCongr (Equiv.refl Bool) finTwoEquiv.symm

private theorem transport_target (U : Matrix.unitaryGroup Qubit ℂ) :
    Matrix.unitaryTransport pairQubitEquiv (Matrix.unitaryTensor 1 U) =
      Matrix.unitaryTensor 1 (qubitUnitary U) := by
  apply Subtype.ext
  ext ⟨a, i⟩ ⟨b, j⟩
  rfl

private theorem transport_control (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryTransport pairQubitEquiv (Matrix.unitaryTensor U 1) =
      Matrix.unitaryTensor U 1 := by
  apply Subtype.ext
  ext ⟨a, i⟩ ⟨b, j⟩
  cases i <;> cases j <;> rfl

private theorem transport_controlled (U : Matrix.unitaryGroup Qubit ℂ) :
    Matrix.unitaryTransport pairQubitEquiv (Qubit.booleanControllize U) =
      Qubit.booleanControllize (qubitUnitary U) := by
  apply Subtype.ext
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> cases i <;> cases j <;> rfl

/-- Six concrete U3/CNOT gates, including the essential phase on the control. -/
noncomputable def nativeCU {n : Nat} (c t : Fin n) (hct : c ≠ t) (θ φ lam : ℝ) :
    NativeCircuit n :=
  [.single c 0 0 ((lam + φ) / 2), .single t 0 0 ((lam - φ) / 2),
   .cnot c t hct, .single t (-θ / 2) 0 (-(φ + lam) / 2),
   .cnot c t hct, .single t (θ / 2) φ 0]

@[simp] theorem nativeCU_length {n : Nat} (c t : Fin n) (hct : c ≠ t) (θ φ lam : ℝ) :
    (nativeCU c t hct θ φ lam).length = 6 := by rfl

/-- Native synthesis realizes the exact two-coordinate coherent control on the whole register. -/
theorem nativeCU_matrix {n : Nat} (c t : Fin n) (hct : c ≠ t) (θ φ lam : ℝ) :
    (nativeCU c t hct θ φ lam).matrix =
      Register.unitaryPair c t hct (Qubit.booleanControllize (qubitUnitary (Qubit.U3 θ φ lam))) := by
  have hlocal := congrArg (fun U => Register.unitaryPair c t hct
    (Matrix.unitaryTransport pairQubitEquiv U)) (Qubit.nativeCU_correct θ φ lam)
  simp only [Qubit.nativeCU, Matrix.unitaryTransport_mul, transport_target,
    transport_control, transport_controlled, Register.unitaryPair_mul,
    Register.unitaryPair_target, Register.unitaryPair_control, Register.unitaryPair_cnot] at hlocal
  simpa only [nativeCU, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil, one_mul,
    NativeGate.matrix, Qubit.U3_phase, transport_qubit, mul_assoc] using hlocal

/-- Fresh-leading native control matches the compositional coherent-control interface exactly. -/
theorem nativeCU_succ_matrix {n : Nat} (q : Fin n) (θ φ lam : ℝ) :
    (nativeCU 0 q.succ (Fin.succ_ne_zero q).symm θ φ lam).matrix =
      Matrix.unitaryTransport (Register.splitSucc n)
        (Qubit.booleanControllize (Matrix.unitaryAt q (qubitUnitary (Qubit.U3 θ φ lam)))) := by
  rw [nativeCU_matrix, Register.unitaryPair_controlled_succ]

/-- Add one fresh leading coherent control, producing only flat native instructions. -/
noncomputable def NativeGate.control {n : Nat} : NativeGate n → NativeCircuit (n + 1)
  | .single q θ φ lam => nativeCU 0 q.succ (Fin.succ_ne_zero q).symm θ φ lam
  | .cnot c t hct =>
      (nativeToffoli 0 c.succ t.succ (Fin.succ_ne_zero c).symm
        (Fin.succ_ne_zero t).symm (by simpa using hct)).toNative

@[simp] theorem NativeGate.length_control_single {n : Nat} (q : Fin n) (θ φ lam : ℝ) :
    (NativeGate.control (.single q θ φ lam)).length = 6 := by rfl

@[simp] theorem NativeGate.length_control_cnot {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (NativeGate.control (.cnot c t hct)).length = 15 := by
  simp only [control, Circuit.length_toNative, nativeToffoli_length]

/-- Every flat native instruction's synthesized control has the exact coherent operator. -/
theorem NativeGate.control_matrix {n : Nat} (g : NativeGate n) :
    (NativeGate.control g).matrix =
      Matrix.unitaryTransport (Register.splitSucc n) (Qubit.booleanControllize g.matrix) := by
  cases g with
  | single q θ φ lam => exact nativeCU_succ_matrix q θ φ lam
  | cnot c t hct => exact nativeCnotControl_matrix c t hct

end SQIR
