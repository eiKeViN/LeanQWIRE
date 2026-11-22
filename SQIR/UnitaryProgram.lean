/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Semantics
public import SQIR.RegisterSplit
public import SQIR.Relabel
public import SQIR.NativeSyntax
public import ForMathlib.LinearAlgebra.Matrix.UnitaryTransport
public import ForPhyslib.QuantumInfo.States.Pure.Rotations
public import ForPhyslib.QuantumInfo.States.Pure.Qubit
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # General real-angle unitary programs and structural operations

Single-qubit primitives carry the source SQIR U3 angles, not arbitrary register matrices.
Parallel composition, a fresh leading control and wire relabeling remain explicit syntax.
Their semantics is a full finite complex unitary, including every global phase.
-/

@[expose] public section
namespace SQIR

/-- A structured general-angle unitary program with explicit one-qubit/CNOT leaves. -/
inductive UnitaryProgram : Nat → Type where
  | skip (n : Nat) : UnitaryProgram n
  | single {n : Nat} (q : Fin n) (θ φ lam : ℝ) : UnitaryProgram n
  | cnot {n : Nat} (control target : Fin n) (distinct : control ≠ target) : UnitaryProgram n
  | seq {n : Nat} (first second : UnitaryProgram n) : UnitaryProgram n
  | par {m n : Nat} (left : UnitaryProgram m) (right : UnitaryProgram n) :
      UnitaryProgram (m + n)
  | controlled {n : Nat} (body : UnitaryProgram n) : UnitaryProgram (n + 1)
  | rename {n : Nat} (e : Equiv.Perm (Fin n)) (body : UnitaryProgram n) : UnitaryProgram n

/-- Source one-parameter phase gate, retaining the phase of |0⟩ exactly. -/
noncomputable def UnitaryProgram.U1 {n : Nat} (q : Fin n) (lam : ℝ) : UnitaryProgram n := .single q 0 0 lam

/-- Source two-parameter one-qubit gate. -/
noncomputable def UnitaryProgram.U2 {n : Nat} (q : Fin n) (φ lam : ℝ) : UnitaryProgram n :=
  .single q (Real.pi / 2) φ lam

/-- Source three-parameter one-qubit gate. -/
noncomputable def UnitaryProgram.U3 {n : Nat} (q : Fin n) (θ φ lam : ℝ) : UnitaryProgram n := .single q θ φ lam

noncomputable def UnitaryProgram.Rx {n : Nat} (q : Fin n) (θ : ℝ) : UnitaryProgram n :=
  .single q θ (-(Real.pi / 2)) (Real.pi / 2)

noncomputable def UnitaryProgram.Ry {n : Nat} (q : Fin n) (θ : ℝ) : UnitaryProgram n := .single q θ 0 0

noncomputable def UnitaryProgram.Rz {n : Nat} (q : Fin n) (θ : ℝ) : UnitaryProgram n := .U1 q θ

noncomputable def UnitaryProgram.Y {n : Nat} (q : Fin n) : UnitaryProgram n :=
  .single q Real.pi (Real.pi / 2) (Real.pi / 2)

/-- Source's six native instructions for a controlled arbitrary U3 gate. -/
noncomputable def UnitaryProgram.CU {n : Nat} (c t : Fin n) (hct : c ≠ t) (θ φ lam : ℝ) :
    UnitaryProgram n :=
  .seq (.U1 c ((lam + φ) / 2))
    (.seq (.U1 t ((lam - φ) / 2))
      (.seq (.cnot c t hct)
        (.seq (.single t (-θ / 2) 0 (-(φ + lam) / 2))
          (.seq (.cnot c t hct) (.single t (θ / 2) φ 0)))))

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

/-- Syntactic adjoint exchanges U3 phases, reverses execution, and retains structural syntax. -/
def UnitaryProgram.dagger : {n : Nat} → UnitaryProgram n → UnitaryProgram n
  | _, .skip n => .skip n
  | _, .single q θ φ lam => .single q (-θ) (-lam) (-φ)
  | _, .cnot c t hct => .cnot c t hct
  | _, .seq first second => .seq second.dagger first.dagger
  | _, .par left right => .par left.dagger right.dagger
  | _, .controlled body => .controlled body.dagger
  | _, .rename e body => .rename e body.dagger

@[simp] theorem UnitaryProgram.dagger_dagger {n : Nat} (p : UnitaryProgram n) :
    p.dagger.dagger = p := by
  induction p with
  | skip n => rfl
  | single q θ φ lam => simp [dagger]
  | cnot c t hct => rfl
  | seq p q ih jh => simp [dagger, ih, jh]
  | par p q ih jh => simp [dagger, ih, jh]
  | controlled p ih => simp [dagger, ih]
  | rename e p ih => simp [dagger, ih]

/-- The structural adjoint denotes the true inverse operator, including non-self-adjoint gates. -/
theorem UnitaryProgram.matrix_dagger {n : Nat} (p : UnitaryProgram n) :
    p.dagger.matrix = p.matrix⁻¹ := by
  induction p with
  | skip n => simp [dagger, matrix]
  | single q θ φ lam =>
    simp only [dagger, matrix, ← Qubit.U3_inverse, qubitUnitary_inv, Matrix.unitaryAt_inv]
  | cnot c t hct =>
    simp only [dagger, matrix]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← Matrix.unitaryPerm_mul, Register.cnot_self, Matrix.unitaryPerm_one]
  | seq p q ih jh => simp [dagger, matrix, ih, jh, mul_inv_rev]
  | par p q ih jh => simp [dagger, matrix, ih, jh]
  | controlled p ih => simp [dagger, matrix, ih]
  | rename e p ih => simp [dagger, matrix, ih]

/-- Generic repetition retains the source syntax rather than replacing it with a matrix power. -/
def UnitaryProgram.repeat {n : Nat} (p : UnitaryProgram n) : Nat → UnitaryProgram n
  | 0 => .skip n
  | k + 1 => .seq p (p.repeat k)

@[simp] theorem UnitaryProgram.matrix_repeat {n : Nat} (p : UnitaryProgram n) (k : Nat) :
    (p.repeat k).matrix = p.matrix ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [UnitaryProgram.repeat, matrix, ih, pow_succ]

/-- Equality transport is explicit when arithmetic changes a register-width expression. -/
def UnitaryProgram.cast {m n : Nat} (h : m = n) (p : UnitaryProgram m) : UnitaryProgram n :=
  h ▸ p

/-- The corresponding new-to-old basis equivalence. -/
def Register.cast {m n : Nat} (h : m = n) : Register n ≃ Register m := by
  subst n
  exact Equiv.refl _

theorem UnitaryProgram.matrix_cast {m n : Nat} (h : m = n) (p : UnitaryProgram m) :
    (p.cast h).matrix = Matrix.unitaryTransport (Register.cast h) p.matrix := by
  subst n
  rfl

/-- Tensor repetition retains each program copy and its spectator-wire placement. -/
def UnitaryProgram.parallelRepeat {n : Nat} (p : UnitaryProgram n) :
    (k : Nat) → UnitaryProgram (k * n)
  | 0 => by simpa using UnitaryProgram.skip 0
  | k + 1 => (UnitaryProgram.par p (p.parallelRepeat k)).cast (by rw [Nat.succ_mul]; omega)

/-- The tensor-recursive semantics exposes every copy, including all off-diagonal entries. -/
theorem UnitaryProgram.matrix_parallelRepeat_succ {n : Nat} (p : UnitaryProgram n) (k : Nat) :
    (p.parallelRepeat (k + 1)).matrix =
      Matrix.unitaryTransport
        ((Register.cast (show n + k * n = (k + 1) * n by rw [Nat.succ_mul]; omega)).trans
          (Register.splitAdd n (k * n)))
        (Matrix.unitaryTensor p.matrix (p.parallelRepeat k).matrix) := by
  rw [parallelRepeat, matrix_cast]
  rfl

/-- Extend a program by a left block of untouched qubits. -/
def UnitaryProgram.extendLeft {n : Nat} (p : UnitaryProgram n) (m : Nat) :
    UnitaryProgram (m + n) := .par (.skip m) p

/-- Extend a program by a right block of untouched qubits. -/
def UnitaryProgram.extendRight {n : Nat} (p : UnitaryProgram n) (m : Nat) :
    UnitaryProgram (n + m) := .par p (.skip m)

/-- Pad a program to any larger register, preserving all original operand labels. -/
def UnitaryProgram.padTo {m : Nat} (p : UnitaryProgram m) (n : Nat) (hmn : m ≤ n) :
    UnitaryProgram n := (p.extendRight (n - m)).cast (by omega)

/-- Padding is exactly the tensor with an untouched right spectator register. -/
theorem UnitaryProgram.matrix_padTo {m : Nat} (p : UnitaryProgram m) (n : Nat) (hmn : m ≤ n) :
    (p.padTo n hmn).matrix = Matrix.unitaryTransport
      ((Register.cast (show m + (n - m) = n by omega)).trans (Register.splitAdd m (n - m)))
      (Matrix.unitaryTensor p.matrix 1) := by
  rw [padTo, matrix_cast]
  rfl

/-- A fresh coherent control preserves exact denotational equality. -/
theorem UnitaryProgram.control_congr {n : Nat} {p q : UnitaryProgram n}
    (h : p.matrix = q.matrix) : p.controlled.matrix = q.controlled.matrix := by
  simp only [matrix, h]

/-- Controlled sequence composes the controlled operands in the same execution order. -/
theorem UnitaryProgram.control_seq {n : Nat} (p q : UnitaryProgram n) :
    (UnitaryProgram.controlled (.seq p q)).matrix =
      (UnitaryProgram.seq p.controlled q.controlled).matrix := by
  simp only [matrix, ← Qubit.booleanControllize_mul, ← Matrix.unitaryTransport_mul]

/-- The false control branch is the identity on every basis amplitude. -/
theorem UnitaryProgram.control_false {n : Nat} (p : UnitaryProgram n) (a b : Register n) :
    p.controlled.matrix.val ((Register.splitSucc n).symm (false, a))
      ((Register.splitSucc n).symm (false, b)) = (1 : Matrix (Register n) _ ℂ) a b := by
  simp [matrix]

/-- The true control branch is exactly the original amplitude operator. -/
theorem UnitaryProgram.control_true {n : Nat} (p : UnitaryProgram n) (a b : Register n) :
    p.controlled.matrix.val ((Register.splitSucc n).symm (true, a))
      ((Register.splitSucc n).symm (true, b)) = p.matrix.val a b := by
  simp [matrix]

/-- Parallel execution factors on product basis assignments, including all off-diagonal entries. -/
theorem UnitaryProgram.par_apply {m n : Nat} (p : UnitaryProgram m) (q : UnitaryProgram n)
    (a b : Register m) (c d : Register n) :
    (p.par q).matrix.val ((Register.splitAdd m n).symm (a, c))
      ((Register.splitAdd m n).symm (b, d)) = p.matrix.val a b * q.matrix.val c d := by
  simp [matrix]

/-- Exact amplitude-level compute/uncompute law. -/
theorem UnitaryProgram.dagger_left_inverse {n : Nat} (p : UnitaryProgram n) :
    (p.seq p.dagger).matrix = 1 := by
  simp [matrix, matrix_dagger]

theorem UnitaryProgram.dagger_right_inverse {n : Nat} (p : UnitaryProgram n) :
    (p.dagger.seq p).matrix = 1 := by
  simp [matrix, matrix_dagger]

/-- Density semantics acts on all matrices, with no normalization or separability restriction. -/
noncomputable def UnitaryProgram.channel {n : Nat} (p : UnitaryProgram n) :
    MatrixMap (Register n) (Register n) ℂ := MatrixMap.conj p.matrix.val

/-- The unitary-program channel is completely positive. -/
theorem UnitaryProgram.channel_isCompletelyPositive {n : Nat} (p : UnitaryProgram n) :
    p.channel.IsCompletelyPositive := MatrixMap.congruence_CP p.matrix.val

/-- The unitary-program channel is trace preserving. -/
theorem UnitaryProgram.channel_isTracePreserving {n : Nat} (p : UnitaryProgram n) :
    p.channel.IsTracePreserving := by
  intro ρ
  change Matrix.trace (p.matrix.val * ρ * p.matrix.val.conjTranspose) = ρ.trace
  rw [Matrix.trace_mul_cycle]
  have hU : p.matrix.val.conjTranspose * p.matrix.val = 1 := p.matrix.2.1
  rw [hU, Matrix.one_mul]

end SQIR
