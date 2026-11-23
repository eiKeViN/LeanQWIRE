/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.Basic
public import SQIR.UnitaryOps.NativeLowering
public import SQIR.ExtractionGateSet.ParallelTensor
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.BigOperators.Fin

/-! # Physical quantum Fourier transform

The source is `examples/examples/QPE.v` at inQWIRE/SQIR revision
`134fb942265091baa3e3972f78f72da41827351f`. Controlled phases are actual
five-instruction U3/CNOT decompositions. Registers use explicit big-endian binary values.
-/

@[expose] public section
namespace SQIR.Examples.QFT
open scoped BigOperators
open Decompositions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Big-endian integer value of a Boolean register. -/
def value : {n : Nat} → Register n → Nat
  | 0, _ => 0
  | n+1, x => (if x 0 then 2^n else 0) + value (fun q => x q.succ)

/-- Every intrinsic register assignment denotes a genuine n-bit integer. -/
theorem value_lt_pow {n : Nat} (x : Register n) : value x < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have ht := ih (fun q => x q.succ)
    cases h : x 0 <;> simp [value, h, pow_succ] <;> omega

/-- Integer value with reversed bit significance. -/
def reverseValue : {n : Nat} → Register n → Nat
  | 0, _ => 0
  | _n+1, x => (if x 0 then 1 else 0) + 2 * reverseValue (fun q => x q.succ)

/-- Normalization per Hadamard. -/
noncomputable def root : ℂ := 1 / Real.sqrt 2

/-- The conventional Fourier phase, measured in full turns. -/
noncomputable def turn (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_add (a b : ℝ) : turn (a+b) = turn a * turn b := by
  simp [turn, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem turn_nat (a : Nat) : turn a = 1 := by
  unfold turn
  convert Complex.exp_nat_mul_two_pi_mul_I a using 1; push_cast; ring

/-- A controlled-rotation cascade targeting coordinate zero. -/
noncomputable def rotations (n : Nat) : UnitaryProgram (n+1) :=
  (List.finRange n).foldr (fun q rest =>
    .seq (CU1 (Real.pi / 2^(q.val+1)) q.succ 0 (Fin.succ_ne_zero q)).toProgram rest)
      (.skip (n+1))

/-- Add a spectator coordinate at the front of a real instruction program. -/
def tailProgram {n : Nat} (p : UnitaryProgram n) : UnitaryProgram (n+1) :=
  (UnitaryProgram.par (.skip 1) p).cast (by omega)

/-- The source H/controlled-phase/tail recursion, before output reversal. -/
noncomputable def circuit : (n : Nat) → UnitaryProgram n
  | 0 => .skip 0
  | n+1 => .seq (.H 0) (.seq (rotations n) (tailProgram (circuit n)))

@[simp] theorem cast_basis {m n : Nat} (h : m = n) (x : Register n) (q : Fin m) :
    Register.cast h x q = x (q.cast h) := by subst n; rfl

/-- Tensoring with an untouched leading coordinate, expressed in actual register coordinates. -/
theorem tailProgram_entry {n : Nat} (p : UnitaryProgram n) (x y : Register (n+1)) :
    (tailProgram p).matrix.val y x =
      (if y 0 = x 0 then 1 else 0) *
        p.matrix.val (fun q => y q.succ) (fun q => x q.succ) := by
  simp only [tailProgram, UnitaryProgram.matrix_cast, Matrix.unitaryTransport_apply,
    UnitaryProgram.matrix, Matrix.unitaryTensor_apply, Matrix.UnitaryGroup.one_val,
    Matrix.one_apply]
  have hs (z : Register (n+1)) :
      Register.splitAdd 1 n (Register.cast (show 1+n=n+1 by omega) z) =
        ((fun _ : Fin 1 => z 0), (fun q => z q.succ)) := by
    apply Prod.ext
    · funext q
      simp only [Register.splitAdd_left, cast_basis]
      have hq : q = 0 := Subsingleton.elim _ _
      subst q
      rfl
    · funext q
      simp only [Register.splitAdd_right, cast_basis]
      congr 1
      apply Fin.ext
      simp [Fin.natAdd, Fin.succ, Nat.add_comm]
  rw [hs, hs]
  have he : (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => x 0) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext (fun _ => h)⟩
  simp only [he]

/-- Total controlled phase accumulated by the literal rotation cascade. -/
noncomputable def rotationPhase {n : Nat} (x : Register (n+1)) : ℂ :=
  ∏ q : Fin n, if x q.succ && x 0 then phaseFactor (Real.pi / 2^(q.val+1)) else 1

private theorem rotations_list_matrix {n : Nat} (qs : List (Fin n)) :
    (qs.foldr (fun q rest => UnitaryProgram.seq
      (CU1 (Real.pi / 2^(q.val+1)) q.succ 0 (Fin.succ_ne_zero q)).toProgram rest)
      (.skip (n+1))).matrix.val =
        Matrix.diagonal (fun x => (qs.map (fun q =>
          if x q.succ && x 0 then phaseFactor (Real.pi / 2^(q.val+1)) else 1)).prod) := by
  induction qs with
  | nil => simp [Matrix.diagonal_one, UnitaryProgram.matrix]
  | cons q qs ih =>
    simp only [List.foldr_cons, UnitaryProgram.matrix, NativeCircuit.toProgram_matrix,
      Matrix.UnitaryGroup.mul_val, ih, CU1_diagonal, Matrix.diagonal_mul_diagonal,
      List.map_cons, List.prod_cons]
    congr 1
    funext x
    ring

/-- The physical controlled phases are diagonal on the entire register. -/
theorem rotations_matrix (n : Nat) :
    (rotations n).matrix.val = Matrix.diagonal (@rotationPhase n) := by
  rw [rotations, rotations_list_matrix]
  congr 1

/-- Exact recursion for each emitted Fourier amplitude. -/
theorem circuit_entry_succ (n : Nat) (x y : Register (n+1)) :
    (circuit (n+1)).matrix.val y x =
      (qubitUnitary Qubit.H).val (y 0) (x 0) *
      rotationPhase (Fin.cons (y 0) (fun q => x q.succ)) *
      (circuit n).matrix.val (fun q => y q.succ) (fun q => x q.succ) := by
  change (((tailProgram (circuit n)).matrix.val * (rotations n).matrix.val *
    (Matrix.unitaryAt 0 (qubitUnitary (Qubit.U3 (Real.pi / 2) 0 Real.pi))).val) :
      Matrix (Register (n+1)) (Register (n+1)) ℂ) y x = _
  rw [Qubit.U3_H, rotations_matrix, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  rw [← (Register.splitSucc n).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Register.splitSucc, Equiv.coe_fn_symm_mk]
  simp_rw [tailProgram_entry, Register.unitaryAt_zero]
  simp only [Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Register.splitSucc, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
    Matrix.UnitaryGroup.one_val, Matrix.one_apply]
  simp only [mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hcons (b : Bool) (z : Register n) :
      (fun i => Fin.cases b z i) = Fin.cons b z := by
    funext i
    refine Fin.cases ?_ (fun q => ?_) i <;> rfl
  rw [hcons]
  ring

/-- The binary fraction represented by a register, independently of a circuit. -/
noncomputable def fraction {n : Nat} (x : Register n) : ℝ :=
  ∑ q : Fin n, if x q then 1 / 2^(q.val+1) else 0

theorem fraction_succ {n : Nat} (x : Register (n+1)) :
    fraction x = ((if x 0 then 1 else 0) + fraction (fun q => x q.succ)) / 2 := by
  rw [fraction, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
  rw [add_div, fraction, Finset.sum_div]
  congr 1
  · cases x 0 <;> norm_num
  · apply Finset.sum_congr rfl
    intro q _
    cases x q.succ <;> simp [pow_succ, mul_assoc]; ring

theorem fraction_value {n : Nat} (x : Register n) : fraction x = (value x : ℝ) / 2^n := by
  induction n with
  | zero => simp [fraction, value]
  | succ n ih =>
    rw [fraction_succ, ih]
    cases h : x 0 <;> simp [value, h, pow_succ] <;> field_simp

theorem turn_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    turn (∑ a ∈ s, f a) = ∏ a ∈ s, turn (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, turn_add, ih]

/-- The literal controlled-rotation word realizes the binary fractional phase. -/
theorem rotationPhase_value {n : Nat} (x : Register (n+1)) :
    rotationPhase x = if x 0 then turn ((value (fun q => x q.succ) : ℝ) / 2^(n+1)) else 1 := by
  cases h : x 0
  · simp [rotationPhase, h]
  · simp only [h, ↓reduceIte, rotationPhase, Bool.and_true]
    rw [show (value (fun q => x q.succ) : ℝ) / 2^(n+1) =
      fraction (fun q => x q.succ) / 2 by rw [fraction_value, pow_succ, div_div]]
    rw [fraction, Finset.sum_div, turn_sum]
    apply Finset.prod_congr rfl
    intro q _
    cases hq : x q.succ
    · simp
    · simp only [↓reduceIte]
      unfold phaseFactor turn
      congr 1
      push_cast
      congr 1
      field_simp

@[simp] theorem turn_half : turn (1/2) = -1 := by
  unfold turn
  convert Complex.exp_pi_mul_I using 1; push_cast; ring

private theorem hadamard_entry (a b : Bool) :
    (qubitUnitary Qubit.H).val a b = root * turn ((if a && b then 1 else 0) / 2) := by
  cases a <;> cases b <;> norm_num [qubitUnitary, Qubit.H, finTwoEquiv, root, turn_half]

/-- Fourier amplitudes before reversal. The output uses reversed binary significance. -/
theorem matrix_entry (n : Nat) (x y : Register n) :
    (circuit n).matrix.val y x = root^n * turn ((value x : ℝ) * reverseValue y / 2^n) := by
  induction n with
  | zero => simp [circuit, UnitaryProgram.matrix, value, reverseValue, Subsingleton.elim y x]
  | succ n ih =>
    rw [circuit_entry_succ, hadamard_entry, rotationPhase_value, ih]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have ha : (value x : ℝ) * reverseValue y / 2^(n+1) =
        ((if y 0 && x 0 then 1 else 0) / 2 +
          (if y 0 then (value (fun q => x q.succ) : ℝ) / 2^(n+1) else 0)) +
        (value (fun q => x q.succ) : ℝ) * reverseValue (fun q => y q.succ) / 2^n +
        (if x 0 then (reverseValue (fun q => y q.succ) : ℝ) else 0) := by
      cases hx : x 0 <;> cases hy : y 0 <;>
        simp [value, reverseValue, hx, hy, pow_succ] <;> field_simp <;> ring
    rw [ha, turn_add, turn_add, turn_add]
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp [turn_nat, pow_succ] <;> ring

/-- The native compiler preserves every Fourier amplitude, without dropping scalar phase. -/
theorem native_entry (n : Nat) (x y : Register n) :
    (circuit n).lower.matrix.val y x = root^n * turn ((value x : ℝ) * reverseValue y / 2^n) := by
  rw [UnitaryProgram.lower_correct, matrix_entry]

end SQIR.Examples.QFT
