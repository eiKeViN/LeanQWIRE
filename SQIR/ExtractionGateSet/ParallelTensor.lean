/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Parallel
public import SQIR.UnitaryOps.NativeEmbedding
public import Mathlib.Algebra.BigOperators.Fin

/-! # Exact tensor semantics of the extracted parallel gate generator

The tensor power is defined independently of the generated native list.  The bridge
holds for arbitrary real U3 parameters and every register width, including width zero.
-/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

/-- Ordered tensor copies of a one-qubit operator on the full Boolean register. -/
noncomputable def Register.tensorRepeat (U : Matrix.unitaryGroup Bool ℂ) :
    (n : Nat) → Matrix.unitaryGroup (Register n) ℂ
  | 0 => 1
  | n + 1 => Matrix.unitaryTransport (Register.splitSucc n)
      (Matrix.unitaryTensor U (Register.tensorRepeat U n))

/-- Every amplitude is the product of the individual coordinate amplitudes. -/
theorem Register.tensorRepeat_apply (U : Matrix.unitaryGroup Bool ℂ) (n : Nat)
    (x y : Register n) :
    (Register.tensorRepeat U n).val x y = ∏ q : Fin n, U.val (x q) (y q) := by
  induction n with
  | zero => simp [tensorRepeat, Subsingleton.elim x y]
  | succ n ih =>
    simp only [tensorRepeat, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
      Register.splitSucc, Equiv.coe_fn_mk, ih, Fin.prod_univ_succ]

private theorem leading_complement {n : Nat} (x y : Register (n + 1)) :
    (fun j : {j : Fin (n + 1) // j ≠ 0} => x j.val) = (fun j => y j.val) ↔
      (fun j : Fin n => x j.succ) = (fun j => y j.succ) := by
  constructor
  · intro h
    funext j
    exact congrFun h ⟨j.succ, Fin.succ_ne_zero j⟩
  · intro h
    funext ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => exact congrFun h j

/-- The leading-coordinate insertion is a tensor with the spectator identity. -/
theorem Register.unitaryAt_zero {n : Nat} (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryAt (0 : Fin (n + 1)) U =
      Matrix.unitaryTransport (Register.splitSucc n) (Matrix.unitaryTensor U 1) := by
  apply Subtype.ext
  ext x y
  simp only [Matrix.unitaryAt_apply, Matrix.unitaryTransport_apply,
    Matrix.unitaryTensor_apply, Register.splitSucc, Equiv.coe_fn_mk,
    Matrix.UnitaryGroup.one_val, Matrix.one_apply, leading_complement]

private theorem successor_complement {n : Nat} (q : Fin n) (x y : Register (n + 1)) :
    (fun j : {j : Fin (n + 1) // j ≠ q.succ} => x j.val) = (fun j => y j.val) ↔
      x 0 = y 0 ∧
        (fun j : {j : Fin n // j ≠ q} => x j.val.succ) = (fun j => y j.val.succ) := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, (Fin.succ_ne_zero q).symm⟩,
      funext fun j => congrFun h ⟨j.val.succ, by simpa using j.property⟩⟩
  · rintro ⟨h0,hr⟩
    funext ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hr ⟨j, by simpa using hj⟩

/-- A shifted local operation leaves the fresh leading coordinate unchanged. -/
theorem Register.unitaryAt_succ {n : Nat} (q : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryAt q.succ U = Matrix.unitaryTransport (Register.splitSucc n)
      (Matrix.unitaryTensor 1 (Matrix.unitaryAt q U)) := by
  apply Subtype.ext
  ext x y
  simp only [Matrix.unitaryAt_apply, Matrix.unitaryTransport_apply,
    Matrix.unitaryTensor_apply, Register.splitSucc, Equiv.coe_fn_mk,
    Matrix.UnitaryGroup.one_val, Matrix.one_apply, successor_complement]
  by_cases h0 : x 0 = y 0 <;>
    by_cases hr : (fun j : {j : Fin n // j ≠ q} => x j.val.succ) =
      (fun j => y j.val.succ) <;> simp [h0,hr]

private noncomputable def localSequence {n : Nat} (U : Matrix.unitaryGroup Bool ℂ)
    (qs : List (Fin n)) : Matrix.unitaryGroup (Register n) ℂ :=
  qs.foldr (fun q rest => rest * Matrix.unitaryAt q U) 1

private theorem localSequence_succ {n : Nat} (U : Matrix.unitaryGroup Bool ℂ)
    (qs : List (Fin n)) :
    localSequence U (qs.map Fin.succ) = Matrix.unitaryTransport (Register.splitSucc n)
      (Matrix.unitaryTensor 1 (localSequence U qs)) := by
  induction qs with
  | nil => simp [localSequence]
  | cons q qs ih =>
    simp only [List.map_cons, localSequence, List.foldr_cons] at ih ⊢
    rw [ih, Register.unitaryAt_succ, ← Matrix.unitaryTransport_mul,
      ← Matrix.unitaryTensor_mul, one_mul]

private theorem localSequence_finRange (U : Matrix.unitaryGroup Bool ℂ) (n : Nat) :
    localSequence U (List.finRange n) = Register.tensorRepeat U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ]
    change localSequence U ((List.finRange n).map Fin.succ) * Matrix.unitaryAt 0 U = _
    rw [localSequence_succ, Register.unitaryAt_zero, ← Matrix.unitaryTransport_mul,
      ← Matrix.unitaryTensor_mul, one_mul, mul_one, ih]
    rfl

namespace Extraction

/-- The actual source one-qubit operator for an arity-one extraction constructor. -/
noncomputable def Gate.oneQubit : Gate 1 → Matrix.unitaryGroup Bool ℂ
  | .x => qubitUnitary (Qubit.U3 Real.pi 0 Real.pi)
  | .h => qubitUnitary (Qubit.U3 (Real.pi / 2) 0 Real.pi)
  | .u1 a => qubitUnitary (Qubit.U3 0 0 a)
  | .u2 phi lam => qubitUnitary (Qubit.U3 (Real.pi / 2) phi lam)
  | .u3 theta phi lam => qubitUnitary (Qubit.U3 theta phi lam)

@[simp] theorem singleNative_matrix {n : Nat} (g : Gate 1) (q : Fin n) :
    (singleNative g q).matrix = Matrix.unitaryAt q g.oneQubit := by cases g <;> rfl

private theorem native_parallelList_matrix {n : Nat} (g : Gate 1) (qs : List (Fin n)) :
    NativeCircuit.matrix (qs.map (singleNative g)) = localSequence g.oneQubit qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons, NativeCircuit.matrix_cons,
      singleNative_matrix, localSequence, List.foldr_cons, ih]

/-- Every checked npar constructor denotes its independent tensor power, with exact phase. -/
theorem Checked.npar_matrix_tensor (n : Nat) (g : Gate 1) :
    (Checked.npar n g).matrix = Register.tensorRepeat g.oneQubit n := by
  rw [Checked.matrix, Checked.npar, Checked.lower_parallelList,
    native_parallelList_matrix, localSequence_finRange]

/-- The bridge specifies arbitrary amplitudes, rather than only computational-basis outputs. -/
theorem Checked.npar_matrix_apply (n : Nat) (g : Gate 1) (x y : Register n) :
    (Checked.npar n g).matrix.val x y = ∏ q : Fin n, g.oneQubit.val (x q) (y q) := by
  rw [Checked.npar_matrix_tensor, Register.tensorRepeat_apply]

/-- The losslessly checked source generator has the same tensor semantics. -/
theorem nparSource_denote_tensor (n : Nat) (g : Gate 1) :
    Source.denote n (nparSource n g) = some (Register.tensorRepeat g.oneQubit n) := by
  rw [nparSource_denote, native_parallelList_matrix, localSequence_finRange]

/-- The named Hadamard generator is exactly the tensor power of the physical Hadamard. -/
theorem Checked.npar_hadamard (n : Nat) :
    (Checked.npar n .h).matrix = Register.tensorRepeat (qubitUnitary Qubit.H) n := by
  simpa [Gate.oneQubit, Qubit.U3_H] using Checked.npar_matrix_tensor n .h

end Extraction
end SQIR
