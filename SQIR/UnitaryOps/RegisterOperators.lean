/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.RegisterSplit
public import SQIR.UnitarySem.Basic
public import ForMathlib.LinearAlgebra.Matrix.UnitaryTransport

/-! # Inserting operators at an ordered pair of register coordinates -/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

/-- Insert a two-qubit operator, preserving every spectator coordinate. -/
def Register.unitaryPair {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (U : Matrix.unitaryGroup (Bool × Bool) ℂ) : Matrix.unitaryGroup (Register n) ℂ :=
  Matrix.unitaryTransport (Register.splitPair c t hct) (Matrix.unitaryTensor U 1)

@[simp] theorem Register.unitaryPair_mul {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (U V : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    Register.unitaryPair c t hct (U * V) =
      Register.unitaryPair c t hct U * Register.unitaryPair c t hct V := by
  unfold Register.unitaryPair
  rw [← Matrix.unitaryTransport_mul, ← Matrix.unitaryTensor_mul, one_mul]

private theorem outside_target_eq {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (x y : Register n) :
    (fun q : {q : Fin n // q ≠ t} => x q) = (fun q : {q : Fin n // q ≠ t} => y q) ↔
      x c = y c ∧ (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => x q) = (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => y q) := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨c, hct⟩, funext fun q => congrFun h ⟨q, q.property.2⟩⟩
  · rintro ⟨hc, hr⟩
    funext q
    by_cases hq : (q : Fin n) = c
    · simpa [hq] using hc
    · exact congrFun hr ⟨q, hq, q.property⟩

private theorem outside_control_eq {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (x y : Register n) :
    (fun q : {q : Fin n // q ≠ c} => x q) = (fun q : {q : Fin n // q ≠ c} => y q) ↔
      x t = y t ∧ (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => x q) = (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => y q) := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨t, hct.symm⟩, funext fun q => congrFun h ⟨q, q.property.1⟩⟩
  · rintro ⟨ht, hr⟩
    funext q
    by_cases hq : (q : Fin n) = t
    · simpa [hq] using ht
    · exact congrFun hr ⟨q, q.property, hq⟩

/-- Pair insertion of an identity-control tensor is the ordinary target-coordinate operator. -/
theorem Register.unitaryPair_target {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (U : Matrix.unitaryGroup Bool ℂ) :
    Register.unitaryPair c t hct (Matrix.unitaryTensor 1 U) = Matrix.unitaryAt t U := by
  apply Subtype.ext
  ext x y
  simp only [Register.unitaryPair, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Register.splitPair, Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val, Matrix.one_apply,
    Matrix.unitaryAt_apply, outside_target_eq c t hct x y]
  by_cases hc : x c = y c <;>
    by_cases hr : (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => x q) = (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => y q) <;>
    simp [hc, hr]

/-- Pair insertion of a control-coordinate operator fixes the target and all spectators. -/
theorem Register.unitaryPair_control {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (U : Matrix.unitaryGroup Bool ℂ) :
    Register.unitaryPair c t hct (Matrix.unitaryTensor U 1) = Matrix.unitaryAt c U := by
  apply Subtype.ext
  ext x y
  simp only [Register.unitaryPair, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Register.splitPair, Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val, Matrix.one_apply,
    Matrix.unitaryAt_apply, outside_control_eq c t hct x y]
  by_cases ht : x t = y t <;>
    by_cases hr : (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => x q) = (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => y q) <;>
    simp [ht, hr]

/-- Pair insertion of controlled X is the actual indexed CNOT permutation. -/
theorem Register.unitaryPair_cnot {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    Register.unitaryPair c t hct (Qubit.booleanControllize (qubitUnitary Qubit.X)) =
      Matrix.unitaryPerm (Register.cnot c t hct) := by
  have heq (x y : Register n) : (Register.cnot c t hct).symm x = y ↔
      x c = y c ∧ (x t ^^ x c) = y t ∧
        (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => x q) =
          (fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => y q) := by
    rw [← (Register.splitPair c t hct).injective.eq_iff]
    have hs : Register.splitPair c t hct ((Register.cnot c t hct).symm x) =
        ((x c, x t ^^ x c), fun q : {q : Fin n // q ≠ c ∧ q ≠ t} => x q) := by
      apply Prod.ext
      · simp [Register.splitPair, Register.cnot, hct]
      · funext q
        simp [Register.splitPair, Register.cnot, q.property.2]
    rw [hs]
    simp [Register.splitPair, and_assoc]
  apply Subtype.ext
  ext x y
  simp only [Register.unitaryPair, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Register.splitPair, Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val, Matrix.one_apply,
    Matrix.unitaryPerm_apply, heq]
  cases hc : x c <;> cases hd : y c <;> cases ht : x t <;> cases hu : y t <;>
    simp [qubitUnitary, Qubit.X, finTwoEquiv]

private theorem fresh_pair_rest_eq {n : Nat} (q : Fin n) (x y : Register (n + 1)) :
    (fun j : {j : Fin (n + 1) // j ≠ 0 ∧ j ≠ q.succ} => x j) =
      (fun j : {j : Fin (n + 1) // j ≠ 0 ∧ j ≠ q.succ} => y j) ↔
    (fun j : {j : Fin n // j ≠ q} => x j.val.succ) =
      (fun j : {j : Fin n // j ≠ q} => y j.val.succ) := by
  constructor
  · intro h
    funext j
    exact congrFun h ⟨j.val.succ, Fin.succ_ne_zero _, by simpa using j.property⟩
  · intro h
    funext j
    rcases j with ⟨j, h0, hq⟩
    cases j using Fin.cases with
    | zero => exact (h0 rfl).elim
    | succ i => exact congrFun h ⟨i, by simpa using hq⟩

/-- Pair control at a fresh leading wire is the full-register coherent control interface. -/
theorem Register.unitaryPair_controlled_succ {n : Nat} (q : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    Register.unitaryPair 0 q.succ (Fin.succ_ne_zero q).symm (Qubit.booleanControllize U) =
      Matrix.unitaryTransport (Register.splitSucc n)
        (Qubit.booleanControllize (Matrix.unitaryAt q U)) := by
  apply Subtype.ext
  ext x y
  have hr := fresh_pair_rest_eq q x y
  have ht : (fun j : Fin n => x j.succ) = (fun j : Fin n => y j.succ) ↔
      x q.succ = y q.succ ∧
        (fun j : {j : Fin n // j ≠ q} => x j.val.succ) =
          (fun j : {j : Fin n // j ≠ q} => y j.val.succ) := by
    rw [← (Equiv.funSplitAt q Bool).injective.eq_iff]
    simp only [Equiv.funSplitAt, Equiv.piSplitAt, Equiv.coe_fn_mk, Prod.mk.injEq]
  simp only [Register.unitaryPair, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Register.splitPair, Register.splitSucc, Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val,
    Matrix.one_apply, hr]
  cases hx : x 0 <;> cases hy : y 0
  · simp only [Qubit.booleanControllize_false_false, Matrix.one_apply, ht]
    by_cases hq : x q.succ = y q.succ <;>
      by_cases hrest : (fun j : {j : Fin n // j ≠ q} => x j.val.succ) =
        (fun j : {j : Fin n // j ≠ q} => y j.val.succ) <;> simp [hq, hrest]
  · simp
  · simp
  · simp only [Qubit.booleanControllize_true_true, Matrix.unitaryAt_apply]

end SQIR
