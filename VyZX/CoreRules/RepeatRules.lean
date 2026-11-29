/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.StackSemantics
public import VyZX.CoreRules.Wires

/-! # Repeated diagrams and Hadamard pullthrough

The two source repetition operations agree after their explicit width transports.
Tensor powers preserve composition including their zero-fold case. Hadamard
pullthrough retains arbitrary rectangular boundaries, including empty registers.
-/
@[expose] public section
namespace VyZX
open scoped Matrix

/-- Repeated one-wire diagrams agree even as syntax after the multiplication-width cast. -/
theorem ZX.nStack1_eq_cast_nStack (d : ZX 1 1) (k : Nat) :
    d.nStack1 k = (d.nStack k).cast (Nat.mul_one k) (Nat.mul_one k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nStack1_succ, nStack_succ, cast_cast, ih]
    have hs := cast_stack d (d.nStack k) rfl rfl (Nat.mul_one k) (Nat.mul_one k)
    simp only [cast_rfl] at hs
    rw [hs, cast_cast]

/-- The reverse bridge retains the source's explicit `k * 1` boundary expression. -/
theorem ZX.nStack_eq_cast_nStack1 (d : ZX 1 1) (k : Nat) :
    d.nStack k = (d.nStack1 k).cast (Nat.mul_one k).symm (Nat.mul_one k).symm := by
  rw [nStack1_eq_cast_nStack, cast_cast]
  rfl

/-- Tensor powers preserve matrix multiplication, with the empty product equal to identity. -/
theorem tensorPower_mul (A B : Operator 1 1) (k : Nat) :
    tensorPower (A * B) k = tensorPower A k * tensorPower B k := by
  induction k with
  | zero => simp [tensorPower]
  | succ k ih =>
    simp only [tensorPower, ih, Matrix.submatrix_mul_equiv, tensor_mul]

/-- Repetition respects execution-order composition at every repetition count. -/
theorem ZX.nStack1_compose (d e : ZX 1 1) (k : Nat) :
    Exact ((d.compose e).nStack1 k) ((d.nStack1 k).compose (e.nStack1 k)) := by
  simp only [Exact, denote_nStack1, denote_compose, tensorPower_mul]

/-- Rectangular tensor powers also preserve every matching composition. -/
theorem tensorPowerRect_mul {n m p : Nat} (A : Operator m p) (B : Operator n m)
    (k : Nat) :
    tensorPowerRect (A * B) k = tensorPowerRect A k * tensorPowerRect B k := by
  induction k with
  | zero =>
    ext y x
    change (1 : ℂ) = ∑ _ : SQIR.Register (0 * m), (1 : ℂ) * 1
    simp only [Nat.zero_mul, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, one_smul]
  | succ k ih =>
    simp only [tensorPowerRect, ih, Matrix.submatrix_mul_equiv, tensor_mul]

/-- The general repeated-stack operation is a composition homomorphism as well. -/
theorem ZX.nStack_compose {n m p : Nat} (d : ZX n m) (e : ZX m p) (k : Nat) :
    Exact ((d.compose e).nStack k) ((d.nStack k).compose (e.nStack k)) := by
  simp only [Exact, denote_nStack, denote_compose, tensorPowerRect_mul]

/-- Repeating normalized Hadamards and then repeating them again cancels exactly. -/
theorem ZX.nStack1_box_compose (k : Nat) :
    Exact ((box.nStack1 k).compose (box.nStack1 k)) (wire.nStack1 k) := by
  simp only [Exact, denote_compose, denote_nStack1_box, denote_nStack1_wire, hadamards_sq]

/-- Input Hadamards pass through an arbitrary rectangular graph by exchanging colors. -/
theorem ZX.boxes_pullthrough {n m : Nat} (d : ZX n m) :
    Exact ((box.nStack1 n).compose d) (d.colorSwap.compose (box.nStack1 m)) := by
  rw [Exact, denote_compose, denote_compose, denote_nStack1_box, denote_nStack1_box,
    denote_colorSwap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamards_sq,
    Matrix.one_mul]

/-- The reflected Hadamard pullthrough has the same unrestricted boundary contract. -/
theorem ZX.boxes_pullthrough_right {n m : Nat} (d : ZX n m) :
    Exact (d.compose (box.nStack1 m)) ((box.nStack1 n).compose d.colorSwap) := by
  rw [Exact, denote_compose, denote_compose, denote_nStack1_box, denote_nStack1_box,
    denote_colorSwap, Matrix.mul_assoc, hadamards_sq, Matrix.mul_one]

end VyZX
