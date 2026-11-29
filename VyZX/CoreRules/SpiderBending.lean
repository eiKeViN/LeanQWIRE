/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderGeometry

/-! # Exact compact wrapping and cap absorption of spiders -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem ZX.zSpider_wrap_state_left (n m : Nat) (α : ℝ) :
    ((pairState n).compose ((wires n).stack (zSpider n m α))).denote =
      (zSpider 0 (n + m) α).denote := zSpider_procToState n m α

theorem ZX.zSpider_wrap_state_right (n m : Nat) (α : ℝ) :
    ((pairState n).compose ((zSpider n m α).stack (wires n))).denote =
      (zSpider 0 (m + n) α).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_pairState,
    denote_zSpider, tensor_mul_vectorize, Matrix.one_mul, zSpiderMatrix_transpose]
  exact vectorize_zSpider m n α

theorem ZX.zSpider_wrap_effect_right (n m : Nat) (α : ℝ) :
    (((zSpider n m α).stack (wires m)).compose (pairEffect m)).denote =
      (zSpider (n + m) 0 α).denote := by
  have h := congrArg Matrix.transpose (zSpider_wrap_state_right m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, pairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_zSpider, denote_wires,
    Matrix.transpose_one, zSpiderMatrix_transpose] using h

theorem ZX.zSpider_wrap_effect_left (n m : Nat) (α : ℝ) :
    (((wires m).stack (zSpider n m α)).compose (pairEffect m)).denote =
      (zSpider (m + n) 0 α).denote := by
  have h := congrArg Matrix.transpose (zSpider_wrap_state_left m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, pairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_zSpider, denote_wires,
    Matrix.transpose_one, zSpiderMatrix_transpose] using h

theorem ZX.zSpider_wrap_nested_state_left (n m : Nat) (α : ℝ) :
    ((nestedPairState n).compose ((wires n).stack (zSpider n m α))).denote =
      (zSpider 0 (n + m) α).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_nestedPairState,
    denote_zSpider, tensor_mul_vectorize, Matrix.transpose_one, Matrix.mul_one]
  change vectorize (zSpiderMatrix n m α *
    wireEquivalenceMatrix (Fin.revPerm : Equiv.Perm (Fin n))) = _
  rw [zSpider_wireEquivalenceMatrix (Fin.revPerm : Equiv.Perm (Fin n))]
  exact vectorize_zSpider n m α

theorem ZX.zSpider_wrap_nested_state_right (n m : Nat) (α : ℝ) :
    ((nestedPairState n).compose ((zSpider n m α).stack (wires n))).denote =
      (zSpider 0 (m + n) α).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_nestedPairState,
    denote_zSpider, tensor_mul_vectorize, Matrix.one_mul, zSpiderMatrix_transpose]
  change vectorize (wireEquivalenceMatrix (Fin.revPerm : Equiv.Perm (Fin n)) *
    zSpiderMatrix m n α) = _
  rw [wireEquivalenceMatrix_zSpider (Fin.revPerm : Equiv.Perm (Fin n))]
  exact vectorize_zSpider m n α

theorem ZX.zSpider_wrap_nested_effect_right (n m : Nat) (α : ℝ) :
    (((zSpider n m α).stack (wires m)).compose (nestedPairEffect m)).denote =
      (zSpider (n + m) 0 α).denote := by
  have h := congrArg Matrix.transpose (zSpider_wrap_nested_state_right m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, nestedPairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_zSpider, denote_wires,
    Matrix.transpose_one, zSpiderMatrix_transpose] using h

theorem ZX.zSpider_wrap_nested_effect_left (n m : Nat) (α : ℝ) :
    (((wires m).stack (zSpider n m α)).compose (nestedPairEffect m)).denote =
      (zSpider (m + n) 0 α).denote := by
  have h := congrArg Matrix.transpose (zSpider_wrap_nested_state_left m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, nestedPairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_zSpider, denote_wires,
    Matrix.transpose_one, zSpiderMatrix_transpose] using h

private theorem split_constant_eq {p q : Nat} (x : Register (p + q)) (b : Bool) :
    (Register.splitAdd p q x).1 = constant p b ∧
      (Register.splitAdd p q x).2 = constant q b ↔ x = constant (p + q) b := by
  constructor
  · intro h
    apply (Register.splitAdd p q).injective
    exact Prod.ext h.1 h.2
  · intro h
    subst x
    exact ⟨rfl, rfl⟩

private theorem split_constant (p q : Nat) (b : Bool) :
    Register.splitAdd p q (constant (p + q) b) = (constant p b, constant q b) := rfl

private theorem cap_middle_constant (p q : Nat) (b : Bool)
    (y : Register (p + (0 + q))) :
    tensor (1 : Operator p p) (tensor capMatrix (1 : Operator q q)) y
      (constant (p + (2 + q)) b) = if y = constant (p + (0 + q)) b then 1 else 0 := by
  have hcap (x : Register 0) : capMatrix x (constant 2 b) = 1 := by
    simp [capMatrix, cupMatrix, constant]
  simp only [tensor_apply, split_constant, Matrix.one_apply,
    hcap, one_mul]
  have h : (Register.splitAdd 0 q ((Register.splitAdd p (0 + q) y).2)).2 = constant q b ↔
      (Register.splitAdd p (0 + q) y).2 = constant (0 + q) b := by
    have hc := split_constant_eq ((Register.splitAdd p (0 + q) y).2) b
    simpa only [eq_iff_true_of_subsingleton, true_and] using hc
  have hc := split_constant_eq y b
  simp only [← hc, ← h]
  split_ifs <;> simp_all

/-- Removing an internal cup at any spectator offset retains the complete spider amplitude. -/
theorem zSpider_cap_absorb (n p q : Nat) (α : ℝ) :
    tensor (1 : Operator p p) (tensor capMatrix (1 : Operator q q)) *
      zSpiderMatrix n (p + (2 + q)) α = zSpiderMatrix n (p + (0 + q)) α := by
  ext y x
  rw [mul_zSpiderMatrix, cap_middle_constant, cap_middle_constant]
  simp only [zSpiderMatrix]
  split_ifs <;> simp_all

/-- The dual insertion of a compact pair is the same input-leg absorption rule. -/
theorem zSpider_cup_absorb (m p q : Nat) (α : ℝ) :
    zSpiderMatrix (p + (2 + q)) m α *
      tensor (1 : Operator p p) (tensor cupMatrix (1 : Operator q q)) =
      zSpiderMatrix (p + (0 + q)) m α := by
  have h := congrArg Matrix.transpose (zSpider_cap_absorb m p q α)
  simpa only [Matrix.transpose_mul, tensor_transpose, zSpiderMatrix_transpose,
    capMatrix_transpose, Matrix.transpose_one] using h

theorem ZX.zSpider_cap_absorb (n p q : Nat) (α : ℝ) :
    ((zSpider n (p + (2 + q)) α).compose
      ((wires p).stack (cap.stack (wires q)))).denote =
      (zSpider n (p + (0 + q)) α).denote := by
  simpa only [denote_compose, denote_stack, denote_cap, denote_wires, denote_zSpider]
    using _root_.VyZX.zSpider_cap_absorb n p q α

theorem ZX.xSpider_cap_absorb (n p q : Nat) (α : ℝ) :
    ((xSpider n (p + (2 + q)) α).compose
      ((wires p).stack (cap.stack (wires q)))).denote =
      (xSpider n (p + (0 + q)) α).denote := by
  have h : Exact ((zSpider n (p + (2 + q)) α).compose
      ((wires p).stack (cap.stack (wires q)))) (zSpider n (p + (0 + q)) α) :=
    zSpider_cap_absorb n p q α
  simpa only [Exact, colorSwap, wires_colorSwap] using h.colorSwap

theorem ZX.zSpider_cup_absorb (m p q : Nat) (α : ℝ) :
    (((wires p).stack (cup.stack (wires q))).compose
      (zSpider (p + (2 + q)) m α)).denote =
      (zSpider (p + (0 + q)) m α).denote := by
  simpa only [denote_compose, denote_stack, denote_cup, denote_wires, denote_zSpider]
    using _root_.VyZX.zSpider_cup_absorb m p q α

theorem ZX.xSpider_cup_absorb (m p q : Nat) (α : ℝ) :
    (((wires p).stack (cup.stack (wires q))).compose
      (xSpider (p + (2 + q)) m α)).denote =
      (xSpider (p + (0 + q)) m α).denote := by
  have h : Exact (((wires p).stack (cup.stack (wires q))).compose
      (zSpider (p + (2 + q)) m α)) (zSpider (p + (0 + q)) m α) :=
    zSpider_cup_absorb m p q α
  simpa only [Exact, colorSwap, wires_colorSwap] using h.colorSwap

theorem ZX.xSpider_wrap_state_left (n m : Nat) (α : ℝ) :
    ((pairState n).compose ((wires n).stack (xSpider n m α))).denote =
      (xSpider 0 (n + m) α).denote := xSpider_procToState n m α

theorem ZX.xSpider_wrap_state_right (n m : Nat) (α : ℝ) :
    ((pairState n).compose ((xSpider n m α).stack (wires n))).denote =
      (xSpider 0 (m + n) α).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_pairState,
    denote_xSpider, tensor_mul_vectorize, Matrix.one_mul, xSpiderMatrix_transpose]
  exact vectorize_xSpider m n α

theorem ZX.xSpider_wrap_effect_right (n m : Nat) (α : ℝ) :
    (((xSpider n m α).stack (wires m)).compose (pairEffect m)).denote =
      (xSpider (n + m) 0 α).denote := by
  have h := congrArg Matrix.transpose (xSpider_wrap_state_right m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, pairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_xSpider, denote_wires,
    Matrix.transpose_one, xSpiderMatrix_transpose] using h

theorem ZX.xSpider_wrap_effect_left (n m : Nat) (α : ℝ) :
    (((wires m).stack (xSpider n m α)).compose (pairEffect m)).denote =
      (xSpider (m + n) 0 α).denote := by
  have h := congrArg Matrix.transpose (xSpider_wrap_state_left m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, pairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_xSpider, denote_wires,
    Matrix.transpose_one, xSpiderMatrix_transpose] using h

theorem ZX.xSpider_wrap_nested_state_left (n m : Nat) (α : ℝ) :
    ((nestedPairState n).compose ((wires n).stack (xSpider n m α))).denote =
      (xSpider 0 (n + m) α).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_nestedPairState,
    denote_xSpider, tensor_mul_vectorize, Matrix.transpose_one, Matrix.mul_one]
  change vectorize (xSpiderMatrix n m α *
    wireEquivalenceMatrix (Fin.revPerm : Equiv.Perm (Fin n))) = _
  rw [xSpider_wireEquivalenceMatrix]
  exact vectorize_xSpider n m α

theorem ZX.xSpider_wrap_nested_state_right (n m : Nat) (α : ℝ) :
    ((nestedPairState n).compose ((xSpider n m α).stack (wires n))).denote =
      (xSpider 0 (m + n) α).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_nestedPairState,
    denote_xSpider, tensor_mul_vectorize, Matrix.one_mul, xSpiderMatrix_transpose]
  change vectorize (wireEquivalenceMatrix (Fin.revPerm : Equiv.Perm (Fin n)) *
    xSpiderMatrix m n α) = _
  rw [wireEquivalenceMatrix_xSpider]
  exact vectorize_xSpider m n α

theorem ZX.xSpider_wrap_nested_effect_right (n m : Nat) (α : ℝ) :
    (((xSpider n m α).stack (wires m)).compose (nestedPairEffect m)).denote =
      (xSpider (n + m) 0 α).denote := by
  have h := congrArg Matrix.transpose (xSpider_wrap_nested_state_right m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, nestedPairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_xSpider, denote_wires,
    Matrix.transpose_one, xSpiderMatrix_transpose] using h

theorem ZX.xSpider_wrap_nested_effect_left (n m : Nat) (α : ℝ) :
    (((wires m).stack (xSpider n m α)).compose (nestedPairEffect m)).denote =
      (xSpider (m + n) 0 α).denote := by
  have h := congrArg Matrix.transpose (xSpider_wrap_nested_state_left m n α)
  simpa only [denote_compose, denote_stack, denote_transpose, nestedPairEffect,
    Matrix.transpose_mul, tensor_transpose, denote_xSpider, denote_wires,
    Matrix.transpose_one, xSpiderMatrix_transpose] using h

end VyZX
