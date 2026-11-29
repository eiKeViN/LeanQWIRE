/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderBending

/-! # Moving arbitrary states and effects through spiders

The contractions are bilinear and retain the vacuum boundary explicitly. The
operand matrices are arbitrary; their graph clients require no unitary premise.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The general two-sided rank-two contraction, including coincident vacuum contributions. -/
theorem mul_zSpiderMatrix_mul {n i k m : Nat} (A : Operator k m) (B : Operator n i)
    (α : ℝ) (y : Register m) (x : Register n) :
    (A * zSpiderMatrix i k α * B) y x =
      A y (constant k false) * B (constant i false) x +
        phase α * (A y (constant k true) * B (constant i true) x) := by
  classical
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [zSpiderMatrix_mul]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp [mul_left_comm]

private theorem splitConstant (n m : Nat) (b : Bool) :
    Register.splitAdd n m (constant (n + m) b) = (constant n b, constant m b) := rfl

/-- A state can pass from the first input block to an output effect without conjugation. -/
theorem zSpider_push_state_left {n m o p : Nat} (A : Operator 0 n) (B : Operator p m)
    (α : ℝ) :
    (zSpiderMatrix (n + m) o α * tensor A B).submatrix
        id (registerCast (Nat.zero_add p)) =
      (tensor Aᵀ (1 : Operator o o) * zSpiderMatrix m (n + o) α * B).submatrix
        (registerCast (Nat.zero_add o)) id := by
  ext y x
  simp only [Matrix.submatrix_apply, id_eq]
  rw [zSpiderMatrix_mul, mul_zSpiderMatrix_mul]
  simp only [tensor_apply, splitConstant, split_zero_add_cast, Matrix.transpose_apply,
    Matrix.one_apply]
  have h0 : (Register.splitAdd 0 p (registerCast (Nat.zero_add p) x)).1 =
      (Register.splitAdd 0 o (registerCast (Nat.zero_add o) y)).1 := Subsingleton.elim _ _
  rw [h0]
  split_ifs <;> simp_all

theorem ZX.zSpider_push_state_left {n m o p : Nat} (a : ZX 0 n) (b : ZX p m) (α : ℝ) :
    Exact ((((a.stack b).compose (zSpider (n + m) o α)).cast (Nat.zero_add p) rfl))
      (((b.compose (zSpider m (n + o) α)).compose (a.transpose.stack (wires o))).cast
        rfl (Nat.zero_add o)) := by
  simpa only [Exact, denote_cast, registerCast_rfl, Equiv.coe_refl, denote_compose,
    denote_stack, denote_zSpider, denote_transpose, denote_wires, Matrix.mul_assoc]
    using _root_.VyZX.zSpider_push_state_left a.denote b.denote α

/-- A state at the other end is moved by the same law after swapping the two blocks. -/
theorem zSpider_push_state_right {n m o p : Nat} (A : Operator 0 m) (B : Operator p n)
    (α : ℝ) :
    (zSpiderMatrix (n + m) o α * tensor B A).submatrix
        id (registerCast (Nat.add_zero p)) =
      (tensor (1 : Operator o o) Aᵀ * zSpiderMatrix n (o + m) α * B).submatrix
        (registerCast (Nat.add_zero o)) id := by
  ext y x
  simp only [Matrix.submatrix_apply, id_eq]
  rw [zSpiderMatrix_mul, mul_zSpiderMatrix_mul]
  simp only [tensor_apply, splitConstant, Matrix.transpose_apply, Matrix.one_apply]
  have hp : (Register.splitAdd p 0 (registerCast (Nat.add_zero p) x)).1 = x := by
    funext q
    simp only [splitAdd_fst_apply, registerCast_apply]
    congr 1
  have ho : (Register.splitAdd o 0 (registerCast (Nat.add_zero o) y)).1 = y := by
    funext q
    simp only [splitAdd_fst_apply, registerCast_apply]
    congr 1
  rw [hp, ho]
  have h0 : (Register.splitAdd p 0 (registerCast (Nat.add_zero p) x)).2 =
      (Register.splitAdd o 0 (registerCast (Nat.add_zero o) y)).2 := Subsingleton.elim _ _
  rw [h0]
  split_ifs <;> simp_all <;> ring

theorem ZX.zSpider_push_state_right {n m o p : Nat} (a : ZX 0 m) (b : ZX p n) (α : ℝ) :
    Exact ((((b.stack a).compose (zSpider (n + m) o α)).cast (Nat.add_zero p) rfl))
      (((b.compose (zSpider n (o + m) α)).compose ((wires o).stack a.transpose)).cast
        rfl (Nat.add_zero o)) := by
  simp only [Exact, denote_cast, registerCast_rfl, denote_compose,
    denote_stack, denote_zSpider, denote_transpose, denote_wires]
  have h := _root_.VyZX.zSpider_push_state_right (o := o) a.denote b.denote α
  ext y x
  have he := congrFun (congrFun h y) x
  simpa only [Matrix.submatrix_apply, registerCast_rfl, Equiv.refl, Equiv.coe_fn_mk, id_eq,
    Matrix.mul_assoc] using he

theorem ZX.zSpider_push_effect_left {n m o p : Nat} (a : ZX m 0) (b : ZX o p) (α : ℝ) :
    Exact ((((zSpider n (m + o) α).compose (a.stack b)).cast rfl (Nat.zero_add p)))
      ((((a.transpose.stack (wires n)).compose (zSpider (m + n) o α)).compose b).cast
        (Nat.zero_add n) rfl) := by
  have h := (zSpider_push_state_left (o := n) a.transpose b.transpose α).transpose
  simpa only [Exact, denote_transpose, denote_cast, Matrix.transpose_submatrix,
    denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul,
    tensor_transpose, Matrix.transpose_transpose, zSpiderMatrix_transpose,
    Matrix.transpose_one, Matrix.mul_assoc] using h

theorem ZX.zSpider_push_effect_right {n m o p : Nat} (a : ZX m 0) (b : ZX n p) (α : ℝ) :
    Exact ((((zSpider o (n + m) α).compose (b.stack a)).cast rfl (Nat.add_zero p)))
      (((((wires o).stack a.transpose).compose (zSpider (o + m) n α)).compose b).cast
        (Nat.add_zero o) rfl) := by
  have h := (zSpider_push_state_right (o := o) a.transpose b.transpose α).transpose
  simpa only [Exact, denote_transpose, denote_cast, Matrix.transpose_submatrix,
    denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul,
    tensor_transpose, Matrix.transpose_transpose, zSpiderMatrix_transpose,
    Matrix.transpose_one, Matrix.mul_assoc] using h

theorem ZX.xSpider_push_state_left {n m o p : Nat} (a : ZX 0 n) (b : ZX p m) (α : ℝ) :
    Exact ((((a.stack b).compose (xSpider (n + m) o α)).cast (Nat.zero_add p) rfl))
      (((b.compose (xSpider m (n + o) α)).compose (a.transpose.stack (wires o))).cast
        rfl (Nat.zero_add o)) := by
  have h := (zSpider_push_state_left (o := o) a.colorSwap b.colorSwap α).colorSwap
  simpa only [Exact, colorSwap_cast, colorSwap, colorSwap_colorSwap,
    colorSwap_transpose, wires_colorSwap] using h

theorem ZX.xSpider_push_state_right {n m o p : Nat} (a : ZX 0 m) (b : ZX p n) (α : ℝ) :
    Exact ((((b.stack a).compose (xSpider (n + m) o α)).cast (Nat.add_zero p) rfl))
      (((b.compose (xSpider n (o + m) α)).compose ((wires o).stack a.transpose)).cast
        rfl (Nat.add_zero o)) := by
  have h := (zSpider_push_state_right (o := o) a.colorSwap b.colorSwap α).colorSwap
  simpa only [Exact, colorSwap_cast, colorSwap, colorSwap_colorSwap,
    colorSwap_transpose, wires_colorSwap] using h

theorem ZX.xSpider_push_effect_left {n m o p : Nat} (a : ZX m 0) (b : ZX o p) (α : ℝ) :
    Exact ((((xSpider n (m + o) α).compose (a.stack b)).cast rfl (Nat.zero_add p)))
      ((((a.transpose.stack (wires n)).compose (xSpider (m + n) o α)).compose b).cast
        (Nat.zero_add n) rfl) := by
  have h := (zSpider_push_effect_left (n := n) a.colorSwap b.colorSwap α).colorSwap
  simpa only [Exact, colorSwap_cast, colorSwap, colorSwap_colorSwap,
    colorSwap_transpose, wires_colorSwap] using h

theorem ZX.xSpider_push_effect_right {n m o p : Nat} (a : ZX m 0) (b : ZX n p) (α : ℝ) :
    Exact ((((xSpider o (n + m) α).compose (b.stack a)).cast rfl (Nat.add_zero p)))
      (((((wires o).stack a.transpose).compose (xSpider (o + m) n α)).compose b).cast
        (Nat.add_zero o) rfl) := by
  have h := (zSpider_push_effect_right (o := o) a.colorSwap b.colorSwap α).colorSwap
  simpa only [Exact, colorSwap_cast, colorSwap, colorSwap_colorSwap,
    colorSwap_transpose, wires_colorSwap] using h

end VyZX
