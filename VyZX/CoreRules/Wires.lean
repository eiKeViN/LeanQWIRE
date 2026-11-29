/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure
public import VyZX.CoreData.SpiderSemantics
public import VyZX.CoreData.StackSemantics

/-! # Identity wires and the elementary compact equations

These are exact equalities of the source's unnormalized linear maps. In
particular, bending a wire is an identity map while closing a loop gives a scalar.
-/

@[expose] public section
namespace VyZX
open scoped Matrix BigOperators

private def bits2 (a b : Bool) : SQIR.Register 2 :=
  fun i => if i.val = 0 then a else b
private def bits3 (a b c : Bool) : SQIR.Register 3 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

private theorem sum_bits2 (f : SQIR.Register 2 → ℂ) :
    ∑ x, f x = f (bits2 false false) + f (bits2 false true) +
      (f (bits2 true false) + f (bits2 true true)) := by
  rw [← (SQIR.Register.splitSucc 1).symm.sum_comp]
  simp only [Fintype.sum_prod_type, SQIR.Register.splitSucc, Equiv.coe_fn_symm_mk,
    Fintype.sum_bool, sum_register_one]
  rw [add_comm]
  congr 1 <;> congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

private theorem sum_bits3 (f : SQIR.Register 3 → ℂ) :
    ∑ x, f x =
      ((f (bits3 false false false) + f (bits3 false false true)) +
        (f (bits3 false true false) + f (bits3 false true true))) +
      ((f (bits3 true false false) + f (bits3 true false true)) +
        (f (bits3 true true false) + f (bits3 true true true))) := by
  rw [← (SQIR.Register.splitSucc 2).symm.sum_comp]
  simp only [Fintype.sum_prod_type, SQIR.Register.splitSucc, Equiv.coe_fn_symm_mk,
    Fintype.sum_bool, sum_bits2]
  rw [add_comm]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

private theorem cap_entry (y : SQIR.Register 0) (x : SQIR.Register 2) :
    capMatrix y x = if x 0 = x 1 then 1 else 0 := rfl

private theorem one_ext {A B : Operator 1 1}
    (h : ∀ a b, A (constant 1 a) (constant 1 b) = B (constant 1 a) (constant 1 b)) :
    A = B := by
  ext y x
  have hy : y = constant 1 (y 0) := registerOneEquiv.left_inv y |>.symm
  have hx : x = constant 1 (x 0) := registerOneEquiv.left_inv x |>.symm
  rw [hy, hx]
  exact h _ _

/-- A zero-angle one-leg green spider is an identity wire. -/
theorem ZX.z_zero_wire : (ZX.zSpider 1 1 0).denote = ZX.wire.denote := by
  apply one_ext
  intro a b
  cases a <;> cases b <;>
    simp [ZX.denote, zSpiderMatrix, constant, funext_iff]

/-- The same identity holds in the Hadamard-dual basis. -/
theorem ZX.x_zero_wire : (ZX.xSpider 1 1 0).denote = ZX.wire.denote := by
  change xSpiderMatrix 1 1 0 = 1
  rw [xSpiderMatrix, show zSpiderMatrix 1 1 0 = 1 from ZX.z_zero_wire]
  simp [hadamards_sq]

theorem ZX.z_zero_cup : (ZX.zSpider 0 2 0).denote = ZX.cup.denote := by
  ext y x
  cases h0 : y 0 <;> cases h1 : y 1 <;>
    simp [ZX.denote, zSpiderMatrix, cupMatrix, constant, funext_iff,
      Fin.forall_fin_succ, h0, h1]

theorem ZX.z_zero_cap : (ZX.zSpider 2 0 0).denote = ZX.cap.denote := by
  have h := congrArg Matrix.transpose ZX.z_zero_cup
  simpa only [← ZX.denote_transpose, ZX.transpose] using h

/-- Bend an identity wire to the right and straighten it again. -/
theorem ZX.yank_right : ((ZX.cup.stack ZX.wire).compose
    (ZX.wire.stack ZX.cap)).denote = ZX.wire.denote := by
  apply one_ext
  intro a b
  cases a <;> cases b <;>
    simp [ZX.denote, Matrix.mul_apply, sum_bits3, tensor_apply,
      cupMatrix, cap_entry, constant, bits3,
      Matrix.one_apply, SQIR.Register.splitAdd, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk,
      funext_iff, Fin.forall_fin_succ]

/-- Bend an identity wire to the left and straighten it again. -/
theorem ZX.yank_left : ((ZX.wire.stack ZX.cup).compose
    (ZX.cap.stack ZX.wire)).denote = ZX.wire.denote := by
  apply one_ext
  intro a b
  cases a <;> cases b <;>
    simp [ZX.denote, Matrix.mul_apply, sum_bits3, tensor_apply,
      cupMatrix, cap_entry, constant, bits3,
      Matrix.one_apply, SQIR.Register.splitAdd, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk,
      funext_iff, Fin.forall_fin_succ]

/-- The symmetric compact wire loop is an identity, with no scalar quotient. -/
theorem ZX.wire_loop : (((ZX.cup.stack ZX.wire).compose
    (ZX.wire.stack ZX.swap)).compose (ZX.cap.stack ZX.wire)).denote =
      ZX.wire.denote := by
  apply one_ext
  intro a b
  cases a <;> cases b <;>
    simp [ZX.denote, Matrix.mul_apply, sum_bits3, tensor_apply,
      cupMatrix, cap_entry, constant, bits3,
      Matrix.one_apply, SQIR.Register.splitAdd, finSumFinEquiv,
      Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk,
      funext_iff, Fin.forall_fin_succ, swapMatrix, swapWires,
      Matrix.unitaryPerm_apply, SQIR.Register.relabel]

/-- Two normalized Hadamard boxes cancel exactly. -/
theorem ZX.box_compose : (ZX.box.compose ZX.box).denote = ZX.wire.denote := by
  exact hadamards_sq 1

/-- Parallel identity wire bundles combine at arbitrary widths. -/
theorem ZX.wires_stack (n m : Nat) :
    ((ZX.wires n).stack (ZX.wires m)).denote = (ZX.wires (n + m)).denote := by
  simp [ZX.denote]

/-- A single identity wire is the one-wire bundle. -/
theorem ZX.wire_to_wires : ZX.wire.denote = (ZX.wires 1).denote := by simp

/-- The bare wire is syntactically invariant under transposition. -/
@[simp] theorem ZX.wire_transpose : ZX.wire.transpose = ZX.wire := rfl

/-- Boundary transport commutes with the syntactic exchange of spider colors. -/
theorem ZX.colorSwap_cast {n m n' m' : Nat} (d : ZX n m)
    (hn : n = n') (hm : m = m') :
    (d.cast hn hm).colorSwap = d.colorSwap.cast hn hm := by
  subst n'; subst m'
  rfl

/-- Identity wire bundles are syntactically unchanged by color exchange. -/
@[simp] theorem ZX.wires_colorSwap (n : Nat) : (ZX.wires n).colorSwap = ZX.wires n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ZX.wires, colorSwap_cast, ZX.colorSwap, ih]

/-- Repeating the one-wire bundle gives the same exact map as the full bundle. -/
theorem ZX.nStack1_one_wire_bundle (n : Nat) :
    ((ZX.wires 1).nStack1 n).denote = (ZX.wires n).denote := by
  calc
    _ = (ZX.wire.nStack1 n).denote := ZX.nStack1_congr (by simp) n
    _ = _ := by simp

/-- Growing a wire bundle on the right preserves the register order and identity map. -/
theorem ZX.wires_grow_right (n : Nat) :
    (ZX.wires (n + 1)).denote = ((ZX.wires n).stack ZX.wire).denote := by
  simp [ZX.denote]

end VyZX
