/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderRulesDerived

/-! # Sparse contraction with spectators and crossing spider fusion -/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators

/-- Multiply by a green spider on one block and identity on the spectator block. -/
theorem mul_tensor_zSpider {n k q m : Nat} (α : ℝ) (A : Operator (k + q) m)
    (y : SQIR.Register m) (x : SQIR.Register (n + q)) :
    (A * tensor (zSpiderMatrix n k α) (1 : Operator q q)) y x =
      (if (SQIR.Register.splitAdd n q x).1 = constant n false then
        A y ((SQIR.Register.splitAdd k q).symm
          (constant k false, (SQIR.Register.splitAdd n q x).2)) else 0) +
      (if (SQIR.Register.splitAdd n q x).1 = constant n true then
        A y ((SQIR.Register.splitAdd k q).symm
          (constant k true, (SQIR.Register.splitAdd n q x).2)) * phase α else 0) := by
  classical
  rw [Matrix.mul_apply, ← (SQIR.Register.splitAdd k q).symm.sum_comp]
  simp only [Fintype.sum_prod_type, tensor_apply, Equiv.apply_symm_apply,
    Matrix.one_apply, zSpiderMatrix]
  simp [mul_add, mul_ite, Finset.sum_add_distrib, ite_and]

private theorem registerCast_reverse {a b : Nat} (h : a = b) (x : SQIR.Register a) :
    registerCast h (registerCast h.symm x) = x := by subst b; rfl

/-- Reassociation preserves each of the three physical wire blocks. -/
theorem reassociate_constant_pair (a k q : Nat) (b : Bool) (x : SQIR.Register q) :
    SQIR.Register.splitAdd a (k + q)
      (registerCast (Nat.add_assoc a k q).symm
        ((SQIR.Register.splitAdd (a + k) q).symm (constant (a + k) b, x))) =
      (constant a b, (SQIR.Register.splitAdd k q).symm (constant k b, x)) := by
  let u := (SQIR.Register.splitAdd (a + k) q).symm (constant (a + k) b, x)
  let w := registerCast (Nat.add_assoc a k q).symm u
  have hl := split_assoc_left w
  have hm := split_assoc_middle w
  have hr := split_assoc_right w
  dsimp [w, u] at hl hm hr
  simp only [registerCast_reverse, Equiv.apply_symm_apply, splitAdd_constant] at hl hm hr
  apply Prod.ext
  · exact hl.symm
  · apply (SQIR.Register.splitAdd k q).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext hm.symm hr.symm

namespace ZX

/-- Crossing fusion, with arbitrary top and bottom spectator blocks and a positive shared block.
The boundary equality is explicit, so any proof of the required arithmetic equality works. -/
theorem z_crossing_fusion (top k bot input output : Nat) (hk : 0 < k) (α β : ℝ)
    (h : top + (k + bot) = (top + k) + bot) :
    Exact (((zSpider input (top + k) α).stack (wires bot)).compose
      (((wires top).stack (zSpider (k + bot) output β)).cast h rfl))
      (zSpider (input + bot) (top + output) (α + β)) := by
  classical
  change _ = _
  ext y x
  simp only [denote_compose, denote_stack, denote_zSpider, denote_wires, denote_cast,
    registerCast_rfl]
  rw [mul_tensor_zSpider]
  have h01 : constant k false ≠ constant k true := by
    simp [constant_false_eq_true_iff, Nat.ne_of_gt hk]
  have h10 := Ne.symm h01
  simp only [Matrix.submatrix_apply, Equiv.refl_apply]
  simp only [tensor_apply, reassociate_constant_pair, Matrix.one_apply, zSpiderMatrix,
    constant_split_iff, Equiv.apply_symm_apply, h01, h10, and_false, false_and,
    true_and, ite_false, phase_add]
  simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero]
  split_ifs <;> ring

/-- The opposite crossing orientation is the transpose of the first orientation. -/
theorem z_crossing_fusion_reverse (top k bot input output : Nat) (hk : 0 < k) (α β : ℝ)
    (h : top + (k + bot) = (top + k) + bot) :
    Exact ((((wires top).stack (zSpider input (k + bot) α)).cast rfl h).compose
      ((zSpider (top + k) output β).stack (wires bot)))
      (zSpider (top + input) (output + bot) (β + α)) := by
  have hh := (z_crossing_fusion top k bot output input hk β α h).transpose
  simpa only [Exact, denote_transpose, denote_cast, Matrix.transpose_submatrix,
    denote_stack, denote_compose, denote_zSpider, denote_wires, Matrix.transpose_mul,
    tensor_transpose, zSpiderMatrix_transpose, Matrix.transpose_one] using hh

theorem x_crossing_fusion (top k bot input output : Nat) (hk : 0 < k) (α β : ℝ)
    (h : top + (k + bot) = (top + k) + bot) :
    Exact (((xSpider input (top + k) α).stack (wires bot)).compose
      (((wires top).stack (xSpider (k + bot) output β)).cast h rfl))
      (xSpider (input + bot) (top + output) (α + β)) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (z_crossing_fusion top k bot input output hk α β h).colorSwap

theorem x_crossing_fusion_reverse (top k bot input output : Nat) (hk : 0 < k) (α β : ℝ)
    (h : top + (k + bot) = (top + k) + bot) :
    Exact ((((wires top).stack (xSpider input (k + bot) α)).cast rfl h).compose
      ((xSpider (top + k) output β).stack (wires bot)))
      (xSpider (top + input) (output + bot) (β + α)) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (z_crossing_fusion_reverse top k bot input output hk α β h).colorSwap

end ZX

end VyZX
