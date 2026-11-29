/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.MixedMatrices

/-! # Hopf contraction with arbitrary external spectators

The vertical law retains both external bypass blocks. It therefore expresses a
partial overlap of two spiders, including empty and unequal boundary blocks.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem split_constant (n m : Nat) (b : Bool) :
    Register.splitAdd n m (constant (n+m) b) = (constant n b, constant m b) := by
  apply Prod.ext <;> funext q <;> rfl

private theorem split_constant_iff (n m : Nat) (x : Register (n+m)) (b : Bool) :
    x = constant (n+m) b ↔
      (Register.splitAdd n m x).1 = constant n b ∧
      (Register.splitAdd n m x).2 = constant m b := by
  rw [← (Register.splitAdd n m).injective.eq_iff, split_constant, Prod.mk.injEq]

private theorem cast_assoc_cancel (a b c : Nat) (z : Register ((a+b)+c)) :
    registerCast (Nat.add_assoc a b c)
      (registerCast (Nat.add_assoc a b c).symm z) = z := by
  funext q
  simp only [registerCast_apply, Fin.cast_cast, Fin.cast_eq_self]

private theorem split_assoc_left_rev (a b c : Nat) (z : Register ((a+b)+c)) :
    (Register.splitAdd a (b+c) (registerCast (Nat.add_assoc a b c).symm z)).1 =
      (Register.splitAdd a b ((Register.splitAdd (a+b) c z).1)).1 := by
  rw [← split_assoc_left, cast_assoc_cancel]

private theorem split_assoc_middle_rev (a b c : Nat) (z : Register ((a+b)+c)) :
    (Register.splitAdd b c
      ((Register.splitAdd a (b+c) (registerCast (Nat.add_assoc a b c).symm z)).2)).1 =
      (Register.splitAdd a b ((Register.splitAdd (a+b) c z).1)).2 := by
  rw [← split_assoc_middle, cast_assoc_cancel]

private theorem split_assoc_right_rev (a b c : Nat) (z : Register ((a+b)+c)) :
    (Register.splitAdd b c
      ((Register.splitAdd a (b+c) (registerCast (Nat.add_assoc a b c).symm z)).2)).2 =
      (Register.splitAdd (a+b) c z).2 := by
  rw [← split_assoc_right, cast_assoc_cancel]

/-- Entry formula for a pair of maps overlapping on exactly `k` internal wires. -/
theorem partialComposition_apply (n top k bot m : Nat)
    (A : Operator n (top+k)) (B : Operator (k+bot) m)
    (y : Register (top+m)) (x : Register (n+bot)) :
    ((tensor (1 : Operator top top) B).submatrix id
      (registerCast (Nat.add_assoc top k bot).symm) *
      tensor A (1 : Operator bot bot)) y x =
      ∑ z : Register k,
        B ((Register.splitAdd top m y).2)
          ((Register.splitAdd k bot).symm (z, (Register.splitAdd n bot x).2)) *
        A ((Register.splitAdd top k).symm ((Register.splitAdd top m y).1, z))
          ((Register.splitAdd n bot x).1) := by
  classical
  rw [Matrix.mul_apply, ← (Register.splitAdd (top+k) bot).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, id_eq, tensor_apply, Matrix.one_apply]
  simp_rw [← (Register.splitAdd top k).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp only [split_assoc_left_rev, Equiv.apply_symm_apply]
  have hjoin (u : Register ((top+k)+bot)) :
      (Register.splitAdd top (k+bot)
        (registerCast (Nat.add_assoc top k bot).symm u)).2 =
      (Register.splitAdd k bot).symm
        ((Register.splitAdd top k ((Register.splitAdd (top+k) bot u).1)).2,
         (Register.splitAdd (top+k) bot u).2) := by
    apply (Register.splitAdd k bot).injective
    simp only [Equiv.apply_symm_apply, ← split_assoc_middle_rev, ← split_assoc_right_rev]
  simp only [hjoin, Equiv.apply_symm_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp

theorem xSpider_two_uniform_input (bot m : Nat) (β : ℝ) (b : Bool)
    (y : Register m) (x : Register bot) :
    xSpiderMatrix (2+bot) m β y
      ((Register.splitAdd 2 bot).symm (constant 2 b, x)) =
      (1/2 : ℂ) * xSpiderMatrix bot m β y x := by
  simp only [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude_split,
    Equiv.apply_symm_apply, xBasisAmplitude_constant, hadamard_entry_sq]
  ring

private theorem zSpider_split_entry (n top k : Nat) (α : ℝ)
    (u : Register top) (z : Register k) (x : Register n) :
    zSpiderMatrix n (top+k) α ((Register.splitAdd top k).symm (u,z)) x =
      (if u = constant top false ∧ x = constant n false then 1 else 0) *
        (if z = constant k false then 1 else 0) +
      (if u = constant top true ∧ x = constant n true then phase α else 0) *
        (if z = constant k true then 1 else 0) := by
  simp only [zSpiderMatrix, split_constant_iff, Equiv.apply_symm_apply]
  split_ifs <;> simp_all

/-- Two common wires can be removed even when opposite external blocks bypass the spiders. -/
theorem mixed_hopf_vertical (n top bot m : Nat) (α β : ℝ) :
    (tensor (1 : Operator top top) (xSpiderMatrix (2+bot) m β)).submatrix id
      (registerCast (Nat.add_assoc top 2 bot).symm) *
      tensor (zSpiderMatrix n (top+2) α) (1 : Operator bot bot) =
      (1/2 : ℂ) • tensor (zSpiderMatrix n top α) (xSpiderMatrix bot m β) := by
  classical
  ext y x
  rw [partialComposition_apply]
  simp only [zSpider_split_entry]
  simp only [mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    xSpider_two_uniform_input]
  simp only [Matrix.smul_apply, smul_eq_mul, tensor_apply, zSpiderMatrix]
  split_ifs <;> ring

namespace ZX

/-- The actual source vertical graph has two shared wires and arbitrary top/bottom bypasses. -/
noncomputable def hopfVerticalZX (n top bot m : Nat) (α β : ℝ) : ZX (n+bot) (top+m) :=
  ((zSpider n (top+2) α).stack (wires bot)).compose
    (((wires top).stack (xSpider (2+bot) m β)).cast
      (Nat.add_assoc top 2 bot).symm rfl)

theorem hopf_vertical_zx (n top bot m : Nat) (α β : ℝ) :
    ProportionalBy (1/2 : ℂ) (hopfVerticalZX n top bot m α β)
      ((zSpider n top α).stack (xSpider bot m β)) := by
  refine ⟨?_, by norm_num⟩
  simpa only [hopfVerticalZX, denote_compose, denote_stack, denote_cast,
    denote_wires, denote_zSpider, denote_xSpider, registerCast_rfl, Equiv.coe_refl] using
    mixed_hopf_vertical n top bot m α β

theorem hopf_vertical_xz (n top bot m : Nat) (α β : ℝ) :
    ProportionalBy (1/2 : ℂ) (hopfVerticalZX n top bot m α β).colorSwap
      ((xSpider n top α).stack (zSpider bot m β)) := by
  simpa only [colorSwap] using (hopf_vertical_zx n top bot m α β).colorSwap

end ZX
end VyZX
