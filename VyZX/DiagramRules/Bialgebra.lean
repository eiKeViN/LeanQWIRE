/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.BialgebraHopf
public import VyZX.CoreRules.SemanticComputations
public import VyZX.CoreRules.Equivalence

/-! # Exact source bialgebra and crossing graphs

The copying/merging graphs include the primitive middle swap. Their specified
√2 and inverse-√2 amplitudes retain the normalized red-spider convention.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private def bits2 (a b : Bool) : Register 2 := ![a,b]
private def bits3 (a b c : Bool) : Register 3 := ![a,b,c]
private def bits4 (a b c d : Bool) : Register 4 := ![a,b,c,d]

private theorem eq_one (x y : Register 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; subst y; rfl
  · intro h; funext q; fin_cases q; exact h

private theorem eq_two (x y : Register 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h; subst y; exact ⟨rfl,rfl⟩
  · rintro ⟨h0,h1⟩; funext q; fin_cases q
    · exact h0
    · exact h1

private theorem eq_four (x y : Register 4) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  constructor
  · intro h; subst y; exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨h0,h1,h2,h3⟩; funext q; fin_cases q
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private def regThree : Register 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0,x 1,x 2)
  invFun p := bits3 p.1 p.2.1 p.2.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

private theorem sum_three (f : Register 3 → ℂ) :
    ∑ x, f x = f (bits3 false false false) + f (bits3 false false true) +
      f (bits3 false true false) + f (bits3 false true true) +
      f (bits3 true false false) + f (bits3 true false true) +
      f (bits3 true true false) + f (bits3 true true true) := by
  rw [← regThree.symm.sum_comp]
  change (∑ p : Bool × Bool × Bool, f (bits3 p.1 p.2.1 p.2.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

private theorem zcopy (y : Register 2) (x : Register 1) :
    zSpiderMatrix 1 2 0 y x = if y = constant 2 (x 0) then 1 else 0 := by
  cases hx : x 0 <;>
    simp [zSpiderMatrix, register_one_eq_constant_iff, hx]

private theorem zmerge (y : Register 1) (x : Register 2) :
    zSpiderMatrix 2 1 0 y x = if x = constant 2 (y 0) then 1 else 0 := by
  simpa only [zSpiderMatrix, and_comm] using zcopy x y

private theorem xcopy (y : Register 2) (x : Register 1) :
    xSpiderMatrix 1 2 0 y x =
      if x 0 = (y 0 ^^ y 1) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rw [← xSpiderMatrix_transpose 2 1 0, Matrix.transpose_apply]
  exact xSpider_two_one_zero x y

private def duplicate (x : Register 2) : Register 4 := bits4 (x 0) (x 0) (x 1) (x 1)
private def middleBits (x : Register 4) : Register 4 := bits4 (x 0) (x 2) (x 1) (x 3)
private def flipBits (x : Register 2) : Register 2 := bits2 (x 1) (x 0)
private def forwardBits (x : Register 2) : Register 2 := bits2 (x 0) (x 0 ^^ x 1)
private def reverseBits (x : Register 2) : Register 2 := bits2 (x 0 ^^ x 1) (x 1)

private theorem duplicate_apply (y : Register 4) (x : Register 2) :
    tensor (zSpiderMatrix 1 2 0) (zSpiderMatrix 1 2 0) y x =
      if y = duplicate x then 1 else 0 := by
  classical
  simp only [tensor_apply, zcopy]
  have hy : y = duplicate x ↔
      y 0 = x 0 ∧ y 1 = x 0 ∧ y 2 = x 1 ∧ y 3 = x 1 := eq_four _ _
  have hleft : (Register.splitAdd 2 2 y).1 =
      constant 2 ((Register.splitAdd 1 1 x).1 0) ↔ y 0 = x 0 ∧ y 1 = x 0 :=
    eq_two _ _
  have hright : (Register.splitAdd 2 2 y).2 =
      constant 2 ((Register.splitAdd 1 1 x).2 0) ↔ y 2 = x 1 ∧ y 3 = x 1 :=
    eq_two _ _
  simp only [hy,hleft,hright]
  split_ifs <;> simp_all

namespace ZX

def bialgebraMiddleSwap : ZX 4 4 := (wire.stack swap).stack wire

def biAlgZX : ZX 2 2 :=
  (((zSpider 1 2 0).stack (zSpider 1 2 0)).compose bialgebraMiddleSwap).compose
    ((xSpider 2 1 0).stack (xSpider 2 1 0))

def biAlgXZ : ZX 2 2 :=
  (((xSpider 1 2 0).stack (xSpider 1 2 0)).compose bialgebraMiddleSwap).compose
    ((zSpider 2 1 0).stack (zSpider 2 1 0))

def crossingXZ : ZX 2 2 :=
  ((xSpider 1 2 0).stack wire).compose (wire.stack (zSpider 2 1 0))

def crossingZX : ZX 2 2 :=
  ((zSpider 1 2 0).stack wire).compose (wire.stack (xSpider 2 1 0))

/-- The literal five-stage source crossing word. -/
def overXZ : ZX 2 2 :=
  (((((xSpider 1 2 0).stack wire).compose (wire.stack (zSpider 2 1 0))).compose
    swap).compose ((xSpider 1 2 0).stack wire)).compose (wire.stack (zSpider 2 1 0))

def overZX : ZX 2 2 :=
  (((((zSpider 1 2 0).stack wire).compose (wire.stack (xSpider 2 1 0))).compose
    swap).compose ((zSpider 1 2 0).stack wire)).compose (wire.stack (xSpider 2 1 0))

private theorem bialgebraMiddleSwap_apply (y x : Register 4) :
    bialgebraMiddleSwap.denote y x = if y = middleBits x then 1 else 0 := by
  classical
  simp only [bialgebraMiddleSwap, denote_stack, denote_wire, denote_swap, tensor_apply,
    Matrix.one_apply, swapMatrix, Matrix.unitaryPerm_apply]
  have h : y = middleBits x ↔
      y 0 = x 0 ∧ y 1 = x 2 ∧ y 2 = x 1 ∧ y 3 = x 3 := eq_four _ _
  simp only [h]
  simp [Register.relabel, swapWires, eq_one, eq_two,
    Register.splitAdd, finSumFinEquiv, Fin.castAdd, Fin.natAdd]
  split_ifs <;> simp_all

private theorem swap_apply (y x : Register 2) :
    swap.denote y x = if y = flipBits x then 1 else 0 := by
  classical
  simp only [denote_swap, swapMatrix, Matrix.unitaryPerm_apply]
  have h : (Register.relabel swapWires).symm y = x ↔ y = flipBits x := by
    simp [Register.relabel, swapWires, eq_two, flipBits, bits2, eq_comm, and_comm]
  simp only [h]

private theorem matrix_mul_duplicate {n : Nat} (A : Operator 4 n)
    (y : Register n) (x : Register 2) :
    (A * tensor (zSpiderMatrix 1 2 0) (zSpiderMatrix 1 2 0)) y x = A y (duplicate x) := by
  classical
  rw [Matrix.mul_apply]
  simp only [duplicate_apply]
  simp

private theorem matrix_mul_middle {n : Nat} (A : Operator 4 n)
    (y : Register n) (x : Register 4) :
    (A * bialgebraMiddleSwap.denote) y x = A y (middleBits x) := by
  classical
  rw [Matrix.mul_apply]
  simp only [bialgebraMiddleSwap_apply]
  simp

/-- Bialgebra retains the √2 required by normalized red spiders. -/
theorem bi_algebra_zx : ProportionalBy (Real.sqrt 2 : ℂ)
    ((xSpider 2 1 0).compose (zSpider 1 2 0)) biAlgZX := by
  refine ⟨?_, sqrtTwo_ne_zero⟩
  ext y x
  simp only [biAlgZX, denote_compose, denote_stack, denote_zSpider, denote_xSpider,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Matrix.mul_assoc, matrix_mul_duplicate, matrix_mul_middle]
  rw [Matrix.mul_apply, sum_register_one]
  simp only [tensor_apply, xSpider_two_one_zero]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [zcopy, constant, middleBits, duplicate, bits4,
      eq_two, Register.splitAdd, finSumFinEquiv, Fin.castAdd, Fin.natAdd,
      hy0, hy1, hx0, hx1]

/-- Exchange of colors gives the reflected graph with precisely the same factor. -/
theorem bi_algebra_xz : ProportionalBy (Real.sqrt 2 : ℂ)
    ((zSpider 2 1 0).compose (xSpider 1 2 0)) biAlgXZ := by
  simpa only [colorSwap, biAlgZX, biAlgXZ, bialgebraMiddleSwap] using bi_algebra_zx.colorSwap

private theorem crossingXZ_apply (y x : Register 2) :
    crossingXZ.denote y x =
      if y = reverseBits x then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  classical
  simp only [crossingXZ, denote_compose, denote_stack, denote_xSpider, denote_zSpider,
    denote_wire, Matrix.mul_apply, Nat.reduceAdd, sum_three, tensor_apply,
    xcopy, zmerge, Matrix.one_apply]
  have heq : y = reverseBits x ↔ y 0 = (x 0 ^^ x 1) ∧ y 1 = x 1 := eq_two _ _
  simp only [heq]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [eq_one, eq_two, bits3, constant, Register.splitAdd, finSumFinEquiv,
      Fin.castAdd, Fin.natAdd, hy0, hy1, hx0, hx1]

private theorem crossingZX_apply (y x : Register 2) :
    crossingZX.denote y x =
      if y = forwardBits x then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  classical
  simp only [crossingZX, denote_compose, denote_stack, denote_xSpider, denote_zSpider,
    denote_wire, Matrix.mul_apply, Nat.reduceAdd, sum_three, tensor_apply,
    xSpider_two_one_zero, zcopy, Matrix.one_apply]
  have heq : y = forwardBits x ↔ y 0 = x 0 ∧ y 1 = (x 0 ^^ x 1) := eq_two _ _
  simp only [heq]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [eq_one, eq_two, bits3, constant, Register.splitAdd, finSumFinEquiv,
      Fin.castAdd, Fin.natAdd, hy0, hy1, hx0, hx1]

private theorem mul_crossingXZ {n : Nat} (A : Operator 2 n)
    (y : Register n) (x : Register 2) :
    (A * crossingXZ.denote) y x =
      (Real.sqrt 2 : ℂ)⁻¹ * A y (reverseBits x) := by
  classical
  simp [Matrix.mul_apply, crossingXZ_apply, mul_comm]

private theorem mul_swap {n : Nat} (A : Operator 2 n) (y : Register n) (x : Register 2) :
    (A * swap.denote) y x = A y (flipBits x) := by
  classical
  rw [Matrix.mul_apply]
  simp only [swap_apply]
  simp

/-- The source five-stage X-over-Z crossing has the additional inverse-√2 factor. -/
theorem bi_algebra_x_over_z :
    ProportionalBy (Real.sqrt 2 : ℂ)⁻¹ overXZ crossingZX := by
  refine ⟨?_, inv_ne_zero sqrtTwo_ne_zero⟩
  ext y x
  have hword : overXZ.denote = crossingXZ.denote * swap.denote * crossingXZ.denote := by
    simp only [overXZ, crossingXZ, denote_compose, Matrix.mul_assoc]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hword, mul_crossingXZ, mul_swap, crossingXZ_apply, crossingZX_apply]
  have hb : reverseBits (flipBits (reverseBits x)) = forwardBits x := by
    apply (eq_two _ _).mpr
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [reverseBits, flipBits, forwardBits, bits2, h0, h1]
  rw [hb]

theorem bi_algebra_z_over_x :
    ProportionalBy (Real.sqrt 2 : ℂ)⁻¹ overZX crossingXZ := by
  simpa only [colorSwap, overXZ, overZX, crossingZX, crossingXZ] using
    bi_algebra_x_over_z.colorSwap

/-- The zero-phase source Hopf graph, with exact one-half amplitude. -/
theorem hopf_rule_zx : ProportionalBy (1/2 : ℂ)
    ((zSpider 1 2 0).compose (xSpider 2 1 0))
    ((zSpider 1 0 0).compose (xSpider 0 1 0)) :=
  ⟨hopf_zx, by norm_num⟩

theorem hopf_rule_xz : ProportionalBy (1/2 : ℂ)
    ((xSpider 1 2 0).compose (zSpider 2 1 0))
    ((xSpider 1 0 0).compose (zSpider 0 1 0)) :=
  ⟨hopf_xz, by norm_num⟩

end ZX
end VyZX
