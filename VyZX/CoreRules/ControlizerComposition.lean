/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerContracts
public import VyZX.CoreRules.PairSplit
public import VyZX.CoreRules.SpiderRules

/-! # Normalized composition and tensoring of controlizers -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem contraction_left (n m k : Nat) (u : Register ((n+(m+m))+k)) :
    (Register.splitAdd (n+m) (m+k)
      (registerCast (show ((n+m)+(m+k))=((n+(m+m))+k) by omega) u)).1 =
      (Register.splitAdd n m).symm
        ((Register.splitAdd n (m+m) (Register.splitAdd (n+(m+m)) k u).1).1,
         (Register.splitAdd m m
           (Register.splitAdd n (m+m) (Register.splitAdd (n+(m+m)) k u).1).2).1) := by
  apply (Register.splitAdd n m).injective
  apply Prod.ext <;> funext q
  all_goals simp only [Equiv.apply_symm_apply, splitAdd_fst_apply,
    splitAdd_snd_apply, registerCast_apply]
  all_goals congr 1

private theorem contraction_right (n m k : Nat) (u : Register ((n+(m+m))+k)) :
    (Register.splitAdd (n+m) (m+k)
      (registerCast (show ((n+m)+(m+k))=((n+(m+m))+k) by omega) u)).2 =
      (Register.splitAdd m k).symm
        ((Register.splitAdd m m
           (Register.splitAdd n (m+m) (Register.splitAdd (n+(m+m)) k u).1).2).2,
         (Register.splitAdd (n+(m+m)) k u).2) := by
  apply (Register.splitAdd m k).injective
  apply Prod.ext <;> funext q
  all_goals simp only [Equiv.apply_symm_apply, splitAdd_fst_apply,
    splitAdd_snd_apply, registerCast_apply]
  all_goals (congr 1; apply Fin.ext; simp; omega)

private theorem contraction_out_left (n k : Nat) (y : Register (n+k)) :
    (Register.splitAdd n 0
      (Register.splitAdd (n+0) k (registerCast (show (n+0)+k=n+k by omega) y)).1).1 =
      (Register.splitAdd n k y).1 := by
  funext q
  simp only [splitAdd_fst_apply, registerCast_apply]
  congr 1

private theorem contraction_out_right (n k : Nat) (y : Register (n+k)) :
    (Register.splitAdd (n+0) k (registerCast (show (n+0)+k=n+k by omega) y)).2 =
      (Register.splitAdd n k y).2 := by
  funext q
  simp only [splitAdd_snd_apply, registerCast_apply]
  congr 1

/-- Exact compact contraction of two arbitrary state matrices. -/
theorem controlizerContraction_mul {n m k : Nat}
    (A : Operator 0 (n+m)) (B : Operator 0 (m+k))
    (y : Register (n+k)) (x : Register 0) :
    ((ZX.controlizerContraction n m k).denote * tensor A B) y x =
      ∑ z : Register m,
        A ((Register.splitAdd n m).symm ((Register.splitAdd n k y).1,z)) (constant 0 false) *
        B ((Register.splitAdd m k).symm (z,(Register.splitAdd n k y).2)) (constant 0 false) := by
  classical
  rw [Matrix.mul_apply, ← (registerCast
    (show ((n+m)+(m+k))=((n+(m+m))+k) by omega)).sum_comp]
  simp only [ZX.controlizerContraction, ZX.denote_cast, Matrix.submatrix_apply,
    registerCast_inverse_apply, ZX.denote_stack, ZX.denote_wires,
    tensor_apply, ZX.denote_pairEffect_apply, Matrix.one_apply,
    contraction_left, contraction_right, contraction_out_left, contraction_out_right]
  rw [← (Register.splitAdd (n+(m+m)) k).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  simp_rw [← (Register.splitAdd n (m+m)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  simp_rw [← (Register.splitAdd m m).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  have hx₀ : (Register.splitAdd 0 0 x).1 = constant 0 false := Subsingleton.elim _ _
  have hx₁ : (Register.splitAdd 0 0 x).2 = constant 0 false := Subsingleton.elim _ _
  simp [ite_mul, mul_ite, hx₀, hx₁]

namespace ZX

/-- The ordinary green fanout feeds the same Boolean control to two independent graphs. -/
theorem controlizerCopy_apply {p q : Nat} (c₀ : ZX 1 p) (c₁ : ZX 1 q)
    (y : Register (p+q)) (b : Bool) :
    ((zSpider 1 2 0).compose (c₀.stack c₁)).denote y (constant 1 b) =
      c₀.denote (Register.splitAdd p q y).1 (constant 1 b) *
      c₁.denote (Register.splitAdd p q y).2 (constant 1 b) := by
  rw [denote_compose, denote_stack, denote_zSpider, mul_zSpiderMatrix]
  simp only [tensor_apply, splitAdd_constant]
  cases b <;> simp [constant, funext_iff]

theorem stackControlizer_correct {n m k l : Nat} (d : ZX n m) (e : ZX k l)
    (c₀ : ZX 1 (n+m)) (c₁ : ZX 1 (k+l))
    (h₀ : IsControlized d c₀) (h₁ : IsControlized e c₁) :
    IsControlized (d.stack e) (stackControlizer c₀ c₁) := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  rw [stackControlizer, denote_compose, denote_ofWireEquiv, wireEquivalenceMatrix_mul]
  simp only [Matrix.submatrix_apply, id_eq, controlizerCopy_apply,
    (isControlized_iff_entries d c₀).mp h₀, (isControlized_iff_entries e c₁).mp h₁,
    split_shuffle_first, split_shuffle_second, split_shuffle_third, split_shuffle_fourth]
  cases b
  · simp
  · simp only [ite_true, denote_stack, tensor_apply]
    have hw : (n+k)+(m+l) = (n+m)+(k+l) := by omega
    rw [congrArg (fun r : Nat => (Real.sqrt 2 : ℂ)^r) hw, pow_add]
    ring

private theorem composeControlizer_factor (n m k : Nat) :
    (1/2 : ℂ)^m * (Real.sqrt 2 : ℂ)^(n+m) * (Real.sqrt 2 : ℂ)^(m+k) =
      (Real.sqrt 2 : ℂ)^(n+k) := by
  calc
    _ = (1/2 : ℂ)^m * (Real.sqrt 2 : ℂ)^((n+m)+(m+k)) := by rw [pow_add]; ring
    _ = (1/2 : ℂ)^m * (Real.sqrt 2 : ℂ)^((n+k)+2*m) := by rw [show (n+m)+(m+k) = (n+k)+2*m by omega]
    _ = (Real.sqrt 2 : ℂ)^(n+k) *
        (((1/2 : ℂ) * (Real.sqrt 2 : ℂ)^2)^m) := by rw [pow_add, pow_mul, mul_pow]; ring
    _ = _ := by rw [sqrtTwo_sq]; norm_num

theorem composeControlizer_correct {n m k : Nat} (d : ZX n m) (e : ZX m k)
    (c₀ : ZX 1 (n+m)) (c₁ : ZX 1 (m+k))
    (h₀ : IsControlized d c₀) (h₁ : IsControlized e c₁) :
    IsControlized (d.compose e) (composeControlizer c₀ c₁) := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  simp only [composeControlizer, denote_scale, Matrix.smul_apply, smul_eq_mul]
  rw [denote_compose, Matrix.mul_apply]
  simp_rw [controlizerCopy_apply]
  have hc := controlizerContraction_mul
    ((stateBit b).compose c₀).denote ((stateBit b).compose c₁).denote y (constant 0 false)
  simp only [Matrix.mul_apply, tensor_apply, compose_stateBit] at hc
  rw [hc]
  simp only [(isControlized_iff_entries d c₀).mp h₀,
    (isControlized_iff_entries e c₁).mp h₁, Equiv.apply_symm_apply]
  cases b
  · simp only [Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  · simp only [ite_true, denote_compose, Matrix.mul_apply]
    have hs : (∑ z : Register m,
        ((Real.sqrt 2 : ℂ)^(n+m) * d.denote z (Register.splitAdd n k y).1) *
          ((Real.sqrt 2 : ℂ)^(m+k) * e.denote (Register.splitAdd n k y).2 z)) =
        ((Real.sqrt 2 : ℂ)^(n+m) * (Real.sqrt 2 : ℂ)^(m+k)) *
          ∑ z : Register m,
            e.denote (Register.splitAdd n k y).2 z * d.denote z (Register.splitAdd n k y).1 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    rw [hs, ← mul_assoc, ← mul_assoc, composeControlizer_factor]

end ZX
end VyZX
