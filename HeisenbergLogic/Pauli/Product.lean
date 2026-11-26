/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Pauli.Interpretation
public import Mathlib.Algebra.BigOperators.Fin

/-! # Exact products of Pauli strings

Pauli labels multiply executably, accompanied by a natural exponent of `i`. The exponent is
accumulated without reduction modulo four. The matrix theorem keeps the scalar exactly and
uses the existing tensor-local interpretation at every width, including the vacuum register.
-/

@[expose] public section

namespace HeisenbergLogic
namespace Pauli

/-- The Pauli label of an ordered product, with its scalar recorded separately. -/
def product : Pauli → Pauli → Pauli
  | .i, p => p
  | p, .i => p
  | .x, .x | .y, .y | .z, .z => .i
  | .x, .y | .y, .x => .z
  | .x, .z | .z, .x => .y
  | .y, .z | .z, .y => .x

/-- The exponent of `i` in the ordered Pauli product: cyclic products use 1 and reverse
products use 3. Equal labels and identity factors use 0. -/
def productPhase : Pauli → Pauli → Nat
  | .x, .y | .y, .z | .z, .x => 1
  | .y, .x | .z, .y | .x, .z => 3
  | _, _ => 0

@[simp] theorem product_i_left (p : Pauli) : product .i p = p := rfl
@[simp] theorem product_i_right (p : Pauli) : product p .i = p := by cases p <;> rfl
@[simp] theorem product_self (p : Pauli) : product p p = .i := by cases p <;> rfl
@[simp] theorem productPhase_i_left (p : Pauli) : productPhase .i p = 0 := rfl
@[simp] theorem productPhase_i_right (p : Pauli) : productPhase p .i = 0 := by cases p <;> rfl
@[simp] theorem productPhase_self (p : Pauli) : productPhase p p = 0 := by cases p <;> rfl

/-- The executable local product table preserves all complex scalar phases. -/
theorem unitary_product_val (p r : Pauli) :
    (unitary p).val * (unitary r).val =
      (Complex.I ^ productPhase p r) • (unitary (product p r)).val := by
  cases p <;> cases r <;> ext a b <;> cases a <;> cases b <;>
    simp [unitary, product, productPhase, SQIR.qubitUnitary, Qubit.X, Qubit.Y, Qubit.Z,
      Matrix.mul_apply, finTwoEquiv, pow_succ]

/-- Ordered Pauli multiplication is valid at any actual coordinate with all spectators. -/
theorem at_product_val {n : Nat} (q : Fin n) (p r : Pauli) :
    (Pauli.at q p).val * (Pauli.at q r).val =
      (Complex.I ^ productPhase p r) • (Pauli.at q (product p r)).val := by
  have hm : (Pauli.at q p).val * (Pauli.at q r).val =
      (Matrix.unitaryAt q (unitary p * unitary r)).val := by
    rw [Matrix.unitaryAt_mul]
    rfl
  rw [hm]
  ext a b
  simp only [Pauli.at, Matrix.unitaryAt_apply, Matrix.UnitaryGroup.mul_val]
  rw [unitary_product_val]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.unitaryAt_apply]
  ring

end Pauli
namespace PauliString

/-- Pointwise Pauli label multiplication. The accumulated scalar is `productPhase`. -/
def product {n : Nat} (p r : PauliString n) : PauliString n :=
  fun q => Pauli.product (p q) (r q)

/-- Natural phase exponent of the ordered string product, accumulated across coordinates. -/
def productPhase {n : Nat} (p r : PauliString n) : Nat :=
  ∑ q, Pauli.productPhase (p q) (r q)

@[simp] theorem product_identity_left {n : Nat} (p : PauliString n) :
    product (identity n) p = p := by funext q; simp [product, identity]

@[simp] theorem product_identity_right {n : Nat} (p : PauliString n) :
    product p (identity n) = p := by funext q; simp [product, identity]

@[simp] theorem product_self {n : Nat} (p : PauliString n) :
    product p p = identity n := by funext q; simp [product, identity]

@[simp] theorem productPhase_identity_left {n : Nat} (p : PauliString n) :
    productPhase (identity n) p = 0 := by simp [productPhase, identity]

@[simp] theorem productPhase_identity_right {n : Nat} (p : PauliString n) :
    productPhase p (identity n) = 0 := by simp [productPhase, identity]

@[simp] theorem productPhase_self {n : Nat} (p : PauliString n) :
    productPhase p p = 0 := by simp [productPhase]

private theorem matrix_eq_prod {n : Nat} (p : PauliString n) :
    matrix p = (List.ofFn (fun q => (Pauli.at q (p q)).val)).prod := by
  change (Matrix.unitaryGroup (SQIR.Register n) ℂ).subtype
    (List.ofFn (fun q => Pauli.at q (p q))).prod = _
  rw [map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, Submonoid.subtype_apply]

private theorem matrix_product_list {n : Nat} (p r : PauliString n)
    (l : List (Fin n)) (hn : l.Nodup) :
    (l.map (fun q => (Pauli.at q (p q)).val)).prod *
      (l.map (fun q => (Pauli.at q (r q)).val)).prod =
    (Complex.I ^ (l.map (fun q => Pauli.productPhase (p q) (r q))).sum) •
      (l.map (fun q => (Pauli.at q (Pauli.product (p q) (r q))).val)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hn with ⟨ha, hl⟩
    have hc : Commute (Pauli.at a (r a)).val
        (l.map (fun q => (Pauli.at q (p q)).val)).prod := by
      apply Commute.list_prod_right
      intro M hM
      rcases List.mem_map.mp hM with ⟨q, hq, rfl⟩
      have haq : a ≠ q := by intro heq; subst q; exact ha hq
      exact congrArg (fun U : Matrix.unitaryGroup (SQIR.Register n) ℂ => U.val)
        (Pauli.at_commute haq (r a) (p q)).eq
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      _ = ((Pauli.at a (p a)).val * (Pauli.at a (r a)).val) *
          ((l.map (fun q => (Pauli.at q (p q)).val)).prod *
            (l.map (fun q => (Pauli.at q (r q)).val)).prod) := by
        rw [mul_assoc, ← mul_assoc (l.map (fun q => (Pauli.at q (p q)).val)).prod,
          ← hc.eq]
        simp only [mul_assoc]
      _ = _ := by
        rw [Pauli.at_product_val, ih hl, smul_mul_smul_comm, ← pow_add]

/-- Executable string multiplication agrees with exact matrices at arbitrary register width. -/
theorem matrix_product {n : Nat} (p r : PauliString n) :
    matrix p * matrix r = (Complex.I ^ productPhase p r) • matrix (product p r) := by
  have h := matrix_product_list p r (List.ofFn (fun q : Fin n => q))
    (List.nodup_ofFn.mpr Function.injective_id)
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, productPhase,
    matrix_eq_prod, product] using h

end PauliString
end HeisenbergLogic
