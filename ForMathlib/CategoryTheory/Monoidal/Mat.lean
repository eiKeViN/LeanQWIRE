/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker tensor on the native category of finite matrices

`Mat R` already uses matrices from the source index type to the target index type,
with left-to-right categorical composition given by matrix multiplication. Cartesian
products of finite index types give its Kronecker tensor. Structural arrows are the
matrices of the corresponding index equivalences.

The monoidal and symmetric structures are explicit values so consumers select this
tensor without introducing competing global instances.
-/

@[expose] public section

-- The native matrix category is a type synonym for finite index types.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

namespace CategoryTheory.Mat

open CategoryTheory MonoidalCategory
open Matrix
open scoped Kronecker Classical

attribute [local instance] FintypeCat.fintype

variable {R : Type u} [CommSemiring R]

/-- The graph matrix of an equivalence, in the native source-by-target convention. -/
def equivHom {X Y : Type u} (e : X ≃ Y) : Matrix X Y R := e.toPEquiv.toMatrix

@[simp] theorem equivHom_apply {X Y : Type u} (e : X ≃ Y) (x : X) (y : Y) :
    equivHom (R := R) e x y = if e x = y then 1 else 0 := by
  simp [equivHom, PEquiv.toMatrix_apply, eq_comm]

@[simp] theorem equivHom_mul {X Y Z : Type u} [Fintype Y]
    (e : X ≃ Y) (f : Matrix Y Z R) :
    equivHom e * f = f.submatrix e id :=
  PEquiv.toMatrix_toPEquiv_mul e f

@[simp] theorem mul_equivHom {X Y Z : Type u} [Fintype Y]
    (f : Matrix X Y R) (e : Y ≃ Z) :
    f * equivHom e = f.submatrix id e.symm :=
  PEquiv.mul_toMatrix_toPEquiv f e

@[simp] theorem equivHom_refl (X : Type u) :
    equivHom (R := R) (Equiv.refl X) = (1 : Matrix X X R) := by
  ext i j
  simp [equivHom_apply, Matrix.one_apply]

@[simp] theorem equivHom_trans {X Y Z : Type u} [Fintype Y]
    (e : X ≃ Y) (f : Y ≃ Z) :
    equivHom (R := R) e * equivHom f = equivHom (e.trans f) := by
  rw [equivHom_mul]
  ext i j
  simp [equivHom_apply]

theorem equivHom_symm {X Y : Type u} (e : X ≃ Y) :
    equivHom (R := R) e.symm = (equivHom e)ᵀ := by
  exact PEquiv.toMatrix_symm e.toPEquiv

/-- An index equivalence gives an isomorphism in the existing matrix category. -/
def isoOfEquiv {X Y : Mat R} (e : X ≃ Y) : X ≅ Y where
  hom := equivHom e
  inv := equivHom e.symm
  hom_inv_id := by
    change equivHom e * equivHom e.symm = (1 : Matrix X X R)
    ext i j
    simp [Matrix.one_apply]
  inv_hom_id := by
    change equivHom e.symm * equivHom e = (1 : Matrix Y Y R)
    ext i j
    simp [Matrix.one_apply]

@[simp] theorem isoOfEquiv_refl_hom (X : Mat R) :
    (isoOfEquiv (R := R) (Equiv.refl X)).hom = 𝟙 X := by
  ext i j
  simp [isoOfEquiv, Mat.id_apply, Matrix.one_apply]

@[simp] theorem isoOfEquiv_trans_hom {X Y Z : Mat R} (e : X ≃ Y) (f : Y ≃ Z) :
    (isoOfEquiv (R := R) e).hom ≫ (isoOfEquiv f).hom = (isoOfEquiv (e.trans f)).hom :=
  equivHom_trans e f

/-- Native composition agrees with matrix multiplication for any finite enumeration.
`FintypeCat` chooses its own enumeration; the finite sum is independent of that choice. -/
theorem comp_eq_mul {X Y Z : Mat R} [Fintype Y] (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = (show Matrix X Y R from f) * (show Matrix Y Z R from g) := by
  ext i j
  simp only [Mat.comp_apply, Matrix.mul_apply]
  apply Finset.sum_congr (by ext; simp)
  intro k _
  rfl

@[simp] theorem equivHom_comp_hom {X Y Z : Mat R} (e : X ≃ Y) (f : Y ⟶ Z) :
    (show X ⟶ Y from equivHom (R := R) e) ≫ f = f.submatrix e id :=
  equivHom_mul e f

@[simp] theorem comp_equivHom {X Y Z : Mat R} (f : X ⟶ Y) (e : Y ≃ Z) :
    f ≫ (show Y ⟶ Z from equivHom (R := R) e) = f.submatrix id e.symm :=
  mul_equivHom f e

/-- Categorical composition of equivalence matrices uses the native middle enumeration. -/
@[simp] theorem equivHom_comp {X Y Z : Mat R} (e : X ≃ Y) (f : Y ≃ Z) :
    (show X ⟶ Y from equivHom (R := R) e) ≫
      (show Y ⟶ Z from equivHom f) = equivHom (e.trans f) :=
  equivHom_trans e f

/-- Native identity is the matrix of the identity equivalence. -/
theorem id_eq_equivHom (X : Mat R) : 𝟙 X = equivHom (R := R) (Equiv.refl X) := by
  ext i j
  simp [Mat.id_apply, equivHom_apply]

/-- Product index carrier for the Kronecker tensor. -/
def tensorObj (X Y : Mat R) : Mat R := FintypeCat.of (X × Y)

/-- Kronecker product, with both factors' row and column indices retained. -/
def tensorHom {X Y X' Y' : Type u} (f : Matrix X Y R) (g : Matrix X' Y' R) :
    Matrix (X × X') (Y × Y') R := f ⊗ₖ g

@[simp] theorem tensorHom_apply {X Y X' Y' : Type u} (f : Matrix X Y R) (g : Matrix X' Y' R)
    (x : X × X') (y : Y × Y') :
    tensorHom f g x y = f x.1 y.1 * g x.2 y.2 := rfl

@[simp] theorem tensorHom_equivHom {X Y X' Y' : Type u} (e : X ≃ Y) (f : X' ≃ Y') :
    tensorHom (equivHom (R := R) e) (equivHom f) = equivHom (e.prodCongr f) := by
  ext i j
  rcases i with ⟨i, i'⟩
  rcases j with ⟨j, j'⟩
  simp only [tensorHom_apply, equivHom_apply, Equiv.prodCongr_apply]
  split_ifs <;> simp_all

/-- The Kronecker tensor operations before coherence is proved. -/
@[instance_reducible] def kroneckerStruct : MonoidalCategoryStruct (Mat R) where
  tensorObj := tensorObj (R := R)
  tensorHom := tensorHom
  whiskerLeft X _ _ f := tensorHom (1 : Matrix X X R) f
  whiskerRight {_ _} f Y := tensorHom f (1 : Matrix Y Y R)
  tensorUnit := FintypeCat.of PUnit.{u + 1}
  associator X Y Z := isoOfEquiv (R := R) (Equiv.prodAssoc X Y Z)
  leftUnitor X := isoOfEquiv (R := R) (Equiv.punitProd X)
  rightUnitor X := isoOfEquiv (R := R) (Equiv.prodPUnit X)

attribute [local instance] kroneckerStruct

set_option backward.isDefEq.respectTransparency false in
/-- The native finite matrix category with Kronecker tensor and singleton unit. -/
@[instance_reducible] def kroneckerMonoidal : MonoidalCategory (Mat R) :=
  @MonoidalCategory.ofTensorHom (Mat R) (inferInstance : Category (Mat R))
    (kroneckerStruct (R := R))
    (id_tensorHom_id := by
      intro X Y
      ext i j
      rcases i with ⟨i, i'⟩
      rcases j with ⟨j, j'⟩
      simp +instances [kroneckerStruct, tensorObj, tensorHom, Mat.id_apply, Prod.mk.injEq]
      split_ifs <;> aesop)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intro X Y Z X' Y' Z' f f' g g'
      dsimp +instances [kroneckerStruct]
      convert! (Matrix.mul_kronecker_mul (show Matrix X Y R from f)
        (show Matrix Y Z R from g) (show Matrix X' Y' R from f')
        (show Matrix Y' Z' R from g')).symm using 1
      ext i j
      simp only [CategoryTheory.Mat.comp_apply, Matrix.mul_apply]
      congr 1
      exact congrArg (fun s : Fintype (Y.obj × Y'.obj) => @Fintype.elems _ s)
        (Subsingleton.elim _ _))
    (associator_naturality := by
      intro X Y Z X' Y' Z' f g h
      let _ : Fintype ((X' × Y') × Z') := Fintype.ofFinite _
      let _ : Fintype (X × (Y × Z)) := Fintype.ofFinite _
      dsimp +instances only [kroneckerStruct]
      change tensorHom (tensorHom f g) h * equivHom (Equiv.prodAssoc X' Y' Z') =
        equivHom (Equiv.prodAssoc X Y Z) * tensorHom f (tensorHom g h)
      apply (mul_equivHom _ _).trans
      apply Eq.trans ?_ (equivHom_mul _ _).symm
      apply Matrix.ext
      intro i j
      exact mul_assoc _ _ _)
    (leftUnitor_naturality := by
      intro X Y f
      let _ : Fintype (PUnit.{u+1} × X) := Fintype.ofFinite _
      dsimp +instances only [kroneckerStruct]
      apply (mul_equivHom _ _).trans
      apply Eq.trans ?_ (equivHom_mul _ _).symm
      apply Matrix.ext
      intro i j
      simp [tensorHom_apply]
      rfl)
    (rightUnitor_naturality := by
      intro X Y f
      let _ : Fintype (X × PUnit.{u+1}) := Fintype.ofFinite _
      dsimp +instances only [kroneckerStruct]
      apply (mul_equivHom _ _).trans
      apply Eq.trans ?_ (equivHom_mul _ _).symm
      apply Matrix.ext
      intro i j
      simp [tensorHom_apply]
      rfl)
    (pentagon := by
      intro W X Y Z
      simp +instances only [kroneckerStruct, tensorObj, isoOfEquiv, id_eq_equivHom,
        tensorHom_equivHom, comp_eq_mul, equivHom_trans]
      congr 1)
    (triangle := by
      intro X Y
      simp +instances only [kroneckerStruct, tensorObj, isoOfEquiv, id_eq_equivHom,
        tensorHom_equivHom, comp_eq_mul, equivHom_trans]
      rfl)

section Symmetric

attribute [local instance] kroneckerMonoidal

@[simp] theorem kronecker_tensorHom {X Y X' Y' : Mat R}
    (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = tensorHom f g := rfl

@[simp] theorem kronecker_whiskerLeft (X : Mat R) {Y Z : Mat R} (f : Y ⟶ Z) :
    X ◁ f = tensorHom (𝟙 X) f := rfl

@[simp] theorem kronecker_whiskerRight {X Y : Mat R} (f : X ⟶ Y) (Z : Mat R) :
    f ▷ Z = tensorHom f (𝟙 Z) := rfl

@[simp] theorem kronecker_associator_hom (X Y Z : Mat R) :
    (α_ X Y Z).hom = equivHom (R := R) (Equiv.prodAssoc X Y Z) := rfl

@[simp] theorem kronecker_associator_inv (X Y Z : Mat R) :
    (α_ X Y Z).inv = equivHom (R := R) (Equiv.prodAssoc X Y Z).symm := rfl

@[simp] theorem kronecker_leftUnitor_hom (X : Mat R) :
    (λ_ X).hom = equivHom (R := R) (Equiv.punitProd X) := rfl

@[simp] theorem kronecker_rightUnitor_hom (X : Mat R) :
    (ρ_ X).hom = equivHom (R := R) (Equiv.prodPUnit X) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Swap of finite index factors equips Kronecker matrices with symmetry. -/
@[instance_reducible] def kroneckerSymmetric : SymmetricCategory (Mat R) where
  braiding X Y := isoOfEquiv (Equiv.prodComm X Y)
  braiding_naturality_left := by
    intro X Y f Z
    simp only [kronecker_whiskerLeft, kronecker_whiskerRight, isoOfEquiv, comp_eq_mul,
      mul_equivHom, equivHom_mul]
    apply Matrix.ext
    intro i j
    simp [tensorHom_apply, Matrix.submatrix_apply, Mat.id_apply, Equiv.prodComm, mul_comm, eq_comm]
    rfl
  braiding_naturality_right := by
    intro X Y Z f
    simp only [kronecker_whiskerLeft, kronecker_whiskerRight, isoOfEquiv, comp_eq_mul,
      mul_equivHom, equivHom_mul]
    apply Matrix.ext
    intro i j
    simp [tensorHom_apply, Matrix.submatrix_apply, Mat.id_apply, Equiv.prodComm, mul_comm, eq_comm]
    change (if i.1 = j.2 then f i.2 j.1 else 0) =
      if j.2 = i.1 then f i.2 j.1 else 0
    simp only [eq_comm]
  hexagon_forward := by
    intro X Y Z
    simp only [kronecker_associator_hom, kronecker_whiskerLeft, kronecker_whiskerRight,
      isoOfEquiv, id_eq_equivHom, tensorHom_equivHom, comp_eq_mul, equivHom_trans]
    rfl
  hexagon_reverse := by
    intro X Y Z
    simp only [kronecker_associator_inv, kronecker_whiskerLeft, kronecker_whiskerRight,
      isoOfEquiv, id_eq_equivHom, tensorHom_equivHom, comp_eq_mul, equivHom_trans]
    rfl
  symmetry := by
    intro X Y
    simp only [isoOfEquiv, comp_eq_mul, equivHom_trans, id_eq_equivHom]
    rfl

end Symmetric

end CategoryTheory.Mat
