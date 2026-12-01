/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import ViCAR.Classes.Monoidal

/-!
# Structural coherence in the original raw relation

Mathlib's free monoidal syntax retains formal tensor words, so its thinness applies
only to parallel structural expressions. Interpreting that syntax in a selected raw
tensor and its quotient reflects native coherence back to the original relation.
Arbitrary raw arrows and braidings are not constructors of this syntax.
-/

@[expose] public section

namespace ViCAR.MonoidalData

open CategoryTheory
open scoped MonoidalCategory

universe u v

variable {Obj : Type u} {D : CategoryData.{u, v} Obj} [CategoryLaws D]
  (M : MonoidalData D) [MonoidalLaws M]

/-- Interpret formal tensor words using the chosen quotient tensor. -/
def structuralFunctor : FreeMonoidalCategory Obj ⥤ D.QuotientCat :=
  @FreeMonoidalCategory.project Obj D.QuotientCat _ M.monoidalCategory
    (fun A => (⟨A⟩ : D.QuotientCat))

/-- The actual raw object underlying a formal tensor word. -/
def structuralObj (X : FreeMonoidalCategory Obj) : Obj := (M.structuralFunctor.obj X).obj

@[simp] theorem structuralObj_of (A : Obj) : M.structuralObj (.of A) = A := rfl

@[simp] theorem structuralObj_unit :
    M.structuralObj (𝟙_ (FreeMonoidalCategory Obj)) = M.tensorUnit := rfl

@[simp] theorem structuralObj_tensor (X Y : FreeMonoidalCategory Obj) :
    M.structuralObj (X ⊗ Y) = M.tensorObj (M.structuralObj X) (M.structuralObj Y) := rfl

/-- Evaluate structural syntax on raw representatives, retaining source operations. -/
def structuralMap : {X Y : FreeMonoidalCategory Obj} →
    FreeMonoidalCategory.Hom X Y → D.Hom (M.structuralObj X) (M.structuralObj Y)
  | _, _, .id X => D.id (M.structuralObj X)
  | _, _, .α_hom X Y Z => (M.associator _ _ _).hom
  | _, _, .α_inv X Y Z => (M.associator _ _ _).inv
  | _, _, .l_hom X => (M.leftUnitor _).hom
  | _, _, .l_inv X => (M.leftUnitor _).inv
  | _, _, .ρ_hom X => (M.rightUnitor _).hom
  | _, _, .ρ_inv X => (M.rightUnitor _).inv
  | _, _, .comp f g => D.comp (structuralMap f) (structuralMap g)
  | _, _, .whiskerLeft X f => M.tensorHom (D.id (M.structuralObj X)) (structuralMap f)
  | _, _, .whiskerRight f X => M.tensorHom (structuralMap f) (D.id (M.structuralObj X))
  | _, _, .tensor f g => M.tensorHom (structuralMap f) (structuralMap g)

/-- Raw evaluation agrees with native evaluation of the same structural expression. -/
@[simp] theorem quotientMap_structuralMap {X Y : FreeMonoidalCategory Obj}
    (f : FreeMonoidalCategory.Hom X Y) :
    D.quotientMap (M.structuralMap f) =
      M.structuralFunctor.map (FreeMonoidalCategory.homMk f) := by
  induction f with
  | id X => rfl
  | α_hom X Y Z => rfl
  | α_inv X Y Z => rfl
  | l_hom X => rfl
  | l_inv X => rfl
  | ρ_hom X => rfl
  | ρ_inv X => rfl
  | comp f g hf hg =>
      change D.quotientMap (M.structuralMap f) ≫ D.quotientMap (M.structuralMap g) =
        M.structuralFunctor.map (FreeMonoidalCategory.homMk f) ≫
          M.structuralFunctor.map (FreeMonoidalCategory.homMk g)
      exact congrArg₂ (· ≫ ·) hf hg
  | whiskerLeft X f hf =>
      change M.quotientTensor (D.quotientMap (D.id _))
        (D.quotientMap (M.structuralMap f)) = _
      rw [hf]
      rfl
  | whiskerRight f X hf =>
      change M.quotientTensor (D.quotientMap (M.structuralMap f))
        (D.quotientMap (D.id _)) = _
      rw [hf]
      rfl
  | tensor f g hf hg =>
      change M.quotientTensor (D.quotientMap (M.structuralMap f))
        (D.quotientMap (M.structuralMap g)) = _
      rw [hf, hg]
      rfl

/-- Parallel formal structural expressions are equal in the original semantic relation. -/
theorem structuralMap_rel {X Y : FreeMonoidalCategory Obj}
    (f g : FreeMonoidalCategory.Hom X Y) : D.Rel (M.structuralMap f) (M.structuralMap g) := by
  apply (D.quotientMap_eq_iff _ _).1
  rw [quotientMap_structuralMap, quotientMap_structuralMap]
  exact congrArg M.structuralFunctor.map (Subsingleton.elim _ _)

/-- Left and right unitors of the tensor unit agree semantically. -/
theorem unitors_rel :
    D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom :=
  M.structuralMap_rel (.l_hom .unit) (.ρ_hom .unit)

end ViCAR.MonoidalData
