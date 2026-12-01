/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal.Coherence
public import Tests.ViCAR.Monoidal

/-!
# Structural normalization in the original relation

The five-factor normalization removes two tensor units and reassociates three
remaining objects. Native coherence supplies its equality for any lawful raw
tensor. The gate counterexample checks that this result concerns structural
syntax rather than every arrow with the same interpreted endpoints.
-/

@[expose] public section

namespace Tests.ViCAR.Coherence

open CategoryTheory _root_.ViCAR
open Tests.ViCAR.Category Tests.ViCAR.Monoidal

universe u v

/-- Remove two units before or after reassociation, with the same raw semantics. -/
theorem reassociate_remove_units {Obj : Type u} {D : CategoryData.{u, v} Obj}
    [CategoryLaws D] (M : MonoidalData D) [MonoidalLaws M] (A B C : Obj) :
    D.Rel
      (D.comp
        (M.tensorHom
          (M.tensorHom (M.rightUnitor A).hom (M.rightUnitor B).hom) (D.id C))
        (M.associator A B C).hom)
      (D.comp
        (M.associator (M.tensorObj A M.tensorUnit) (M.tensorObj B M.tensorUnit) C).hom
        (M.tensorHom (M.rightUnitor A).hom
          (M.tensorHom (M.rightUnitor B).hom (D.id C)))) :=
  M.structuralMap_rel
    (.comp
      (.whiskerRight (.tensor (.ρ_hom (.of A)) (.ρ_hom (.of B))) (.of C))
      (.α_hom (.of A) (.of B) (.of C)))
    (.comp
      (.α_hom (.tensor (.of A) .unit) (.tensor (.of B) .unit) (.of C))
      (.tensor (.ρ_hom (.of A)) (.whiskerRight (.ρ_hom (.of B)) (.of C))))

/-- The derived theorem applies to ordinary product functions through the raw adapter. -/
example (A B C : Type) :
    let M := MonoidalData.ofCategory (Type)
    let D := CategoryData.ofCategory (Type)
    D.comp
        (M.tensorHom
          (M.tensorHom (M.rightUnitor A).hom (M.rightUnitor B).hom) (D.id C))
        (M.associator A B C).hom =
      D.comp
        (M.associator (M.tensorObj A M.tensorUnit) (M.tensorObj B M.tensorUnit) C).hom
        (M.tensorHom (M.rightUnitor A).hom
          (M.tensorHom (M.rightUnitor B).hom (D.id C))) :=
  reassociate_remove_units (MonoidalData.ofCategory (Type)) A B C

/-- Coherence derives the additional unit-unit unitor equation from the existing laws. -/
example {Obj : Type u} {D : CategoryData.{u, v} Obj} [CategoryLaws D]
    (M : MonoidalData D) [MonoidalLaws M] :
    D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom :=
  M.unitors_rel

/-- Equal interpreted objects retain distinct formal tensor words. -/
example : (FreeMonoidalCategory.of () : FreeMonoidalCategory Unit) ≠
    .tensor (.of ()) (.of ()) := by
  intro h
  cases h

example : listTensor.structuralObj (.of ()) =
    listTensor.structuralObj (.tensor (.of ()) (.of ())) := rfl

/-- The non-syntactic list model also consumes the native coherence bridge. -/
example : sumData.Rel
    (listTensor.structuralMap (.comp (.l_inv (.of ())) (.l_hom (.of ()))))
    (listTensor.structuralMap (.id (.of ()))) :=
  listTensor.structuralMap_rel _ _

/-- Arbitrary gates remain distinct in the same monoidal model used for coherence. -/
theorem gates_not_collapsed :
    sumData.quotientMap (A := ()) (B := ()) [1] ≠
      sumData.quotientMap (A := ()) (B := ()) [2] := by
  intro h
  have bad := (sumData.quotientMap_eq_iff _ _).1 h
  exact (by decide : ¬ sumData.Rel (A := ()) (B := ()) [1] [2]) bad

end Tests.ViCAR.Coherence
