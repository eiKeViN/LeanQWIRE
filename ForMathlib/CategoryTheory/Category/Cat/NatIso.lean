/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Quotient

/-!
# Categories with functors identified up to natural isomorphism

The congruence quotients functors, while retaining the original category objects.
It uses Mathlib's ordinary category quotient and isomorphism relation on each
functor category.
-/

@[expose] public section

namespace CategoryTheory.Cat

universe v u

/-- The hom relation identifying naturally isomorphic functors. -/
def natIsoRel : HomRel Cat.{v, u} :=
  fun _ _ F G => IsIsomorphic F.toFunctor G.toFunctor

instance natIsoRel_congruence : Congruence natIsoRel.{v, u} where
  equivalence {X Y} := (isIsomorphicSetoid (X ⥤ Y)).iseqv.comap
    (fun F : X ⟶ Y => F.toFunctor)
  comp_left := by
    rintro X Y Z F G H ⟨e⟩
    exact ⟨Functor.isoWhiskerLeft F.toFunctor e⟩
  comp_right := by
    rintro X Y Z F G H ⟨e⟩
    exact ⟨Functor.isoWhiskerRight e H.toFunctor⟩

set_option linter.checkUnivs false in
/-- Categories and functors modulo natural isomorphism. -/
abbrev ModuloNatIso := CategoryTheory.Quotient natIsoRel.{v, u}

/-- Project functors to their natural-isomorphism classes. -/
def natIsoProjection : Cat.{v, u} ⥤ ModuloNatIso.{v, u} :=
  CategoryTheory.Quotient.functor natIsoRel

instance : natIsoProjection.{v, u}.Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor natIsoRel).Full

instance : natIsoProjection.{v, u}.EssSurj :=
  inferInstanceAs (CategoryTheory.Quotient.functor natIsoRel).EssSurj

/-- The quotient identifies exactly naturally isomorphic functors. -/
theorem natIsoProjection_map_eq_iff {C D : Cat.{v, u}} (F G : C ⟶ D) :
    natIsoProjection.map F = natIsoProjection.map G ↔
      Nonempty (F.toFunctor ≅ G.toFunctor) :=
  CategoryTheory.Quotient.functor_map_eq_iff natIsoRel F G

/-- An equivalence gives an isomorphism of objects in Cat modulo natural isomorphism. -/
def equivalenceToNatIsoQuotientIso {C D : Cat.{v, u}} (e : C ≌ D) :
    natIsoProjection.obj C ≅ natIsoProjection.obj D where
  hom := natIsoProjection.map e.functor.toCatHom
  inv := natIsoProjection.map e.inverse.toCatHom
  hom_inv_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact (natIsoProjection_map_eq_iff _ _).2 ⟨e.unitIso.symm⟩
  inv_hom_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    exact (natIsoProjection_map_eq_iff _ _).2 ⟨e.counitIso⟩

/-- Isomorphic quotient objects mean equivalent categories, without identifying objects. -/
theorem nonempty_natIsoProjection_obj_iso_iff (C D : Cat.{v, u}) :
    Nonempty (natIsoProjection.obj C ≅ natIsoProjection.obj D) ↔ Nonempty (C ≌ D) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨F, hF⟩ := natIsoProjection.map_surjective e.hom
    obtain ⟨G, hG⟩ := natIsoProjection.map_surjective e.inv
    have hFG : natIsoProjection.map (F ≫ G) = natIsoProjection.map (𝟙 C) := by
      simpa only [Functor.map_comp, Functor.map_id, hF, hG] using e.hom_inv_id
    have hGF : natIsoProjection.map (G ≫ F) = natIsoProjection.map (𝟙 D) := by
      simpa only [Functor.map_comp, Functor.map_id, hF, hG] using e.inv_hom_id
    obtain ⟨η⟩ := (natIsoProjection_map_eq_iff _ _).1 hFG
    obtain ⟨ε⟩ := (natIsoProjection_map_eq_iff _ _).1 hGF
    exact ⟨CategoryTheory.Equivalence.mk F.toFunctor G.toFunctor η.symm ε⟩
  · rintro ⟨e⟩
    exact ⟨equivalenceToNatIsoQuotientIso e⟩

/-- Isomorphism classes of objects descend through natural-isomorphism classes of functors. -/
def moduloNatIsoIsomorphismClasses : ModuloNatIso.{v, u} ⥤ Type u :=
  CategoryTheory.Quotient.lift natIsoRel isomorphismClasses (by
    intro C D F G h
    ext X
    refine _root_.Quotient.inductionOn X (fun X => ?_)
    obtain ⟨e⟩ := h
    exact _root_.Quotient.sound ⟨e.app X⟩)

/-- Descent agrees with the original isomorphism-class functor on representatives. -/
def natIsoProjectionCompIsomorphismClasses :
    natIsoProjection ⋙ moduloNatIsoIsomorphismClasses.{v, u} ≅ isomorphismClasses :=
  CategoryTheory.Quotient.lift.isLift _ _ _

end CategoryTheory.Cat
