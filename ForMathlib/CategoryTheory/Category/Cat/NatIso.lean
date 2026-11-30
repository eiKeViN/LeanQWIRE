/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Whiskering

/-! # Categories with functors identified up to natural isomorphism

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

/-- The quotient identifies exactly naturally isomorphic functors. -/
theorem natIsoProjection_map_eq_iff {C D : Cat.{v, u}} (F G : C ⟶ D) :
    natIsoProjection.map F = natIsoProjection.map G ↔
      Nonempty (F.toFunctor ≅ G.toFunctor) :=
  CategoryTheory.Quotient.functor_map_eq_iff natIsoRel F G

end CategoryTheory.Cat
