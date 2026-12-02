/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.Cat.NatIso
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Natural-isomorphism classes without a ViCAR dependency
-/

@[expose] public section

namespace Tests.ForMathlib.CatNatIso

open CategoryTheory

def identity : Codiscrete Bool ⥤ Codiscrete Bool := 𝟭 _
def constant : Codiscrete Bool ⥤ Codiscrete Bool := Codiscrete.functor (fun _ => false)

example : identity ≠ constant := by
  intro h
  have e := congrArg (fun F : Codiscrete Bool ⥤ Codiscrete Bool => (F.obj ⟨true⟩).as) h
  exact Bool.noConfusion e

example : Cat.natIsoProjection.map identity.toCatHom =
    Cat.natIsoProjection.map constant.toCatHom :=
  (Cat.natIsoProjection_map_eq_iff _ _).2 ⟨Codiscrete.natIso⟩

def emptyFunctor : Codiscrete PUnit ⥤ Type := (Functor.const _).obj PEmpty
def unitFunctor : Codiscrete PUnit ⥤ Type := (Functor.const _).obj PUnit

/-- Nonisomorphic functors remain distinct: a reverse component would map unit to empty. -/
example : Cat.natIsoProjection.map emptyFunctor.toCatHom ≠
    Cat.natIsoProjection.map unitFunctor.toCatHom := by
  intro h
  obtain ⟨e⟩ := (Cat.natIsoProjection_map_eq_iff _ _).1 h
  have f := e.inv.app ⟨PUnit.unit⟩
  change PUnit ⟶ PEmpty at f
  exact PEmpty.elim (f PUnit.unit)

/-- The quotient projection exposes native lifting capabilities at its public name. -/
example : Cat.natIsoProjection.Full := inferInstance
example : Cat.natIsoProjection.EssSurj := inferInstance

example {C D : Cat} (f : Cat.natIsoProjection.obj C ⟶ Cat.natIsoProjection.obj D) :
    ∃ F : C ⟶ D, Cat.natIsoProjection.map F = f :=
  Cat.natIsoProjection.map_surjective f

/-- Two and one codiscrete objects are equivalent without a bijection of their objects. -/
def collapseEquivalence : Codiscrete Bool ≌ Codiscrete PUnit.{1} :=
  CategoryTheory.Equivalence.mk
    (Codiscrete.functor (fun _ => PUnit.unit))
    (Codiscrete.functor (fun _ => false)) Codiscrete.natIso Codiscrete.natIso

theorem no_object_bijection : ¬ Nonempty (Codiscrete Bool ≃ Codiscrete PUnit.{1}) := by
  rintro ⟨e⟩
  have h : e ⟨true⟩ = e ⟨false⟩ := by
    apply Codiscrete.ext
    exact Subsingleton.elim _ _
  have h' := congrArg (fun x : Codiscrete Bool => x.as) (e.injective h)
  exact Bool.noConfusion h'

/-- Equivalent categories become isomorphic quotient objects despite that obstruction. -/
def collapseQuotientIso :
    Cat.natIsoProjection.obj (Cat.of (Codiscrete Bool)) ≅
      Cat.natIsoProjection.obj (Cat.of (Codiscrete PUnit.{1})) :=
  Cat.equivalenceToNatIsoQuotientIso collapseEquivalence

example : Nonempty (Codiscrete Bool ≌ Codiscrete PUnit.{1}) :=
  (Cat.nonempty_natIsoProjection_obj_iso_iff _ _).1 ⟨collapseQuotientIso⟩

/-- A quotient-object isomorphism transports object-isomorphism classes functorially. -/
def collapseIsomorphismClassesIso :
    Cat.moduloNatIsoIsomorphismClasses.obj
      (Cat.natIsoProjection.obj (Cat.of (Codiscrete Bool))) ≅
    Cat.moduloNatIsoIsomorphismClasses.obj
      (Cat.natIsoProjection.obj (Cat.of (Codiscrete PUnit.{1}))) :=
  Cat.moduloNatIsoIsomorphismClasses.mapIso collapseQuotientIso

example : Cat.natIsoProjection ⋙ Cat.moduloNatIsoIsomorphismClasses ≅
    isomorphismClasses := Cat.natIsoProjectionCompIsomorphismClasses

example : Cat.moduloNatIsoIsomorphismClasses.map
    (Cat.natIsoProjection.map identity.toCatHom) =
      isomorphismClasses.map identity.toCatHom := rfl

end Tests.ForMathlib.CatNatIso
