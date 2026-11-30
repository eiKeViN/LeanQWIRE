/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.Cat.NatIso
public import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Natural-isomorphism classes without a ViCAR dependency -/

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

end Tests.ForMathlib.CatNatIso
