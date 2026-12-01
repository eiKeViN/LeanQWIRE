/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.ViCAR.Cat
public import ViCAR.Classes.Category.Native

/-!
# Compatibility of the raw native-category adapters
-/

@[expose] public section

namespace Tests.ViCAR.Native

open CategoryTheory _root_.ViCAR

example (C : Type*) [Category* C] (X Y : C) (f : X ⟶ Y) :
    (CategoryData.equalityFunctor C).map ((CategoryData.ofCategory C).quotientMap f) = f := rfl

example (C : Type*) [Category* C] : (CategoryData.equalityFunctor C).IsEquivalence :=
  inferInstance

example (C : Type*) [Category* C] (r : HomRel C) [Congruence r] :
    (CategoryData.congruenceFunctor C r).IsEquivalence := inferInstance

open _root_.ViCAR.Models Tests.ViCAR.Cat

example : (CategoryData.congruenceFunctor CategoryTheory.Cat catNatIsoRel).map
    (catData.quotientMap boolIdentity.toCatHom) = catProjection.map boolIdentity.toCatHom := rfl

/-- The representation bridge still identifies unequal, naturally isomorphic functors. -/
example : (CategoryData.congruenceFunctor CategoryTheory.Cat catNatIsoRel).map
      (catData.quotientMap boolIdentity.toCatHom) =
    (CategoryData.congruenceFunctor CategoryTheory.Cat catNatIsoRel).map
      (catData.quotientMap boolConstant.toCatHom) :=
  boolFunctors_sameClass

end Tests.ViCAR.Native
