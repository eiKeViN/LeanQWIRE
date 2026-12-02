/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Monoidal
public import ViCAR.Classes.Monoidal.Coherence

/-!
# Explicit tensor selection

The two native tensors have different carriers and units. Raw structural
interpretation retains its own chosen tensor even when the quotient is locally
equipped with the other one.
-/

@[expose] public section

namespace Tests.ViCAR.InstanceSelection

open CategoryTheory _root_.ViCAR
open scoped MonoidalCategory

universe u

section NativeProduct

attribute [local instance] RelCat.productMonoidal

example (X Y : RelCat.{u}) : X ⊗ Y = (X × Y : RelCat.{u}) := rfl

example : 𝟙_ RelCat.{u} = (PUnit : RelCat.{u}) := rfl

end NativeProduct

section NativeSum

attribute [local instance] RelCat.sumMonoidal

example (X Y : RelCat.{u}) : X ⊗ Y = (X ⊕ Y : RelCat.{u}) := rfl

example : 𝟙_ RelCat.{u} = (PEmpty : RelCat.{u}) := rfl

end NativeSum

abbrev relData : CategoryData RelCat.{u} := CategoryData.ofCategory RelCat.{u}

abbrev rawProduct : MonoidalData relData.{u} :=
  @MonoidalData.ofCategory RelCat.{u} _ RelCat.productMonoidal

abbrev rawSum : MonoidalData relData.{u} :=
  @MonoidalData.ofCategory RelCat.{u} _ RelCat.sumMonoidal

private instance : MonoidalLaws rawProduct.{u} :=
  @MonoidalData.ofCategory_laws RelCat.{u} _ RelCat.productMonoidal

private instance : MonoidalLaws rawSum.{u} :=
  @MonoidalData.ofCategory_laws RelCat.{u} _ RelCat.sumMonoidal

section RawProductWithAmbientSum

local instance : MonoidalCategory (CategoryData.QuotientCat relData) :=
  MonoidalData.monoidalCategory rawSum

example (X Y : RelCat.{u}) :
    rawProduct.structuralObj (.tensor (.of X) (.of Y)) = (X × Y : RelCat.{u}) := rfl

example : rawProduct.structuralObj .unit = (PUnit : RelCat.{u}) := rfl

example (X Y : relData.QuotientCat) :
    (X ⊗ Y).obj = (X.obj ⊕ Y.obj : RelCat.{u}) := rfl

end RawProductWithAmbientSum

section RawSumWithAmbientProduct

local instance : MonoidalCategory (CategoryData.QuotientCat relData) :=
  MonoidalData.monoidalCategory rawProduct

example (X Y : RelCat.{u}) :
    rawSum.structuralObj (.tensor (.of X) (.of Y)) = (X ⊕ Y : RelCat.{u}) := rfl

example : rawSum.structuralObj .unit = (PEmpty : RelCat.{u}) := rfl

example (X Y : relData.QuotientCat) :
    (X ⊗ Y).obj = (X.obj × Y.obj : RelCat.{u}) := rfl

end RawSumWithAmbientProduct

end Tests.ViCAR.InstanceSelection
