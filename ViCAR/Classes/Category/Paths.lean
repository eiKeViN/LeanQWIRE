/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Free categorical interpretation of raw indexing arrows

`RawCarrier` tags a raw choice of arrows without imposing its identity or
composition equations. Its free path category therefore interprets a raw diagram
using only laws in the target. This construction is deliberately separate from
the exact hom quotient, which requires source laws.
-/

@[expose] public section

universe u v u' v'

namespace ViCAR

open CategoryTheory

/-- Raw objects tagged by the selected data; only the underlying quiver is used. -/
structure RawCarrier {Obj : Type u} (D : CategoryData.{u,v} Obj) where
  obj : Obj

instance {Obj : Type u} (D : CategoryData.{u,v} Obj) : Quiver.{v} (RawCarrier D) where
  Hom A B := D.Hom A.obj B.obj

namespace RawFunctor

variable {Obj : Type u} {Obj' : Type u'}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'} [CategoryLaws E]

/-- Interpret generating arrows in the target quotient, with no source laws. -/
def toPrefunctor (F : RawFunctor D E) : RawCarrier D ⥤q E.QuotientCat where
  obj A := ⟨F.obj A.obj⟩
  map f := E.quotientMap (F.map f)

/-- Interpret all free paths by native composition in the lawful target. -/
def toPaths (F : RawFunctor D E) : Paths (RawCarrier D) ⥤ E.QuotientCat :=
  Paths.lift F.toPrefunctor

@[simp] theorem toPaths_obj (F : RawFunctor D E) (A : RawCarrier D) :
    F.toPaths.obj A = ⟨F.obj A.obj⟩ := rfl

@[simp] theorem toPaths_map_toPath (F : RawFunctor D E)
    {A B : RawCarrier D} (f : A ⟶ B) :
    F.toPaths.map f.toPath = E.quotientMap (F.map f) :=
  Paths.lift_toPath F.toPrefunctor f

/-- The native path interpretation is uniquely determined by its generating arrows. -/
theorem toPaths_unique (F : RawFunctor D E) (G : Paths (RawCarrier D) ⥤ E.QuotientCat)
    (h : Paths.of (RawCarrier D) ⋙q G.toPrefunctor = F.toPrefunctor) :
    G = F.toPaths := Paths.lift_unique F.toPrefunctor G h

end RawFunctor

end ViCAR
