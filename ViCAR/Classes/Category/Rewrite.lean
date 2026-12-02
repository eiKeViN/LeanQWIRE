/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category

/-!
# Rewriting in a raw category's semantic relation

The relation API transports proofs through composition without equating raw
representatives. The laws of the selected raw category justify every transport.
-/

@[expose] public section

universe u v

namespace ViCAR.CategoryData

variable {Obj : Type u} (D : CategoryData.{u,v} Obj) [CategoryLaws D]

/-- Every raw arrow is semantically equivalent to itself. -/
@[simp, refl] theorem rel_refl {A B : Obj} (f : D.Hom A B) : D.Rel f f :=
  (CategoryLaws.equiv A B).refl f

/-- Reverse a semantic equivalence without changing its underlying relation. -/
@[symm] theorem rel_symm {A B : Obj} {f g : D.Hom A B} (h : D.Rel f g) :
    D.Rel g f :=
  (CategoryLaws.equiv A B).symm h

/-- Compose semantic equivalences, retaining the selected raw category. -/
@[trans] theorem rel_trans {A B : Obj} {f g h : D.Hom A B}
    (hfg : D.Rel f g) (hgh : D.Rel g h) : D.Rel f h :=
  (CategoryLaws.equiv A B).trans hfg hgh

/-- Replace both sides of a semantic comparison by equivalent representatives. -/
theorem rel_congr {A B : Obj} {f f' g g' : D.Hom A B}
    (hf : D.Rel f f') (hg : D.Rel g g') : (D.Rel f g ↔ D.Rel f' g') := by
  constructor
  · intro h
    exact D.rel_trans (D.rel_trans (D.rel_symm hf) h) hg
  · intro h
    exact D.rel_trans (D.rel_trans hf h) (D.rel_symm hg)

/-- Composing a semantic equality with a fixed arrow on its left preserves it. -/
theorem rel_comp_left {A B C : Obj} (f : D.Hom A B) {g h : D.Hom B C}
    (hgh : D.Rel g h) : D.Rel (D.comp f g) (D.comp f h) :=
  CategoryLaws.comp_congr (D.rel_refl f) hgh

/-- Composing a semantic equality with a fixed arrow on its right preserves it. -/
theorem rel_comp_right {A B C : Obj} {f g : D.Hom A B} (hfg : D.Rel f g)
    (h : D.Hom B C) : D.Rel (D.comp f h) (D.comp g h) :=
  CategoryLaws.comp_congr hfg (D.rel_refl h)

/-- Remove a left identity inside a semantic comparison. -/
theorem rel_id_comp_iff {A B : Obj} (f g : D.Hom A B) :
    D.Rel (D.comp (D.id A) f) g ↔ D.Rel f g :=
  D.rel_congr (CategoryLaws.id_comp f) (D.rel_refl g)

/-- Remove a right identity inside a semantic comparison. -/
theorem rel_comp_id_iff {A B : Obj} (f g : D.Hom A B) :
    D.Rel (D.comp f (D.id B)) g ↔ D.Rel f g :=
  D.rel_congr (CategoryLaws.comp_id f) (D.rel_refl g)

/-- Reassociate sequential composition inside a semantic comparison. -/
theorem rel_assoc_iff {A B C E : Obj}
    (f : D.Hom A B) (g : D.Hom B C) (h : D.Hom C E) (k : D.Hom A E) :
    D.Rel (D.comp (D.comp f g) h) k ↔ D.Rel (D.comp f (D.comp g h)) k :=
  D.rel_congr (CategoryLaws.assoc f g h) (D.rel_refl k)

end ViCAR.CategoryData
