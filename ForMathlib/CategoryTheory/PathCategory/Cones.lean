/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Cones over a free path category

Compatibility with the generating edges of a quiver is equivalent to compatibility
with every path. These characterizations construct native cones and cocones from
generator equations without requiring the indexing quiver to be a category.
-/

@[expose] public section

universe u v u' v'

namespace CategoryTheory.Paths

open Limits

variable {V : Type u} [Quiver.{v} V] {C : Type u'} [Category.{v'} C]
  (F : Paths V ⥤ C) {X : C}

/-- Cone equations on all paths are exactly the equations on generating edges. -/
theorem cone_compatible_iff (leg : (i : V) → X ⟶ F.obj i) :
    (∀ (i j : Paths V) (p : i ⟶ j), leg i ≫ F.map p = leg j) ↔
      ∀ (i j : V) (f : i ⟶ j), leg i ≫ F.map f.toPath = leg j := by
  refine ⟨fun h i j f => h i j f.toPath, ?_⟩
  intro h i j p
  refine Paths.induction (P := fun {i j} p => leg i ≫ F.map p = leg j) ?_ ?_ p
  · intro i
    simp
  · intro i j k p f ih
    rw [F.map_comp, ← Category.assoc, ih]
    exact h j k f

/-- Cocone equations on all paths are exactly the equations on generating edges. -/
theorem cocone_compatible_iff (leg : (i : V) → F.obj i ⟶ X) :
    (∀ (i j : Paths V) (p : i ⟶ j), F.map p ≫ leg j = leg i) ↔
      ∀ (i j : V) (f : i ⟶ j), F.map f.toPath ≫ leg j = leg i := by
  refine ⟨fun h i j f => h i j f.toPath, ?_⟩
  intro h i j p
  refine Paths.induction (P := fun {i j} p => F.map p ≫ leg j = leg i) ?_ ?_ p
  · intro i
    simp
  · intro i j k p f ih
    rw [F.map_comp, Category.assoc]
    change F.map p ≫ (F.map f.toPath ≫ leg k) = leg i
    exact (congrArg (fun q => F.map p ≫ q) (h j k f)).trans ih

/-- Construct a native cone using only equations on the original quiver. -/
def coneOfGenerators (leg : (i : V) → X ⟶ F.obj i)
    (comm : ∀ (i j : V) (f : i ⟶ j), leg i ≫ F.map f.toPath = leg j) : Cone F where
  pt := X
  π :=
    { app := leg
      naturality := by
        intro i j p
        simpa using ((cone_compatible_iff F leg).2 comm i j p).symm }

@[simp] theorem coneOfGenerators_π_app (leg : (i : V) → X ⟶ F.obj i)
    (comm : ∀ (i j : V) (f : i ⟶ j), leg i ≫ F.map f.toPath = leg j) (i : V) :
    (coneOfGenerators F leg comm).π.app i = leg i := rfl

/-- Construct a native cocone using only equations on the original quiver. -/
def coconeOfGenerators (leg : (i : V) → F.obj i ⟶ X)
    (comm : ∀ (i j : V) (f : i ⟶ j), F.map f.toPath ≫ leg j = leg i) : Cocone F where
  pt := X
  ι :=
    { app := leg
      naturality := by
        intro i j p
        simpa using (cocone_compatible_iff F leg).2 comm i j p }

@[simp] theorem coconeOfGenerators_ι_app (leg : (i : V) → F.obj i ⟶ X)
    (comm : ∀ (i j : V) (f : i ⟶ j), F.map f.toPath ≫ leg j = leg i) (i : V) :
    (coconeOfGenerators F leg comm).ι.app i = leg i := rfl

end CategoryTheory.Paths
