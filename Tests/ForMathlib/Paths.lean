/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.PathCategory.Cones
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Generator cones for a quiver without identities

The two generators act differently on natural numbers: increment, then double.
Cones and cocones specified only on these generators automatically commute with
their two-edge composite. The source quiver cannot even support identity arrows.
-/

@[expose] public section

namespace Tests.ForMathlib.Paths

open CategoryTheory CategoryTheory.Limits

inductive Vertex
  | start | middle | finish

inductive Edge : Vertex → Vertex → Type
  | increment : Edge .start .middle
  | double : Edge .middle .finish

instance : Quiver Vertex := ⟨Edge⟩

/-- The selected quiver has no possible family of identity arrows. -/
theorem no_identity_arrows : ¬ Nonempty ((i : Vertex) → i ⟶ i) := by
  rintro ⟨identity⟩
  cases identity .start

/-- Generators are interpreted without choosing any source identities or compositions. -/
def generators : Vertex ⥤q Type where
  obj _ := Nat
  map f := match f with
    | .increment => ↾fun n => n + 1
    | .double => ↾fun n => 2 * n

abbrev diagram : CategoryTheory.Paths Vertex ⥤ Type := CategoryTheory.Paths.lift generators

def twoSteps :
    (CategoryTheory.Paths.of Vertex).obj .start ⟶
      (CategoryTheory.Paths.of Vertex).obj .finish :=
  (CategoryTheory.Paths.of Vertex).map Edge.increment ≫
    (CategoryTheory.Paths.of Vertex).map Edge.double

/-- Free composition keeps the order of the two distinct generator maps. -/
example : diagram.map twoSteps = ↾fun n : Nat => 2 * (n + 1) := by
  rw [twoSteps, Functor.map_comp]
  simp only [CategoryTheory.Paths.of_map]
  rfl

def coneLeg : (i : Vertex) → (Nat : Type) ⟶ diagram.obj i
  | .start => ↾fun n => n
  | .middle => ↾fun n => n + 1
  | .finish => ↾fun n => 2 * (n + 1)

theorem cone_generators (i j : Vertex) (f : i ⟶ j) :
    coneLeg i ≫ diagram.map f.toPath = coneLeg j := by
  rw [CategoryTheory.Paths.lift_toPath]
  cases f <;> rfl

abbrev cone : Cone diagram :=
  CategoryTheory.Paths.coneOfGenerators diagram coneLeg cone_generators

theorem cone_all_paths (i j : CategoryTheory.Paths Vertex) (p : i ⟶ j) :
    coneLeg i ≫ diagram.map p = coneLeg j :=
  (CategoryTheory.Paths.cone_compatible_iff diagram coneLeg).2 cone_generators i j p

example : (cone.π.app ((CategoryTheory.Paths.of Vertex).obj Vertex.start) ≫
    diagram.map twoSteps) (3 : Nat) = (8 : Nat) := by
  rw [cone.w twoSteps]
  rfl

/-- Cone construction preserves the chosen generator legs definitionally. -/
example : cone.π.app Vertex.middle (4 : Nat) = (5 : Nat) := rfl

def coconeLeg : (i : Vertex) → diagram.obj i ⟶ (Nat : Type)
  | .start => ↾fun n : Nat => 2 * (n + 1)
  | .middle => ↾fun n : Nat => 2 * n
  | .finish => ↾fun n : Nat => n

theorem cocone_generators (i j : Vertex) (f : i ⟶ j) :
    diagram.map f.toPath ≫ coconeLeg j = coconeLeg i := by
  rw [CategoryTheory.Paths.lift_toPath]
  cases f <;> apply ConcreteCategory.hom_ext <;> intro n <;> rfl

abbrev cocone : Cocone diagram :=
  CategoryTheory.Paths.coconeOfGenerators diagram coconeLeg cocone_generators

theorem cocone_all_paths (i j : CategoryTheory.Paths Vertex) (p : i ⟶ j) :
    diagram.map p ≫ coconeLeg j = coconeLeg i :=
  (CategoryTheory.Paths.cocone_compatible_iff diagram coconeLeg).2 cocone_generators i j p

example : (diagram.map twoSteps ≫
    cocone.ι.app ((CategoryTheory.Paths.of Vertex).obj Vertex.finish)) (3 : Nat) = (8 : Nat) := by
  rw [cocone.w twoSteps]
  rfl

example : cocone.ι.app Vertex.middle (4 : Nat) = (8 : Nat) := rfl

/-- The reverse characterization recovers generator equations from arbitrary native cones. -/
example (c : Cone diagram) (i j : Vertex) (f : i ⟶ j) :
    c.π.app i ≫ diagram.map f.toPath = c.π.app j :=
  (CategoryTheory.Paths.cone_compatible_iff diagram c.π.app).1 (fun _ _ p => c.w p) i j f

/-- The dual reverse characterization also accepts native cocones directly. -/
example (c : Cocone diagram) (i j : Vertex) (f : i ⟶ j) :
    diagram.map f.toPath ≫ c.ι.app j = c.ι.app i :=
  (CategoryTheory.Paths.cocone_compatible_iff diagram c.ι.app).1 (fun _ _ p => c.w p) i j f

end Tests.ForMathlib.Paths
