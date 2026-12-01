/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Tests.ViCAR.Category
public import ViCAR.Models.Setoids

/-!
# Setoid relation and universal-construction regressions

These consumers keep two unequal raw maps equivalent, exercise infinite indexed
constructions and select both tensor structures in one import environment.
-/

@[expose] public section
noncomputable section

namespace ViCAR.Tests.Setoids

open CategoryTheory ViCAR.Setoids

/-- Natural-number parity is a nontrivial relation on actual representatives. -/
abbrev parity : Obj where
  Carrier := Nat
  setoid := ⟨fun n m => n % 2 = m % 2, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

def zeroMap : Map parity parity := ⟨fun _ => (0 : Nat), fun _ => rfl⟩
def twoMap : Map parity parity := ⟨fun _ => (2 : Nat), fun _ => rfl⟩

theorem raw_maps_differ : zeroMap ≠ twoMap := by
  intro h
  have : (0 : Nat) = 2 := congrArg (fun f : Map parity parity => f (0 : Nat)) h
  contradiction

theorem quotient_maps_agree : map zeroMap = map twoMap :=
  (map_eq_iff _ _).2 (by intro x; change 0 % 2 = 2 % 2; rfl)

/-- Product universal properties hold for the parity relation. -/
example : Map.Rel (Map.comp (pair zeroMap twoMap) (fst parity parity)) zeroMap :=
  pair_fst _ _

/-- The product index can be infinite. -/
example (i : Nat) :
    Map.Rel
      (Map.comp (piLift (fun _ : Nat => twoMap)) (piProjection (fun _ : Nat => parity) i))
      twoMap := piLift_projection _ _

/-- Infinite coproducts also retain their universal injection equation. -/
example (i : Nat) :
    Map.Rel
      (Map.comp (sigmaIn (fun _ : Nat => parity) i) (sigmaDesc (fun _ : Nat => twoMap)))
      twoMap := sigmaIn_desc _ _

/-- An empty product has no nontrivial component equations. -/
example (f g : Map parity (pi (fun _ : Empty => parity))) : Map.Rel f g := by
  intro x i
  exact Empty.elim i

/-- An empty coproduct has no representatives. -/
example : IsEmpty (sigma (fun _ : Empty => parity)) :=
  ⟨fun x => Empty.elim x.1⟩

/-- Distinct tags remain disjoint even when their component values are equivalent. -/
example : ¬ Rel (sum parity parity) (Sum.inl (0 : Nat)) (Sum.inr (2 : Nat)) := by
  intro h
  exact h

/-- Exponential evaluation works on genuine relation-respecting functions. -/
example (f : Map (prod parity parity) parity) :
    Map.Rel (Map.comp (prodMap (curry f) (Map.id parity)) (eval parity parity)) f :=
  curry_eval f

/-- A small-category diagram with an infinite object collection. -/
def diagram : Diagram (Discrete Nat) where
  obj _ := parity
  map _ := Map.id parity
  map_id _ := Map.Rel.refl _
  map_comp _ _ := Map.Rel.refl _

def cone : Cone diagram parity where
  leg _ := twoMap
  comm _ := Map.Rel.refl _

def cocone : Cocone diagram parity where
  leg _ := twoMap
  comm _ := Map.Rel.refl _

example (j : Discrete Nat) :
    Map.Rel (Map.comp (limitLift cone) (limitProjection diagram j)) (cone.leg j) :=
  limitLift_projection cone j

example (j : Discrete Nat) :
    Map.Rel (Map.comp (colimitInjection diagram j) (colimitDesc cocone)) (cocone.leg j) :=
  colimitInjection_desc cocone j

/-- The product tensor retains the actual raw product carrier. -/
example (A B : Obj) :
    @MonoidalCategory.tensorObj ViCAR.Setoids.Cat _ productMonoidal.toMonoidalCategoryStruct
      (object A) (object B) =
      object (prod A B) := rfl

/-- Both symmetric structures are independently selectable. -/
example : @SymmetricCategory ViCAR.Setoids.Cat _ productMonoidal := productSymmetric
example : @SymmetricCategory ViCAR.Setoids.Cat _ sumMonoidal := sumSymmetric

example (A B : ViCAR.Setoids.Cat) :
    object (sum A.obj B.obj) ≅
      @MonoidalCategory.tensorObj ViCAR.Setoids.Cat _ sumMonoidal.toMonoidalCategoryStruct A B :=
  sumTensorIso A B

/-- Distributivity uses representatives and preserves their equivalence. -/
example : Map.Rel
    (Map.comp (leftDistrib parity parity parity)
      (sumMap (prodMap zeroMap twoMap) (prodMap zeroMap twoMap)))
    (Map.comp (prodMap zeroMap (sumMap twoMap twoMap))
      (leftDistrib parity parity parity)) := leftDistrib_natural _ _ _

/-- This map preserves parity but is not the identity on representatives. -/
def shiftTwo : Map parity parity where
  toFun := fun (n : Nat) => n + 2
  respects := by
    intro a b h
    change a % 2 = b % 2 at h
    change (a + 2) % 2 = (b + 2) % 2
    simpa only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod] using h

/-- The index is the raw list/sum category, whose hom relation differs from Eq.
Even the functor's identity and composition laws hold only modulo parity. -/
def rawIndexFunctor :
    RawFunctor _root_.Tests.ViCAR.Category.sumData data where
  obj _ := parity
  map _ := shiftTwo
  map_rel _ := Map.Rel.refl _
  map_id := by
    intro i a
    change (a + 2) % 2 = a % 2
    simp
  map_comp := by
    intro i j k f g a
    change (a + 2) % 2 = (a + 2 + 2) % 2
    simp

/-- This indexing functor cannot be substituted by an Eq-lawful raw functor. -/
theorem rawIndexFunctor_identity_not_raw :
    rawIndexFunctor.map (A := ()) (B := ()) [] ≠ Map.id parity := by
  intro h
  have bad : (2 : Nat) = 0 := congrArg (fun f : Map parity parity => f (0 : Nat)) h
  contradiction

/-- Arbitrary raw indexing diagrams now enter all general limit constructions. -/
def rawIndexDiagram := Diagram.ofQuotientRawFunctor
  _root_.Tests.ViCAR.Category.sumData rawIndexFunctor

/-- Descent recovers a supplied index arrow modulo the actual target relation. -/
example : Map.Rel
    (rawIndexDiagram.map (_root_.Tests.ViCAR.Category.q [1, 1]))
    (rawIndexFunctor.map (A := ()) (B := ()) [2]) := by
  exact Diagram.ofQuotientRawFunctor_map
    _root_.Tests.ViCAR.Category.sumData rawIndexFunctor [1, 1]

/-- Compatible families are tested over every raw index arrow, not only Eq-indexed ones. -/
def rawIndexLimitPoint : limitObj rawIndexDiagram :=
  ⟨fun _ => (0 : Nat), by
    intro i j f
    apply (Diagram.ofQuotientRawFunctor_compatible_iff
      _root_.Tests.ViCAR.Category.sumData rawIndexFunctor (fun _ => (0 : Nat))).2
      (by intro i j f; change (0 + 2) % 2 = 0 % 2; rfl) i.obj j.obj f⟩

/-- The raw transport arrow supplies an actual generator of the colimit relation. -/
theorem rawIndex_colimit_transport :
    Rel (colimitObj rawIndexDiagram)
      ⟨⟨()⟩, (0 : Nat)⟩ ⟨⟨()⟩, (2 : Nat)⟩ := by
  apply Relation.EqvGen.rel
  refine ColimitStep.edge (F := rawIndexDiagram)
    (i := ⟨()⟩) (j := ⟨()⟩) (_root_.Tests.ViCAR.Category.q []) (0 : Nat) (2 : Nat) ?_
  exact Diagram.ofQuotientRawFunctor_map
    _root_.Tests.ViCAR.Category.sumData rawIndexFunctor (i := ()) (j := ()) [] (0 : Nat)

/-- A source-valid diagram whose indexing data has no coherence laws at all. -/
abbrev lawlessIndexFunctor :
    RawFunctor _root_.Tests.ViCAR.Category.unlawfulData data where
  obj _ := discrete Nat
  map _ := Map.id (discrete Nat)
  map_rel _ := Map.Rel.refl _
  map_id _ := Map.Rel.refl _
  map_comp _ _ := Map.Rel.refl _

/-- Index coherence is genuinely unavailable for this accepted input. -/
example : ¬ CategoryLaws _root_.Tests.ViCAR.Category.unlawfulData :=
  _root_.Tests.ViCAR.Category.unlawful_has_no_laws

/-- The original raw-compatible families exist without strengthening the premise. -/
def lawlessLimitPoint : rawLimitObj lawlessIndexFunctor :=
  ⟨fun _ => (37 : Nat), by intro i j f; rfl⟩

def lawlessCone : RawCone lawlessIndexFunctor (discrete Nat) where
  leg _ := Map.id (discrete Nat)
  comm _ := Map.Rel.refl _

def lawlessCocone : RawCocone lawlessIndexFunctor (discrete Nat) where
  leg _ := Map.id (discrete Nat)
  comm _ := Map.Rel.refl _

example : Map.Rel
    (Map.comp (rawLimitLift lawlessCone) (rawLimitProjection lawlessIndexFunctor ()))
    (lawlessCone.leg ()) := rawLimitLift_projection lawlessCone ()

example : Map.Rel
    (Map.comp (rawColimitInjection lawlessIndexFunctor ()) (rawColimitDesc lawlessCocone))
    (lawlessCocone.leg ()) := rawColimitInjection_desc lawlessCocone ()

/-- Exact source compatibility and generator characterizations require no CategoryLaws. -/
example (s : (i : Unit) → lawlessIndexFunctor.obj i) :
    (∃ x : rawLimitObj lawlessIndexFunctor, x.val = s) ↔
      ∀ (i j : Unit) (f : _root_.Tests.ViCAR.Category.unlawfulData.Hom i j),
        Rel (lawlessIndexFunctor.obj j) (Map.toFun (lawlessIndexFunctor.map f) (s i)) (s j) :=
  rawLimitObj_compatible_iff lawlessIndexFunctor s

example : RawColimitStep lawlessIndexFunctor ⟨(), (37 : Nat)⟩ ⟨(), (37 : Nat)⟩ :=
  (rawColimitStep_iff lawlessIndexFunctor _ _).2 ⟨true, rfl⟩

end ViCAR.Tests.Setoids
