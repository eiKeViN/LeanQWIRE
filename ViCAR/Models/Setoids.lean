/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category
public import Mathlib.Logic.Relation
public import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-! # Setoids and relation-respecting maps

The source's setoid model retains raw representatives. Maps are equivalent when
all their values are related in the target; this is weaker than equality of maps.
Products, coproducts, exponentials and diagram constructions below state their
universal properties in precisely this relation.
-/

@[expose] public section

universe u v w

namespace ViCAR.Setoids

/-- A carrier equipped with its chosen equivalence relation. -/
structure Obj where
  Carrier : Type u
  setoid : Setoid Carrier

instance : CoeSort (Obj.{u}) (Type u) := ⟨Obj.Carrier⟩

/-- The explicitly selected equivalence relation on an object. -/
def Rel (A : Obj) : A → A → Prop := A.setoid.r

@[refl] theorem Rel.refl (A : Obj) (a : A) : Rel A a a := A.setoid.refl a
@[symm] theorem Rel.symm {A : Obj} {a b : A} : Rel A a b → Rel A b a := A.setoid.symm
@[trans] theorem Rel.trans {A : Obj} {a b c : A} :
    Rel A a b → Rel A b c → Rel A a c := A.setoid.trans

/-- A function that respects the selected equivalence relations. -/
structure Map (A B : Obj.{u}) where
  toFun : A → B
  respects : ∀ {a b}, Rel A a b → Rel B (toFun a) (toFun b)

instance {A B : Obj} : CoeFun (Map A B) (fun _ => A → B) := ⟨Map.toFun⟩

/-- Equality of morphisms in the source model: pointwise target equivalence. -/
def Map.Rel {A B : Obj} (f g : Map A B) : Prop := ∀ a, Setoids.Rel B (f a) (g a)

@[refl] theorem Map.Rel.refl {A B : Obj} (f : Map A B) : Map.Rel f f :=
  fun a => Setoids.Rel.refl B (f a)
@[symm] theorem Map.Rel.symm {A B : Obj} {f g : Map A B} (h : Map.Rel f g) :
    Map.Rel g f := fun a => Setoids.Rel.symm (h a)
@[trans] theorem Map.Rel.trans {A B : Obj} {f g h : Map A B}
    (hfg : Map.Rel f g) (hgh : Map.Rel g h) : Map.Rel f h :=
  fun a => Setoids.Rel.trans (hfg a) (hgh a)

/-- Identity map on representatives. -/
def Map.id (A : Obj) : Map A A := ⟨fun a => a, fun h => h⟩

/-- Composition executes its left operand first. -/
def Map.comp {A B C : Obj} (f : Map A B) (g : Map B C) : Map A C :=
  ⟨fun a => g (f a), fun h => g.respects (f.respects h)⟩

@[simp] theorem Map.id_apply (A : Obj) (a : A) : Map.id A a = a := rfl
@[simp] theorem Map.comp_apply {A B C : Obj} (f : Map A B) (g : Map B C) (a : A) :
    Map.comp f g a = g (f a) := rfl

theorem Map.comp_congr {A B C : Obj} {f f' : Map A B} {g g' : Map B C}
    (hf : Map.Rel f f') (hg : Map.Rel g g') :
    Map.Rel (Map.comp f g) (Map.comp f' g') :=
  fun a => Setoids.Rel.trans (g.respects (hf a)) (hg (f' a))

/-- The discrete object on a type. -/
def discrete (A : Type u) : Obj := ⟨A, ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩⟩

/-- The product object keeps both component relations. -/
def prod (A B : Obj.{u}) : Obj.{u} where
  Carrier := A × B
  setoid := ⟨fun x y => Rel A x.1 y.1 ∧ Rel B x.2 y.2,
    ⟨fun x => ⟨Rel.refl A x.1, Rel.refl B x.2⟩,
      fun h => ⟨Rel.symm h.1, Rel.symm h.2⟩,
      fun h k => ⟨Rel.trans h.1 k.1, Rel.trans h.2 k.2⟩⟩⟩

/-- First and second projections use the actual pair representatives. -/
def fst (A B : Obj) : Map (prod A B) A := ⟨Prod.fst, fun h => h.1⟩
def snd (A B : Obj) : Map (prod A B) B := ⟨Prod.snd, fun h => h.2⟩

/-- Pairing, including the source's universal product map. -/
def pair {X A B : Obj} (f : Map X A) (g : Map X B) : Map X (prod A B) :=
  ⟨fun x => (f x, g x), fun h => ⟨f.respects h, g.respects h⟩⟩

theorem pair_fst {X A B : Obj} (f : Map X A) (g : Map X B) :
    Map.Rel (Map.comp (pair f g) (fst A B)) f := Map.Rel.refl f

theorem pair_snd {X A B : Obj} (f : Map X A) (g : Map X B) :
    Map.Rel (Map.comp (pair f g) (snd A B)) g := Map.Rel.refl g

theorem pair_unique {X A B : Obj} (f : Map X A) (g : Map X B)
    (h : Map X (prod A B)) (h₁ : Map.Rel (Map.comp h (fst A B)) f)
    (h₂ : Map.Rel (Map.comp h (snd A B)) g) : Map.Rel h (pair f g) :=
  fun x => ⟨h₁ x, h₂ x⟩

/-- Tensor of maps for the product structure. -/
def prodMap {A B C D : Obj} (f : Map A B) (g : Map C D) :
    Map (prod A C) (prod B D) := pair (Map.comp (fst A C) f) (Map.comp (snd A C) g)

/-- The sum relation keeps its two summands disjoint. -/
def sum (A B : Obj.{u}) : Obj.{u} where
  Carrier := A ⊕ B
  setoid := ⟨fun x y => match x, y with
    | .inl a, .inl a' => Rel A a a'
    | .inr b, .inr b' => Rel B b b'
    | _, _ => False,
    ⟨by intro x; cases x <;> apply Rel.refl,
      by intro x y h; cases x <;> cases y <;> first | exact Rel.symm h | exact False.elim h,
      by intro x y z h k; cases x <;> cases y <;> cases z <;>
           first | exact Rel.trans h k | exact False.elim h | exact False.elim k⟩⟩

/-- The two coproduct injections. -/
def inl (A B : Obj) : Map A (sum A B) := ⟨Sum.inl, fun h => h⟩
def inr (A B : Obj) : Map B (sum A B) := ⟨Sum.inr, fun h => h⟩

/-- Copairing. -/
def copair {A B X : Obj} (f : Map A X) (g : Map B X) : Map (sum A B) X where
  toFun := Sum.elim f g
  respects := by
    intro a b h
    cases a <;> cases b
    · exact f.respects h
    · exact False.elim h
    · exact False.elim h
    · exact g.respects h

theorem inl_copair {A B X : Obj} (f : Map A X) (g : Map B X) :
    Map.Rel (Map.comp (inl A B) (copair f g)) f := Map.Rel.refl f

theorem inr_copair {A B X : Obj} (f : Map A X) (g : Map B X) :
    Map.Rel (Map.comp (inr A B) (copair f g)) g := Map.Rel.refl g

theorem copair_unique {A B X : Obj} (f : Map A X) (g : Map B X)
    (h : Map (sum A B) X) (h₁ : Map.Rel (Map.comp (inl A B) h) f)
    (h₂ : Map.Rel (Map.comp (inr A B) h) g) : Map.Rel h (copair f g) := by
  intro x
  cases x with
  | inl a => exact h₁ a
  | inr b => exact h₂ b

/-- Tensor of maps for the sum structure. -/
def sumMap {A B C D : Obj} (f : Map A B) (g : Map C D) :
    Map (sum A C) (sum B D) := copair (Map.comp f (inl B D)) (Map.comp g (inr B D))

/-- An arbitrary dependent product, with pointwise equivalence. -/
def pi {I : Type v} (F : I → Obj.{u}) : Obj.{max u v} where
  Carrier := (i : I) → F i
  setoid := ⟨fun x y => ∀ i, Rel (F i) (x i) (y i),
    ⟨fun x i => Rel.refl (F i) (x i), fun h i => Rel.symm (h i),
      fun h k i => Rel.trans (h i) (k i)⟩⟩

/-- The setoid of relation-respecting maps, used as the exponential. -/
def exponential (A B : Obj.{u}) : Obj.{u} where
  Carrier := Map A B
  setoid := ⟨Map.Rel, ⟨Map.Rel.refl, Map.Rel.symm, Map.Rel.trans⟩⟩

/-- Evaluation is jointly compatible with function and argument equivalence. -/
def eval (A B : Obj) : Map (prod (exponential A B) A) B where
  toFun := fun (p : Map A B × A) => p.1 p.2
  respects := fun {x y} h => Rel.trans (x.1.respects h.2) (h.1 y.2)

/-- Transposition of a map out of a product. -/
def curry {X A B : Obj} (f : Map (prod X A) B) : Map X (exponential A B) where
  toFun := fun x => ⟨fun a => f (x, a), fun h => f.respects ⟨Rel.refl X x, h⟩⟩
  respects := by
    intro x y h a
    exact f.respects (a := (x, a)) (b := (y, a)) ⟨h, Rel.refl A a⟩

/-- The evaluation equation in the source hom relation. -/
theorem curry_eval {X A B : Obj} (f : Map (prod X A) B) :
    Map.Rel (Map.comp (prodMap (curry f) (Map.id A)) (eval A B)) f :=
  Map.Rel.refl f

/-- The transposed map is unique modulo pointwise output equivalence. -/
theorem curry_unique {X A B : Obj} (f : Map (prod X A) B)
    (g : Map X (exponential A B))
    (h : Map.Rel (Map.comp (prodMap g (Map.id A)) (eval A B)) f) :
    Map.Rel g (curry f) := fun x a => h (x, a)

/-- Projection from an arbitrary product, including empty index types. -/
def piProjection {I : Type u} (F : I → Obj.{u}) (i : I) : Map (pi F) (F i) :=
  ⟨fun x => x i, fun h => h i⟩

/-- The universal map into an arbitrary product. -/
def piLift {I : Type u} {F : I → Obj.{u}} {X : Obj.{u}}
    (f : (i : I) → Map X (F i)) : Map X (pi F) :=
  ⟨fun x i => f i x, fun h i => (f i).respects h⟩

theorem piLift_projection {I : Type u} {F : I → Obj.{u}} {X : Obj.{u}}
    (f : (i : I) → Map X (F i)) (i : I) :
    Map.Rel (Map.comp (piLift f) (piProjection F i)) (f i) := Map.Rel.refl (f i)

theorem piLift_unique {I : Type u} {F : I → Obj.{u}} {X : Obj.{u}}
    (f : (i : I) → Map X (F i)) (g : Map X (pi F))
    (h : ∀ i, Map.Rel (Map.comp g (piProjection F i)) (f i)) :
    Map.Rel g (piLift f) := fun x i => h i x

/-- Same-summand relations generate the source indexed coproduct relation. -/
inductive SigmaStep {I : Type u} (F : I → Obj.{u}) :
    ((i : I) × F i) → ((i : I) × F i) → Prop
  | same (i : I) (a b : F i) (h : Rel (F i) a b) :
      SigmaStep F ⟨i, a⟩ ⟨i, b⟩

/-- An arbitrary coproduct retains its tagged representatives. -/
def sigma {I : Type u} (F : I → Obj.{u}) : Obj.{u} :=
  ⟨(i : I) × F i, Relation.EqvGen.setoid (SigmaStep F)⟩

/-- Generated coproduct equivalence never identifies different summand tags. -/
theorem sigma_rel_index {I : Type u} {F : I → Obj.{u}}
    {x y : (i : I) × F i} (h : Rel (sigma F) x y) : x.1 = y.1 := by
  induction h with
  | rel a b hab => cases hab; rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

/-- Injection of one summand into the indexed coproduct. -/
def sigmaIn {I : Type u} (F : I → Obj.{u}) (i : I) : Map (F i) (sigma F) :=
  ⟨fun a => ⟨i, a⟩, fun {a b} h => Relation.EqvGen.rel _ _ (.same i a b h)⟩

/-- The universal map out of an arbitrary coproduct. -/
def sigmaDesc {I : Type u} {F : I → Obj.{u}} {X : Obj.{u}}
    (f : (i : I) → Map (F i) X) : Map (sigma F) X where
  toFun := fun x => f x.1 x.2
  respects := by
    intro a b h
    induction h with
    | rel a b hab => cases hab with | same i a b hab => exact (f i).respects hab
    | refl a => exact Rel.refl X _
    | symm a b _ ih => exact Rel.symm ih
    | trans a b c _ _ hab hbc => exact Rel.trans hab hbc

theorem sigmaIn_desc {I : Type u} {F : I → Obj.{u}} {X : Obj.{u}}
    (f : (i : I) → Map (F i) X) (i : I) :
    Map.Rel (Map.comp (sigmaIn F i) (sigmaDesc f)) (f i) := Map.Rel.refl (f i)

theorem sigmaDesc_unique {I : Type u} {F : I → Obj.{u}} {X : Obj.{u}}
    (f : (i : I) → Map (F i) X) (g : Map (sigma F) X)
    (h : ∀ i, Map.Rel (Map.comp (sigmaIn F i) g) (f i)) :
    Map.Rel g (sigmaDesc f) := fun x => h x.1 x.2

/-- The source setoid model as raw categorical data. -/
def data : CategoryData (Obj.{u}) where
  Hom := Map
  Rel := Map.Rel
  id := Map.id
  comp := Map.comp

instance : CategoryLaws data where
  equiv _ _ := ⟨Map.Rel.refl, Map.Rel.symm, Map.Rel.trans⟩
  comp_congr := Map.comp_congr
  id_comp f := Map.Rel.refl f
  comp_id f := Map.Rel.refl f
  assoc f g h := Map.Rel.refl (Map.comp (Map.comp f g) h)

open CategoryTheory

/-- A diagram with identities and composition preserved modulo the setoid relation. -/
structure Diagram (J : Type u) [Category.{v} J] where
  obj : J → Obj.{u}
  map : {i j : J} → (i ⟶ j) → Map (obj i) (obj j)
  map_id (i : J) : Map.Rel (map (𝟙 i)) (Map.id (obj i))
  map_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    Map.Rel (map (f ≫ g)) (Map.comp (map f) (map g))

variable {J : Type u} [Category.{v} J]

section RawIndexDiagrams

variable {K : Type u} {D : CategoryData.{u,v} K}

/-- The source limit object: compatible families modulo pointwise equivalence. -/
def rawLimitObj (F : RawFunctor D data) : Obj.{u} where
  Carrier := {s : (j : K) → F.obj j //
    ∀ (i j : K) (f : D.Hom i j), Rel (F.obj j) (Map.toFun (F.map f) (s i)) (s j)}
  setoid := ⟨fun x y => ∀ j, Rel (F.obj j) (x.val j) (y.val j),
    ⟨fun _x j => Rel.refl (F.obj j) _, fun h j => Rel.symm (h j),
      fun h k j => Rel.trans (h j) (k j)⟩⟩

/-- A family is admitted to the raw limit exactly when it satisfies the
source's compatibility equations for every raw indexing arrow. -/
theorem rawLimitObj_compatible_iff (F : RawFunctor D data)
    (s : (i : K) → F.obj i) :
    (∃ x : rawLimitObj F, x.val = s) ↔
      ∀ (i j : K) (f : D.Hom i j), Rel (F.obj j) (Map.toFun (F.map f) (s i)) (s j) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro h
    exact ⟨⟨s, h⟩, rfl⟩

/-- A raw cone, with commutativity in the actual hom relation. -/
structure RawCone (F : RawFunctor D data) (X : Obj.{u}) where
  leg (j : K) : Map X (F.obj j)
  comm {i j : K} (f : D.Hom i j) : Map.Rel (Map.comp (leg i) (F.map f)) (leg j)

/-- Projection from a compatible family. -/
def rawLimitProjection (F : RawFunctor D data) (j : K) : Map (rawLimitObj F) (F.obj j) :=
  ⟨fun x => x.val j, fun h => h j⟩

/-- The displayed projections form a cone. -/
def rawLimitCone (F : RawFunctor D data) : RawCone F (rawLimitObj F) where
  leg := rawLimitProjection F
  comm f x := x.property _ _ f

/-- The universal map to compatible families. -/
def rawLimitLift {F : RawFunctor D data} {X : Obj.{u}} (c : RawCone F X) : Map X (rawLimitObj F) where
  toFun := fun x => ⟨fun j => c.leg j x, fun _ _ f => c.comm f x⟩
  respects := fun h j => (c.leg j).respects h

theorem rawLimitLift_projection {F : RawFunctor D data} {X : Obj.{u}} (c : RawCone F X) (j : K) :
    Map.Rel (Map.comp (rawLimitLift c) (rawLimitProjection F j)) (c.leg j) := Map.Rel.refl _

theorem rawLimitLift_unique {F : RawFunctor D data} {X : Obj.{u}} (c : RawCone F X)
    (g : Map X (rawLimitObj F))
    (h : ∀ j, Map.Rel (Map.comp g (rawLimitProjection F j)) (c.leg j)) :
    Map.Rel g (rawLimitLift c) := fun x j => h j x

/-- Generating relation for the source colimit: transport along one diagram arrow. -/
inductive RawColimitStep (F : RawFunctor D data) :
    ((j : K) × F.obj j) → ((j : K) × F.obj j) → Prop
  | edge {i j : K} (f : D.Hom i j) (a : F.obj i) (b : F.obj j)
      (h : Rel (F.obj j) (Map.toFun (F.map f) a) b) : RawColimitStep F ⟨i, a⟩ ⟨j, b⟩

/-- The raw colimit generator is exactly one source arrow followed by a target
relation, with no indexing coherence premise. -/
theorem rawColimitStep_iff (F : RawFunctor D data) {i j : K}
    (a : F.obj i) (b : F.obj j) :
    RawColimitStep F ⟨i, a⟩ ⟨j, b⟩ ↔
      ∃ f : D.Hom i j, Rel (F.obj j) (Map.toFun (F.map f) a) b := by
  constructor
  · intro h
    cases h with
    | edge f a b h => exact ⟨f, h⟩
  · rintro ⟨f, h⟩
    exact .edge f a b h

/-- Colimits keep tagged elements and freely close arrow transport to an equivalence. -/
def rawColimitObj (F : RawFunctor D data) : Obj.{u} :=
  ⟨(j : K) × F.obj j, Relation.EqvGen.setoid (RawColimitStep F)⟩

/-- A raw cocone with commuting legs modulo output equivalence. -/
structure RawCocone (F : RawFunctor D data) (X : Obj.{u}) where
  leg (j : K) : Map (F.obj j) X
  comm {i j : K} (f : D.Hom i j) : Map.Rel (Map.comp (F.map f) (leg j)) (leg i)

/-- The canonical colimit injection respects the existing component relation. -/
def rawColimitInjection (F : RawFunctor D data) (j : K) : Map (F.obj j) (rawColimitObj F) where
  toFun := fun a => ⟨j, a⟩
  respects := fun {a b} h =>
    Relation.EqvGen.rel _ _ (.edge (D.id j) a b (Rel.trans (F.map_id j a) h))

/-- The canonical injections form a cocone. -/
def rawColimitCocone (F : RawFunctor D data) : RawCocone F (rawColimitObj F) where
  leg := rawColimitInjection F
  comm f a := Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ (.edge f a (Map.toFun (F.map f) a) (Rel.refl _ _)))

/-- The universal map out of the freely identified tagged elements. -/
def rawColimitDesc {F : RawFunctor D data} {X : Obj.{u}} (c : RawCocone F X) : Map (rawColimitObj F) X where
  toFun := fun x => c.leg x.1 x.2
  respects := by
    intro a b h
    induction h with
    | rel a b hab =>
      cases hab with
      | edge f a b hab => exact Rel.trans (Rel.symm (c.comm f a)) ((c.leg _).respects hab)
    | refl a => exact Rel.refl X _
    | symm a b _ ih => exact Rel.symm ih
    | trans a b c _ _ hab hbc => exact Rel.trans hab hbc

theorem rawColimitInjection_desc {F : RawFunctor D data} {X : Obj.{u}} (c : RawCocone F X) (j : K) :
    Map.Rel (Map.comp (rawColimitInjection F j) (rawColimitDesc c)) (c.leg j) := Map.Rel.refl _

theorem rawColimitDesc_unique {F : RawFunctor D data} {X : Obj.{u}} (c : RawCocone F X)
    (g : Map (rawColimitObj F) X)
    (h : ∀ j, Map.Rel (Map.comp (rawColimitInjection F j) g) (c.leg j)) :
    Map.Rel g (rawColimitDesc c) := fun x => h x.1 x.2

end RawIndexDiagrams

/-- A native indexing category supplies a raw indexing diagram without extra laws. -/
def Diagram.toRawFunctor (F : Diagram J) : RawFunctor (CategoryData.ofCategory J) data where
  obj := F.obj
  map := F.map
  map_rel := by
    intro i j f g h
    cases h
    exact Map.Rel.refl _
  map_id := F.map_id
  map_comp := F.map_comp

/-- Compatible-family construction, delegated to the raw-index implementation. -/
abbrev limitObj (F : Diagram J) : Obj.{u} := rawLimitObj F.toRawFunctor

/-- A cone over a native diagram is the corresponding raw cone. -/
abbrev Cone (F : Diagram J) (X : Obj.{u}) := RawCone F.toRawFunctor X

/-- The source limit projection, with no duplicated construction. -/
abbrev limitProjection (F : Diagram J) (j : J) := rawLimitProjection F.toRawFunctor j

/-- The canonical limit cone. -/
abbrev limitCone (F : Diagram J) := rawLimitCone F.toRawFunctor

/-- Universal map to a native diagram's limit. -/
abbrev limitLift {F : Diagram J} {X : Obj.{u}} (c : Cone F X) := rawLimitLift c

theorem limitLift_projection {F : Diagram J} {X : Obj.{u}} (c : Cone F X) (j : J) :
    Map.Rel (Map.comp (limitLift c) (limitProjection F j)) (c.leg j) :=
  rawLimitLift_projection c j

theorem limitLift_unique {F : Diagram J} {X : Obj.{u}} (c : Cone F X)
    (g : Map X (limitObj F))
    (h : ∀ j, Map.Rel (Map.comp g (limitProjection F j)) (c.leg j)) :
    Map.Rel g (limitLift c) := rawLimitLift_unique c g h

/-- Native diagram colimit generators are exactly the raw generators. -/
abbrev ColimitStep (F : Diagram J) := RawColimitStep F.toRawFunctor

namespace ColimitStep

/-- Re-export one transport generator for the native diagram facade. -/
theorem edge {F : Diagram J} {i j : J} (f : i ⟶ j) (a : F.obj i) (b : F.obj j)
    (h : Rel (F.obj j) (F.map f a) b) : ColimitStep F ⟨i, a⟩ ⟨j, b⟩ :=
  RawColimitStep.edge (F := F.toRawFunctor) (i := i) (j := j) f a b h

end ColimitStep

/-- The generated-relation colimit, delegated to the raw-index implementation. -/
abbrev colimitObj (F : Diagram J) : Obj.{u} := rawColimitObj F.toRawFunctor

/-- A native cocone is the corresponding raw cocone. -/
abbrev Cocone (F : Diagram J) (X : Obj.{u}) := RawCocone F.toRawFunctor X

/-- The canonical injection to the generated-relation colimit. -/
abbrev colimitInjection (F : Diagram J) (j : J) := rawColimitInjection F.toRawFunctor j

/-- The canonical cocone. -/
abbrev colimitCocone (F : Diagram J) := rawColimitCocone F.toRawFunctor

/-- Universal map out of a native diagram's colimit. -/
abbrev colimitDesc {F : Diagram J} {X : Obj.{u}} (c : Cocone F X) := rawColimitDesc c

theorem colimitInjection_desc {F : Diagram J} {X : Obj.{u}} (c : Cocone F X) (j : J) :
    Map.Rel (Map.comp (colimitInjection F j) (colimitDesc c)) (c.leg j) :=
  rawColimitInjection_desc c j

theorem colimitDesc_unique {F : Diagram J} {X : Obj.{u}} (c : Cocone F X)
    (g : Map (colimitObj F) X)
    (h : ∀ j, Map.Rel (Map.comp (colimitInjection F j) g) (c.leg j)) :
    Map.Rel g (colimitDesc c) := rawColimitDesc_unique c g h

/-- The category identifies maps exactly by pointwise target equivalence. -/
abbrev Cat := data.QuotientCat

open CategoryTheory CategoryTheory.Limits

/-- Object inclusion into the category of setoids. -/
def object (A : Obj.{u}) : Cat.{u} := ⟨A⟩

/-- Morphism inclusion; representatives remain available to consumers. -/
def map {A B : Obj.{u}} (f : Map A B) : object A ⟶ object B := data.quotientMap f

@[simp] theorem map_eq_iff {A B : Obj.{u}} (f g : Map A B) :
    map f = map g ↔ Map.Rel f g := data.quotientMap_eq_iff f g

/-- Adapt a lawful raw functor from an ordinary category without changing its maps. -/
def Diagram.ofRawFunctor (F : RawFunctor (CategoryData.ofCategory J) data) : Diagram J where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

/-- A raw source category can index the same constructions after descent.

The quotient retains every raw object and identifies precisely its selected
morphism relation. Choosing a representative affects an output map only up to
pointwise equivalence, as witnessed by `ofQuotientRawFunctor_map` below.
-/
noncomputable def Diagram.ofQuotientRawFunctor
    {K : Type u} (D : CategoryData.{u,v} K) [CategoryLaws D]
    (F : RawFunctor D data) : Diagram D.QuotientCat where
  obj j := F.obj j.obj
  map f := F.map (Quotient.out f)
  map_id j := by
    apply Map.Rel.trans _ (F.map_id j.obj)
    apply F.map_rel
    apply (D.quotientMap_eq_iff _ _).1
    exact Quotient.out_eq _
  map_comp f g := by
    apply Map.Rel.trans _ (F.map_comp (Quotient.out f) (Quotient.out g))
    apply F.map_rel
    apply (D.quotientMap_eq_iff _ _).1
    rw [D.quotientMap_comp]
    simp only [CategoryData.quotientMap, Quotient.out_eq]

/-- The descended diagram recovers every supplied raw arrow modulo the source
model's actual output relation, independently of representative choice. -/
theorem Diagram.ofQuotientRawFunctor_map
    {K : Type u} (D : CategoryData.{u,v} K) [CategoryLaws D]
    (F : RawFunctor D data) {i j : K} (f : D.Hom i j) :
    Map.Rel ((ofQuotientRawFunctor D F).map (D.quotientMap f)) (F.map f) := by
  apply F.map_rel
  apply (D.quotientMap_eq_iff _ _).1
  exact Quotient.out_eq _

/-- Compatible families for a raw diagram are exactly the compatible families
for its descended diagram. No raw index arrow is lost during descent. -/
theorem Diagram.ofQuotientRawFunctor_compatible_iff
    {K : Type u} (D : CategoryData.{u,v} K) [CategoryLaws D]
    (F : RawFunctor D data) (s : (i : K) → F.obj i) :
    (∀ (i j : K) (f : (⟨i⟩ : D.QuotientCat) ⟶ ⟨j⟩),
      Rel (F.obj j) ((ofQuotientRawFunctor D F).map f (s i)) (s j)) ↔
    (∀ (i j : K) (f : D.Hom i j), Rel (F.obj j) (Map.toFun (F.map f) (s i)) (s j)) := by
  constructor
  · intro h i j f
    exact Rel.trans (Rel.symm (ofQuotientRawFunctor_map D F f (s i)))
      (h i j (D.quotientMap f))
  · intro h i j f
    exact h i j (Quotient.out f)

/-- Every original colimit generating edge is represented after descent, and
every descended edge comes from a raw arrow. This equality of generating
relations also preserves their equivalence closures. -/
theorem Diagram.ofQuotientRawFunctor_edge_iff
    {K : Type u} (D : CategoryData.{u,v} K) [CategoryLaws D]
    (F : RawFunctor D data) {i j : K} (a : F.obj i) (b : F.obj j) :
    (∃ f : (⟨i⟩ : D.QuotientCat) ⟶ ⟨j⟩,
      Rel (F.obj j) ((ofQuotientRawFunctor D F).map f a) b) ↔
    (∃ f : D.Hom i j, Rel (F.obj j) (Map.toFun (F.map f) a) b) := by
  constructor
  · rintro ⟨f, h⟩
    exact ⟨Quotient.out f, h⟩
  · rintro ⟨f, h⟩
    exact ⟨D.quotientMap f, Rel.trans (ofQuotientRawFunctor_map D F f a) h⟩

/-- Pairing descends through pointwise morphism equivalence. -/
def pairHom {X A B : Cat.{u}} (f : X ⟶ A) (g : X ⟶ B) :
    X ⟶ object (prod A.obj B.obj) :=
  Quotient.liftOn₂ f g (fun f g => map (pair f g)) (by
    intro f f' g g' hf hg
    apply Quotient.sound
    exact fun x => ⟨hf x, hg x⟩)

/-- Explicit binary product cone, with the raw product as vertex. -/
def productFan (A B : Cat.{u}) : BinaryFan A B :=
  BinaryFan.mk (map (fst A.obj B.obj)) (map (snd A.obj B.obj))

/-- The quotient does not alter the raw product universal property. -/
def productIsLimit (A B : Cat.{u}) : IsLimit (productFan A B) :=
  BinaryFan.isLimitMk (fun s => pairHom s.fst s.snd)
    (by
      intro s
      refine Quotient.inductionOn₂ s.fst s.snd (fun f g => ?_)
      exact Quotient.sound (pair_fst f g))
    (by
      intro s
      refine Quotient.inductionOn₂ s.fst s.snd (fun f g => ?_)
      exact Quotient.sound (pair_snd f g))
    (by
      intro s m h₁ h₂
      revert h₁ h₂
      refine Quotient.inductionOn₃ m s.fst s.snd (fun m f g => ?_)
      intro h₁ h₂
      apply Quotient.sound
      exact pair_unique f g m (Quotient.exact h₁) (Quotient.exact h₂))

/-- The map to the terminal setoid. -/
def terminalMap (A : Obj.{u}) : Map A (discrete PUnit.{u+1}) :=
  ⟨fun _ => PUnit.unit, fun _ => rfl⟩

/-- The actual unit carrier is terminal after quotienting morphisms. -/
def terminalIsTerminal : IsTerminal (object (discrete PUnit.{u+1})) :=
  IsTerminal.ofUniqueHom (fun X => map (terminalMap X.obj)) (by
    intro X f
    refine Quotient.inductionOn f (fun f => ?_)
    apply Quotient.sound
    intro x
    exact Subsingleton.elim _ _)

/-- Chosen source product structure; no global tensor choice is installed. -/
@[instance_reducible] def productCartesian : CartesianMonoidalCategory (Cat.{u}) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone (object (discrete PUnit.{u+1})), terminalIsTerminal⟩
    (fun A B => ⟨productFan A B, productIsLimit A B⟩)

/-- The product tensor is a closed, lawful monoidal instance. -/
@[instance_reducible] def productMonoidal : MonoidalCategory (Cat.{u}) := productCartesian.toMonoidalCategory

/-- Product tensor symmetry follows from the verified chosen products. -/
@[instance_reducible] def productSymmetric : @SymmetricCategory (Cat.{u}) _ productMonoidal := by
  letI := productCartesian.{u}
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := Cat.{u})
  exact CartesianMonoidalCategory.toSymmetricCategory

/-- Copairing descends through pointwise morphism equivalence. -/
def copairHom {A B X : Cat.{u}} (f : A ⟶ X) (g : B ⟶ X) :
    object (sum A.obj B.obj) ⟶ X :=
  Quotient.liftOn₂ f g (fun f g => map (copair f g)) (by
    intro f f' g g' hf hg
    apply Quotient.sound
    intro x
    cases x with
    | inl a => exact hf a
    | inr b => exact hg b)

/-- Explicit source sum cocone. -/
def sumCofan (A B : Cat.{u}) : BinaryCofan A B :=
  BinaryCofan.mk (map (inl A.obj B.obj)) (map (inr A.obj B.obj))

/-- The raw tagged sum also satisfies the categorical coproduct property. -/
def sumIsColimit (A B : Cat.{u}) : IsColimit (sumCofan A B) :=
  BinaryCofan.isColimitMk (fun s => copairHom s.inl s.inr)
    (by
      intro s
      refine Quotient.inductionOn₂ s.inl s.inr (fun f g => ?_)
      exact Quotient.sound (inl_copair f g))
    (by
      intro s
      refine Quotient.inductionOn₂ s.inl s.inr (fun f g => ?_)
      exact Quotient.sound (inr_copair f g))
    (by
      intro s m h₁ h₂
      revert h₁ h₂
      refine Quotient.inductionOn₃ m s.inl s.inr (fun m f g => ?_)
      intro h₁ h₂
      apply Quotient.sound
      exact copair_unique f g m (Quotient.exact h₁) (Quotient.exact h₂))

instance (A B : Cat.{u}) : HasColimit (Limits.pair A B) :=
  HasColimit.mk ⟨sumCofan A B, sumIsColimit A B⟩

instance : HasBinaryCoproducts (Cat.{u}) := hasBinaryCoproducts_of_hasColimit_pair Cat

/-- There is a unique map out of the empty carrier. -/
def initialMap (A : Obj.{u}) : Map (discrete PEmpty.{u+1}) A :=
  ⟨PEmpty.elim, fun {a} _ => PEmpty.elim a⟩

/-- The empty carrier is initial, including its empty relation. -/
def initialIsInitial : IsInitial (object (discrete PEmpty.{u+1})) :=
  IsInitial.ofUniqueHom (fun X => map (initialMap X.obj)) (by
    intro X f
    refine Quotient.inductionOn f (fun f => ?_)
    apply Quotient.sound
    intro x
    exact PEmpty.elim x)

instance : HasInitial (Cat.{u}) := initialIsInitial.hasInitial

/-- The sum tensor is selected explicitly, independently of the product tensor. -/
@[instance_reducible] noncomputable def sumMonoidal : MonoidalCategory (Cat.{u}) :=
  monoidalOfHasFiniteCoproducts Cat

/-- The selected coproduct tensor has all symmetric monoidal laws. -/
@[instance_reducible] noncomputable def sumSymmetric : @SymmetricCategory (Cat.{u}) _ sumMonoidal :=
  symmetricOfHasFiniteCoproducts Cat

/-- Identify the chosen abstract coproduct tensor with the source tagged sum. -/
noncomputable def sumTensorIso (A B : Cat.{u}) :
    object (sum A.obj B.obj) ≅ @MonoidalCategory.tensorObj Cat _ sumMonoidal.toMonoidalCategoryStruct A B :=
  (sumIsColimit A B).coconePointUniqueUpToIso (colimit.isColimit (Limits.pair A B))

/-- Distribute the raw product over a tagged sum. -/
def leftDistrib (A B C : Obj.{u}) : Map (prod A (sum B C)) (sum (prod A B) (prod A C)) where
  toFun := fun (x : A × (B ⊕ C)) => match x.2 with
    | .inl b => .inl (x.1, b)
    | .inr c => .inr (x.1, c)
  respects := by
    intro x y h
    rcases x with ⟨a, b | c⟩ <;> rcases y with ⟨a', b' | c'⟩
    · exact ⟨h.1, h.2⟩
    · exact False.elim h.2
    · exact False.elim h.2
    · exact ⟨h.1, h.2⟩

/-- The inverse distribution map retains the sum tag. -/
def leftDistribInv (A B C : Obj.{u}) : Map (sum (prod A B) (prod A C)) (prod A (sum B C)) where
  toFun := fun (x : (A × B) ⊕ (A × C)) => match x with
    | .inl p => (p.1, .inl p.2)
    | .inr p => (p.1, .inr p.2)
  respects := by
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1, h.2⟩
    · exact False.elim h
    · exact False.elim h
    · exact ⟨h.1, h.2⟩

/-- Distribution is an actual isomorphism in the pointwise-equivalence category. -/
def leftDistribIso (A B C : Obj.{u}) :
    object (prod A (sum B C)) ≅ object (sum (prod A B) (prod A C)) where
  hom := map (leftDistrib A B C)
  inv := map (leftDistribInv A B C)
  hom_inv_id := by
    apply Quotient.sound
    intro x
    rcases x with ⟨a, b | c⟩ <;> exact Rel.refl _ _
  inv_hom_id := by
    apply Quotient.sound
    intro x
    cases x <;> exact Rel.refl _ _

/-- Distribution commutes with arbitrary relation-respecting component maps. -/
theorem leftDistrib_natural {A B C A' B' C' : Obj.{u}}
    (f : Map A A') (g : Map B B') (h : Map C C') :
    Map.Rel
      (Map.comp (leftDistrib A B C) (sumMap (prodMap f g) (prodMap f h)))
      (Map.comp (prodMap f (sumMap g h)) (leftDistrib A' B' C')) := by
  intro x
  rcases x with ⟨a, b | c⟩ <;> exact Rel.refl _ _

/-- Distribution over a sum in the first product factor. -/
def rightDistrib (A B C : Obj.{u}) : Map (prod (sum A B) C) (sum (prod A C) (prod B C)) where
  toFun := fun (x : (A ⊕ B) × C) => match x.1 with
    | .inl a => .inl (a, x.2)
    | .inr b => .inr (b, x.2)
  respects := by
    intro x y h
    rcases x with ⟨a | b, c⟩ <;> rcases y with ⟨a' | b', c'⟩
    · exact ⟨h.1, h.2⟩
    · exact False.elim h.1
    · exact False.elim h.1
    · exact ⟨h.1, h.2⟩

/-- Inverse distribution in the first product factor. -/
def rightDistribInv (A B C : Obj.{u}) : Map (sum (prod A C) (prod B C)) (prod (sum A B) C) where
  toFun := fun (x : (A × C) ⊕ (B × C)) => match x with
    | .inl p => (.inl p.1, p.2)
    | .inr p => (.inr p.1, p.2)
  respects := by
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1, h.2⟩
    · exact False.elim h
    · exact False.elim h
    · exact ⟨h.1, h.2⟩

/-- Right distributivity is also witnessed by representative-level inverse maps. -/
def rightDistribIso (A B C : Obj.{u}) :
    object (prod (sum A B) C) ≅ object (sum (prod A C) (prod B C)) where
  hom := map (rightDistrib A B C)
  inv := map (rightDistribInv A B C)
  hom_inv_id := by
    apply Quotient.sound
    intro x
    rcases x with ⟨a | b, c⟩ <;> exact Rel.refl _ _
  inv_hom_id := by
    apply Quotient.sound
    intro x
    cases x <;> exact Rel.refl _ _

theorem rightDistrib_natural {A B C A' B' C' : Obj.{u}}
    (f : Map A A') (g : Map B B') (h : Map C C') :
    Map.Rel
      (Map.comp (rightDistrib A B C) (sumMap (prodMap f h) (prodMap g h)))
      (Map.comp (prodMap (sumMap f g) h) (rightDistrib A' B' C')) := by
  intro x
  rcases x with ⟨a | b, c⟩ <;> exact Rel.refl _ _

/-- The empty object absorbs a product on the left, as in the source model. -/
def emptyProdIso (A : Obj.{u}) :
    object (prod (discrete PEmpty.{u+1}) A) ≅ object (discrete PEmpty.{u+1}) where
  hom := map ⟨fun x => PEmpty.elim x.1, fun {x} _ => PEmpty.elim x.1⟩
  inv := map ⟨PEmpty.elim, fun {x} _ => PEmpty.elim x⟩
  hom_inv_id := by apply Quotient.sound; intro x; exact PEmpty.elim x.1
  inv_hom_id := by apply Quotient.sound; intro x; exact PEmpty.elim x

/-- The empty object absorbs a product on the right. -/
def prodEmptyIso (A : Obj.{u}) :
    object (prod A (discrete PEmpty.{u+1})) ≅ object (discrete PEmpty.{u+1}) where
  hom := map ⟨fun x => PEmpty.elim x.2, fun {x} _ => PEmpty.elim x.2⟩
  inv := map ⟨PEmpty.elim, fun {x} _ => PEmpty.elim x⟩
  hom_inv_id := by apply Quotient.sound; intro x; exact PEmpty.elim x.2
  inv_hom_id := by apply Quotient.sound; intro x; exact PEmpty.elim x

end ViCAR.Setoids
