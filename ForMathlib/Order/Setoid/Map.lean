/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Basic.FunLike.Basic
public import ForMathlib.Order.Setoid.Sum
public import Mathlib.Order.RelIso.Basic

/-! # Maps between setoids and functions between their quotients

`Setoid.Hom` retains a function on representatives. Its pointwise target relation
is exactly equality of induced quotient functions. Quotienting these maps gives
all functions between the quotient types, with representative choice used only
for the inverse of `quotientHomEquiv`.

The setoid-indexed wrapper retains the `respects` field used by existing
constructions. It implements `RelHomClass` and reuses native `RelHom` operations
through representative-preserving conversions.
-/

@[expose] public section

namespace Setoid

variable {α β γ : Type*}

/-- A function preserving the specified equivalence relations. -/
structure Hom (r : Setoid α) (s : Setoid β) where
  /-- The function on actual representatives. -/
  toFun : α → β
  /-- Related inputs have related outputs. -/
  respects : ∀ {a b}, r a b → s (toFun a) (toFun b)

namespace Hom

variable {r : Setoid α} {s : Setoid β} {t : Setoid γ}

instance : FunLike (Hom r s) α β where
  coe := toFun
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases h
    rfl

instance : RelHomClass (Hom r s) r.r s.r where
  map_rel f := f.respects

@[ext] theorem ext {f g : Hom r s} (h : ∀ a, f a = g a) : f = g := by
  cases f; cases g
  simp_all only [mk.injEq]
  exact funext h

/-- Forget the bundled setoid endpoints without changing representatives. -/
def toRelHom (f : Hom r s) : RelHom r.r s.r := ⟨f, map_rel f⟩

/-- Use a native relation homomorphism between the chosen setoids. -/
def ofRelHom (f : RelHom r.r s.r) : Hom r s := ⟨f, map_rel f⟩

@[simp] theorem toRelHom_apply (f : Hom r s) (a : α) : f.toRelHom a = f a := rfl
@[simp] theorem ofRelHom_apply (f : RelHom r.r s.r) (a : α) : ofRelHom f a = f a := rfl

@[simp] theorem toRelHom_ofRelHom (f : RelHom r.r s.r) : (ofRelHom f).toRelHom = f :=
  RelHom.ext fun _ => rfl

@[simp] theorem ofRelHom_toRelHom (f : Hom r s) : ofRelHom f.toRelHom = f :=
  ext fun _ => rfl

/-- Identity on representatives, reusing the native relation homomorphism. -/
def id (r : Setoid α) : Hom r r := ofRelHom (RelHom.id r.r)

/-- Composition of representative maps, in function-composition order. -/
def comp (g : Hom s t) (f : Hom r s) : Hom r t :=
  ofRelHom (g.toRelHom.comp f.toRelHom)

@[simp] theorem toRelHom_id (r : Setoid α) : (id r).toRelHom = RelHom.id r.r := rfl
@[simp] theorem toRelHom_comp (g : Hom s t) (f : Hom r s) :
    (comp g f).toRelHom = g.toRelHom.comp f.toRelHom := rfl

@[simp] theorem id_apply (r : Setoid α) (a : α) : id r a = a := rfl
@[simp] theorem comp_apply (g : Hom s t) (f : Hom r s) (a : α) :
    comp g f a = g (f a) := rfl

@[simp] theorem coe_id (r : Setoid α) : ⇑(id r) = _root_.id := rfl
@[simp] theorem coe_comp (g : Hom s t) (f : Hom r s) : ⇑(comp g f) = g ∘ f := rfl

@[simp] theorem id_comp (f : Hom r s) : comp (id s) f = f := by
  ext a
  rfl

@[simp] theorem comp_id (f : Hom r s) : comp f (id r) = f := by
  ext a
  rfl

theorem comp_assoc {δ : Type*} {v : Setoid δ} (h : Hom t v) (g : Hom s t)
    (f : Hom r s) : comp (comp h g) f = comp h (comp g f) := rfl

/-- Two representative maps have pointwise related outputs. -/
def Rel (f g : Hom r s) : Prop := ∀ a, s (f a) (g a)

@[refl] theorem Rel.refl (f : Hom r s) : Rel f f := fun a => s.refl (f a)
@[symm] theorem Rel.symm {f g : Hom r s} (h : Rel f g) : Rel g f :=
  fun a => s.symm (h a)
@[trans] theorem Rel.trans {f g h : Hom r s} (hfg : Rel f g) (hgh : Rel g h) :
    Rel f h := fun a => s.trans (hfg a) (hgh a)

theorem comp_congr {g g' : Hom s t} {f f' : Hom r s}
    (hg : Rel g g') (hf : Rel f f') : Rel (comp g f) (comp g' f') :=
  fun a => t.trans (g.respects (hf a)) (hg (f' a))

/-- The induced function on quotient types. -/
def quotientMap (f : Hom r s) : Quotient r → Quotient s :=
  Quotient.map f (fun _ _ h => f.respects h)

@[simp] theorem quotientMap_mk (f : Hom r s) (a : α) :
    f.quotientMap (Quotient.mk r a) = Quotient.mk s (f a) := rfl

@[simp] theorem quotientMap_id (r : Setoid α) : (id r).quotientMap = _root_.id := by
  funext q
  induction q using Quotient.inductionOn
  rfl

@[simp] theorem quotientMap_comp (g : Hom s t) (f : Hom r s) :
    (comp g f).quotientMap = g.quotientMap ∘ f.quotientMap := by
  funext q
  induction q using Quotient.inductionOn
  rfl

/-- Quotient functions agree exactly when the original outputs are related. -/
theorem quotientMap_eq_iff (f g : Hom r s) : f.quotientMap = g.quotientMap ↔ Rel f g := by
  constructor
  · intro h a
    exact Quotient.exact (congrFun h (Quotient.mk r a))
  · intro h
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact Quotient.sound (h a)

/-- The equivalence relation used to identify representative maps. -/
def setoid (r : Setoid α) (s : Setoid β) : Setoid (Hom r s) :=
  ⟨Rel, ⟨Rel.refl, Rel.symm, Rel.trans⟩⟩

/-- Choose representatives for an arbitrary function between quotient types. -/
noncomputable def ofQuotient (f : Quotient r → Quotient s) : Hom r s where
  toFun a := (f (Quotient.mk r a)).out
  respects h := by
    have heq := congrArg f (Quotient.sound h)
    apply Quotient.exact
    simpa using heq

@[simp] theorem quotientMap_ofQuotient (f : Quotient r → Quotient s) :
    (ofQuotient f).quotientMap = f := by
  funext q
  induction q using Quotient.inductionOn with
  | h a => exact Quotient.out_eq _

/-- Pointwise equivalence classes of maps are precisely functions between quotients. -/
noncomputable def quotientHomEquiv (r : Setoid α) (s : Setoid β) :
    Quotient (setoid r s) ≃ (Quotient r → Quotient s) where
  toFun := Quotient.lift quotientMap (fun f g h => (quotientMap_eq_iff f g).2 h)
  invFun f := Quotient.mk _ (ofQuotient f)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
      apply Quotient.sound
      exact (quotientMap_eq_iff _ _).1 (quotientMap_ofQuotient f.quotientMap)
  right_inv := quotientMap_ofQuotient

@[simp] theorem quotientHomEquiv_mk (f : Hom r s) :
    quotientHomEquiv r s (Quotient.mk _ f) = f.quotientMap := rfl

section ProductAndSum

variable {α' β' : Type*} {r' : Setoid α'} {s' : Setoid β'}

/-- Map the two components of a product of setoids. -/
def prodMap (f : Hom r s) (g : Hom r' s') : Hom (r.prod r') (s.prod s') :=
  ⟨Prod.map f g, fun h => ⟨f.respects h.1, g.respects h.2⟩⟩

/-- Map two disjoint summands without changing their tags. -/
def sumMap (f : Hom r s) (g : Hom r' s') : Hom (r.sum r') (s.sum s') where
  toFun := Sum.map f g
  respects := by
    intro x y h
    cases x <;> cases y
    · exact f.respects h
    · exact False.elim h
    · exact False.elim h
    · exact g.respects h

/-- Product comparison is natural with respect to representative maps. -/
theorem quotientMap_prodMap (f : Hom r s) (g : Hom r' s') :
    (Setoid.prodQuotientEquiv s s').symm ∘ (prodMap f g).quotientMap =
      Prod.map f.quotientMap g.quotientMap ∘ (Setoid.prodQuotientEquiv r r').symm := by
  funext q
  induction q using Quotient.inductionOn
  rfl

/-- Sum comparison is natural with respect to representative maps. -/
theorem quotientMap_sumMap (f : Hom r s) (g : Hom r' s') :
    Setoid.sumQuotientEquiv s s' ∘ (sumMap f g).quotientMap =
      Sum.map f.quotientMap g.quotientMap ∘ Setoid.sumQuotientEquiv r r' := by
  funext q
  induction q using Quotient.inductionOn with
  | h a => cases a <;> rfl

end ProductAndSum

/-- Apply an indexed family of representative maps componentwise. -/
def piMap {ι : Type*} {A B : ι → Type*} {r : ∀ i, Setoid (A i)} {s : ∀ i, Setoid (B i)}
    (f : ∀ i, Hom (r i) (s i)) : Hom (@piSetoid _ _ r) (@piSetoid _ _ s) :=
  ⟨fun a i => f i (a i), fun h i => (f i).respects (h i)⟩

/-- Infinite-product comparison also commutes with componentwise maps. -/
theorem quotientMap_piMap {ι : Type*} {A B : ι → Type*}
    {r : ∀ i, Setoid (A i)} {s : ∀ i, Setoid (B i)} (f : ∀ i, Hom (r i) (s i))
    (q : Quotient (@piSetoid _ _ r)) (i : ι) :
    (Setoid.piQuotientEquiv s).symm ((piMap f).quotientMap q) i =
      (f i).quotientMap ((Setoid.piQuotientEquiv r).symm q i) := by
  induction q using Quotient.inductionOn
  rfl

section DependentSum

variable {ι : Type*} {A : ι → Type*} {r : ∀ i, Setoid (A i)}

/-- Include a summand while retaining its representative and tag. -/
def sigmaIn (r : ∀ i, Setoid (A i)) (i : ι) : Hom (r i) (Setoid.sigma r) :=
  ⟨Sigma.mk i, fun h => Relation.EqvGen.rel _ _ (.same i _ _ h)⟩

@[simp] theorem sigmaIn_apply (r : ∀ i, Setoid (A i)) (i : ι) (a : A i) :
    sigmaIn r i a = ⟨i, a⟩ := rfl

/-- Descend a family of representative maps from a disjoint sum of setoids. -/
def sigmaDesc (f : ∀ i, Hom (r i) s) : Hom (Setoid.sigma r) s where
  toFun x := f x.1 x.2
  respects := by
    intro a b h
    induction h with
    | rel a b hab => cases hab with | same i a b hab => exact (f i).respects hab
    | refl a => exact s.refl _
    | symm a b _ ih => exact s.symm ih
    | trans a b c _ _ hab hbc => exact s.trans hab hbc

@[simp] theorem sigmaDesc_apply (f : ∀ i, Hom (r i) s) (i : ι) (a : A i) :
    sigmaDesc f ⟨i, a⟩ = f i a := rfl

/-- The descended map restricts to the original representative map on each summand. -/
@[simp] theorem sigmaDesc_comp_sigmaIn (f : ∀ i, Hom (r i) s) (i : ι) :
    comp (sigmaDesc f) (sigmaIn r i) = f i := by
  ext a
  rfl

/-- Restrictions determine a map from a disjoint sum on actual representatives. -/
theorem sigmaDesc_unique (f : ∀ i, Hom (r i) s) (g : Hom (Setoid.sigma r) s)
    (h : ∀ i, comp g (sigmaIn r i) = f i) : g = sigmaDesc f := by
  apply ext
  intro x
  exact congrArg (fun k : Hom (r x.1) s => k x.2) (h x.1)

/-- Restrictions also determine the descended map modulo the target relation. -/
theorem sigmaDesc_unique_rel (f : ∀ i, Hom (r i) s) (g : Hom (Setoid.sigma r) s)
    (h : ∀ i, Rel (comp g (sigmaIn r i)) (f i)) : Rel g (sigmaDesc f) :=
  fun x => h x.1 x.2

end DependentSum

end Hom
end Setoid
