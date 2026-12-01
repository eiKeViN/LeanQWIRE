/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Products and coproducts of relations

In the category of relations, disjoint sums are both categorical products and
coproducts. The product projections select a summand; the coproduct inclusions
insert its tag. Their universal maps admit arbitrary relations, including
nondeterministic ones. Dependent sums give products and coproducts over every
index type in the carrier universe, including infinite and empty ones.

## Main definitions

- `sumObj` and `indexedSumObj` name the binary and indexed disjoint-sum carriers.
- `sumProductIsLimit` and `sumCoproductIsColimit` give the binary universal properties.
- `indexedSumIsLimit` and `indexedSumIsColimit` give the corresponding indexed properties.
- `emptyIsTerminal` and `emptyIsInitial` cover the empty carrier.
-/

@[expose] public section

universe u

namespace CategoryTheory.RelCat

open CategoryTheory.Limits
open scoped SetRel

/-- The disjoint sum, regarded as an object of the category of relations. -/
def sumObj (X Y : RelCat.{u}) : RelCat.{u} := X ⊕ Y

/-- The dependent disjoint sum, regarded as an object of the category of relations. -/
def indexedSumObj {I : Type u} (F : I → RelCat.{u}) : RelCat.{u} := (i : I) × F i

/-- Relational projection selecting the left summand. -/
def sumFst (X Y : RelCat.{u}) : sumObj X Y ⟶ X :=
  Hom.ofRel {p | p.1 = Sum.inl p.2}

/-- Relational projection selecting the right summand. -/
def sumSnd (X Y : RelCat.{u}) : sumObj X Y ⟶ Y :=
  Hom.ofRel {p | p.1 = Sum.inr p.2}

/-- Pair arbitrary relations by tagging their outputs. -/
def sumPair {X A B : RelCat.{u}} (f : X ⟶ A) (g : X ⟶ B) :
    X ⟶ sumObj A B :=
  Hom.ofRel {p | match p.2 with
    | .inl a => p.1 ~[f.rel] a
    | .inr b => p.1 ~[g.rel] b}

@[simp] theorem sumPair_fst {X A B : RelCat.{u}} (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ sumFst A B = f := by
  apply Hom.ext
  ext ⟨x, a⟩
  change (∃ p : A ⊕ B,
    (match p with | .inl a => x ~[f.rel] a | .inr b => x ~[g.rel] b) ∧
      p = .inl a) ↔ x ~[f.rel] a
  simp

@[simp] theorem sumPair_snd {X A B : RelCat.{u}} (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ sumSnd A B = g := by
  apply Hom.ext
  ext ⟨x, b⟩
  change (∃ p : A ⊕ B,
    (match p with | .inl a => x ~[f.rel] a | .inr b => x ~[g.rel] b) ∧
      p = .inr b) ↔ x ~[g.rel] b
  simp

/-- The two projections determine a relation into the disjoint sum. -/
theorem sumPair_unique {X A B : RelCat.{u}} (f : X ⟶ A) (g : X ⟶ B)
    (m : X ⟶ sumObj A B)
    (h₁ : m ≫ sumFst A B = f) (h₂ : m ≫ sumSnd A B = g) : m = sumPair f g := by
  apply Hom.ext
  ext ⟨x, p⟩
  cases p with
  | inl a =>
    have ha := congrArg (fun k : X ⟶ A => x ~[k.rel] a) h₁
    change (∃ p : A ⊕ B, x ~[m.rel] p ∧ p = .inl a) = (x ~[f.rel] a) at ha
    change (x ~[m.rel] Sum.inl a) ↔ (x ~[f.rel] a)
    simpa using ha
  | inr b =>
    have hb := congrArg (fun k : X ⟶ B => x ~[k.rel] b) h₂
    change (∃ p : A ⊕ B, x ~[m.rel] p ∧ p = .inr b) = (x ~[g.rel] b) at hb
    change (x ~[m.rel] Sum.inr b) ↔ (x ~[g.rel] b)
    simpa using hb

/-- The chosen binary product cone has disjoint-sum carrier. -/
def sumProductFan (X Y : RelCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (sumFst X Y) (sumSnd X Y)

/-- Disjoint sum satisfies the binary product universal property in `RelCat`. -/
def sumProductIsLimit (X Y : RelCat.{u}) : IsLimit (sumProductFan X Y) :=
  BinaryFan.isLimitMk (fun s => sumPair s.fst s.snd)
    (fun _ => sumPair_fst _ _) (fun _ => sumPair_snd _ _)
    (fun s m h₁ h₂ => sumPair_unique s.fst s.snd m h₁ h₂)

/-- The empty type is terminal in the category of relations. -/
def emptyIsTerminal : IsTerminal (C := RelCat.{u}) PEmpty :=
  IsTerminal.ofUniqueHom (fun _ => Hom.ofRel ∅) (by
    intro X f
    apply Hom.ext
    ext ⟨x, y⟩
    exact PEmpty.elim y)

/-- Relational coproduct injection of the left summand. -/
def sumInl (X Y : RelCat.{u}) : X ⟶ sumObj X Y :=
  Hom.ofRel {p | p.2 = Sum.inl p.1}

/-- Relational coproduct injection of the right summand. -/
def sumInr (X Y : RelCat.{u}) : Y ⟶ sumObj X Y :=
  Hom.ofRel {p | p.2 = Sum.inr p.1}

/-- Descend arbitrary relations from a disjoint sum by inspecting its input tag. -/
def sumDesc {A B X : RelCat.{u}} (f : A ⟶ X) (g : B ⟶ X) :
    sumObj A B ⟶ X :=
  Hom.ofRel {p | match p.1 with
    | .inl a => a ~[f.rel] p.2
    | .inr b => b ~[g.rel] p.2}

@[simp] theorem sumInl_desc {A B X : RelCat.{u}} (f : A ⟶ X) (g : B ⟶ X) :
    sumInl A B ≫ sumDesc f g = f := by
  apply Hom.ext
  ext ⟨a, x⟩
  change (∃ p : A ⊕ B, p = .inl a ∧
    (match p with | .inl a => a ~[f.rel] x | .inr b => b ~[g.rel] x)) ↔ a ~[f.rel] x
  simp

@[simp] theorem sumInr_desc {A B X : RelCat.{u}} (f : A ⟶ X) (g : B ⟶ X) :
    sumInr A B ≫ sumDesc f g = g := by
  apply Hom.ext
  ext ⟨b, x⟩
  change (∃ p : A ⊕ B, p = .inr b ∧
    (match p with | .inl a => a ~[f.rel] x | .inr b => b ~[g.rel] x)) ↔ b ~[g.rel] x
  simp

/-- The two injections determine a relation out of the disjoint sum. -/
theorem sumDesc_unique {A B X : RelCat.{u}} (f : A ⟶ X) (g : B ⟶ X)
    (m : sumObj A B ⟶ X)
    (h₁ : sumInl A B ≫ m = f) (h₂ : sumInr A B ≫ m = g) : m = sumDesc f g := by
  apply Hom.ext
  ext ⟨p, x⟩
  cases p with
  | inl a =>
    have ha := congrArg (fun k : A ⟶ X => a ~[k.rel] x) h₁
    change (∃ p : A ⊕ B, p = .inl a ∧ p ~[m.rel] x) = (a ~[f.rel] x) at ha
    change (Sum.inl a ~[m.rel] x) ↔ (a ~[f.rel] x)
    simpa using ha
  | inr b =>
    have hb := congrArg (fun k : B ⟶ X => b ~[k.rel] x) h₂
    change (∃ p : A ⊕ B, p = .inr b ∧ p ~[m.rel] x) = (b ~[g.rel] x) at hb
    change (Sum.inr b ~[m.rel] x) ↔ (b ~[g.rel] x)
    simpa using hb

/-- The chosen binary coproduct cocone has disjoint-sum carrier. -/
def sumCoproductCofan (X Y : RelCat.{u}) : BinaryCofan X Y :=
  BinaryCofan.mk (sumInl X Y) (sumInr X Y)

/-- Disjoint sum also satisfies the binary coproduct universal property in `RelCat`. -/
def sumCoproductIsColimit (X Y : RelCat.{u}) : IsColimit (sumCoproductCofan X Y) :=
  BinaryCofan.isColimitMk (fun s => sumDesc s.inl s.inr)
    (fun _ => sumInl_desc _ _) (fun _ => sumInr_desc _ _)
    (fun s m h₁ h₂ => sumDesc_unique s.inl s.inr m h₁ h₂)

/-- The empty type is also initial in the category of relations. -/
def emptyIsInitial : IsInitial (C := RelCat.{u}) PEmpty :=
  IsInitial.ofUniqueHom (fun _ => Hom.ofRel ∅) (by
    intro X f
    apply Hom.ext
    ext ⟨x, y⟩
    exact PEmpty.elim x)

/-- Projection from a dependent disjoint sum selecting a fixed tag. -/
def indexedSumProjection {I : Type u} (F : I → RelCat.{u}) (i : I) :
    indexedSumObj F ⟶ F i :=
  Hom.ofRel {p | p.1 = ⟨i, p.2⟩}

/-- Assemble a family of relations into its dependent disjoint sum. -/
def indexedSumPair {I : Type u} {F : I → RelCat.{u}} {X : RelCat.{u}}
    (f : ∀ i, X ⟶ F i) : X ⟶ indexedSumObj F :=
  Hom.ofRel {p | p.1 ~[(f p.2.1).rel] p.2.2}

@[simp] theorem indexedSumPair_projection {I : Type u} {F : I → RelCat.{u}} {X : RelCat.{u}}
    (f : ∀ i, X ⟶ F i) (i : I) :
    indexedSumPair f ≫ indexedSumProjection F i = f i := by
  apply Hom.ext
  ext ⟨x, a⟩
  change (∃ p : (j : I) × F j, x ~[(f p.1).rel] p.2 ∧ p = ⟨i, a⟩) ↔ x ~[(f i).rel] a
  simp

set_option backward.isDefEq.respectTransparency false in
/-- All projections determine a relation into the dependent disjoint sum. -/
theorem indexedSumPair_unique {I : Type u} {F : I → RelCat.{u}} {X : RelCat.{u}}
    (f : ∀ i, X ⟶ F i) (m : X ⟶ indexedSumObj F)
    (h : ∀ i, m ≫ indexedSumProjection F i = f i) : m = indexedSumPair f := by
  apply Hom.ext
  ext ⟨x, ⟨i, a⟩⟩
  have hx := congrArg (fun k : X ⟶ F i => x ~[k.rel] a) (h i)
  change (∃ p : (j : I) × F j, x ~[m.rel] p ∧ p = ⟨i, a⟩) = (x ~[(f i).rel] a) at hx
  change (x ~[m.rel] ⟨i, a⟩) ↔ (x ~[(f i).rel] a)
  simpa using hx

/-- The chosen indexed product fan has dependent-sum carrier. -/
def indexedSumFan {I : Type u} (F : I → RelCat.{u}) : Fan F :=
  Fan.mk (indexedSumObj F) (indexedSumProjection F)

/-- Every small dependent disjoint sum is a categorical product of relations. -/
def indexedSumIsLimit {I : Type u} (F : I → RelCat.{u}) : IsLimit (indexedSumFan F) :=
  Fan.IsLimit.mk _ (fun s => indexedSumPair s.proj)
    (fun s i => indexedSumPair_projection s.proj i)
    (fun s m h => indexedSumPair_unique s.proj m h)

/-- Inclusion into a dependent disjoint sum at a fixed tag. -/
def indexedSumInclusion {I : Type u} (F : I → RelCat.{u}) (i : I) :
    F i ⟶ indexedSumObj F :=
  Hom.ofRel {p | p.2 = ⟨i, p.1⟩}

/-- Descend a family of relations from its dependent disjoint sum. -/
def indexedSumDesc {I : Type u} {F : I → RelCat.{u}} {X : RelCat.{u}}
    (f : ∀ i, F i ⟶ X) : indexedSumObj F ⟶ X :=
  Hom.ofRel {p | p.1.2 ~[(f p.1.1).rel] p.2}

@[simp] theorem indexedSumInclusion_desc {I : Type u} {F : I → RelCat.{u}} {X : RelCat.{u}}
    (f : ∀ i, F i ⟶ X) (i : I) :
    indexedSumInclusion F i ≫ indexedSumDesc f = f i := by
  apply Hom.ext
  ext ⟨a, x⟩
  change (∃ p : (j : I) × F j, p = ⟨i, a⟩ ∧ p.2 ~[(f p.1).rel] x) ↔ a ~[(f i).rel] x
  simp

set_option backward.isDefEq.respectTransparency false in
/-- All inclusions determine a relation out of the dependent disjoint sum. -/
theorem indexedSumDesc_unique {I : Type u} {F : I → RelCat.{u}} {X : RelCat.{u}}
    (f : ∀ i, F i ⟶ X) (m : indexedSumObj F ⟶ X)
    (h : ∀ i, indexedSumInclusion F i ≫ m = f i) : m = indexedSumDesc f := by
  apply Hom.ext
  ext ⟨⟨i, a⟩, x⟩
  have hx := congrArg (fun k : F i ⟶ X => a ~[k.rel] x) (h i)
  change (∃ p : (j : I) × F j, p = ⟨i, a⟩ ∧ p ~[m.rel] x) = (a ~[(f i).rel] x) at hx
  change (⟨i, a⟩ ~[m.rel] x) ↔ (a ~[(f i).rel] x)
  simpa using hx

/-- The chosen indexed coproduct cofan has dependent-sum carrier. -/
def indexedSumCofan {I : Type u} (F : I → RelCat.{u}) : Cofan F :=
  Cofan.mk (indexedSumObj F) (indexedSumInclusion F)

/-- Every small dependent disjoint sum is a categorical coproduct of relations. -/
def indexedSumIsColimit {I : Type u} (F : I → RelCat.{u}) : IsColimit (indexedSumCofan F) :=
  Cofan.IsColimit.mk _ (fun s => indexedSumDesc s.inj)
    (fun s i => indexedSumInclusion_desc s.inj i)
    (fun s m h => indexedSumDesc_unique s.inj m h)

/-- `RelCat` has all products indexed by a type in the carrier universe. -/
instance : HasProducts.{u} RelCat.{u} :=
  hasProducts_of_limit_fans indexedSumFan indexedSumIsLimit

/-- `RelCat` has all coproducts indexed by a type in the carrier universe. -/
instance : HasCoproducts.{u} RelCat.{u} :=
  hasCoproducts_of_colimit_cofans indexedSumCofan indexedSumIsColimit

instance : HasFiniteProducts RelCat.{u} := hasFiniteProducts_of_hasProducts _

instance : HasFiniteCoproducts RelCat.{u} := hasFiniteCoproducts_of_hasCoproducts _

/-- Compare the native chosen binary coproduct with the explicit sum carrier. -/
noncomputable def sumCoprodIso (X Y : RelCat.{u}) : X ⨿ Y ≅ sumObj X Y :=
  (coprodIsCoprod X Y).coconePointUniqueUpToIso (sumCoproductIsColimit X Y)

@[reassoc (attr := simp)] theorem coprod_inl_sumCoprodIso_hom (X Y : RelCat.{u}) :
    coprod.inl ≫ (sumCoprodIso X Y).hom = sumInl X Y :=
  (coprodIsCoprod X Y).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.left⟩

@[reassoc (attr := simp)] theorem coprod_inr_sumCoprodIso_hom (X Y : RelCat.{u}) :
    coprod.inr ≫ (sumCoprodIso X Y).hom = sumInr X Y :=
  (coprodIsCoprod X Y).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.right⟩

@[reassoc (attr := simp)] theorem sumInl_sumCoprodIso_inv (X Y : RelCat.{u}) :
    sumInl X Y ≫ (sumCoprodIso X Y).inv = coprod.inl :=
  (coprodIsCoprod X Y).comp_coconePointUniqueUpToIso_inv
    (sumCoproductIsColimit X Y) ⟨WalkingPair.left⟩

@[reassoc (attr := simp)] theorem sumInr_sumCoprodIso_inv (X Y : RelCat.{u}) :
    sumInr X Y ≫ (sumCoprodIso X Y).inv = coprod.inr :=
  (coprodIsCoprod X Y).comp_coconePointUniqueUpToIso_inv
    (sumCoproductIsColimit X Y) ⟨WalkingPair.right⟩

end CategoryTheory.RelCat
