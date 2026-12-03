/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR
public import Tests.VyZX.Semantics
public import Tests.ViCAR.InstanceSelection
public import Tests.ViCAR.Category

/-!
# Independent monoidal-automation consumers

The clients exercise structural equations with arbitrary atoms in native,
finite-matrix and raw ZX models. Explicit raw tensor selection is tested against
an incompatible ambient tensor; scalar and permutation mismatches remain unproved.
-/

@[expose] public section

namespace Tests.ViCAR.MonoidalAutomation

open _root_.ViCAR CategoryTheory
open scoped MonoidalCategory

section Native

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Both routes through the pentagon retain four arbitrary object boundaries. -/
example (A B D E : C) :
    (α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom =
      ((α_ A B D).hom ▷ E) ≫ (α_ A (B ⊗ D) E).hom ≫
        (A ◁ (α_ B D E).hom) := by
  vicar_monoidal

/-- Tensor units are handled by the triangle, with no strict-unit assumption. -/
example (A B : C) :
    (α_ A (𝟙_ C) B).hom ≫ (A ◁ (λ_ B).hom) = (ρ_ A).hom ▷ B := by
  vicar_monoidal

/-- The unit object's two unitors are coherently equal. -/
example : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := by
  vicar_monoidal

/-- Self-transport proof terms need not be syntactically reflexivity. -/
example (A B D : C) (p : ((A ⊗ B) ⊗ D) = ((A ⊗ B) ⊗ D)) :
    eqToHom p ≫ (α_ A B D).hom = (α_ A B D).hom := by
  vicar_monoidal

/-- Nonstructural atoms move only through the associator's naturality. -/
example {A B D A' B' D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ A' B' D').hom =
      (α_ A B D).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  vicar_monoidal

/-- Native normalization leaves a goal that ordinary monoidal reasoning can continue. -/
example {A B D A' B' D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ A' B' D').hom =
      (α_ A B D).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  vicar_monoidal_nf; vicar_monoidal

/-- Tensor interchange integrates foliation with native structural normalization. -/
example {A B D E F G : C} (f : A ⟶ B) (g : D ⟶ E)
    (h : B ⟶ F) (i : E ⟶ G) :
    (f ⊗ₘ g) ≫ (h ⊗ₘ i) = (f ≫ h) ⊗ₘ (g ≫ i) := by
  vicar_monoidal

/-- Structural inverses can surround an arbitrary arrow without changing it. -/
example {A B D E : C} (f : A ⊗ (B ⊗ D) ⟶ E) :
    ((α_ A B D).inv ≫ (α_ A B D).hom) ≫ f = f := by
  vicar_monoidal

/-- Coherence cannot identify two unspecified parallel generators. -/
example {A B : C} (_f _g : A ⟶ B) : True := by
  fail_if_success
    have : _f = _g := by
      vicar_monoidal
  trivial

end Native

section Raw

variable {O : Type*} {D : CategoryData O} [CategoryLaws D]
  (M : MonoidalData D) [MonoidalLaws M]

/-- Raw relation reflection handles the same arbitrary-object pentagon. -/
example (A B C E : O) :
    D.Rel
      (D.comp (M.associator (M.tensorObj A B) C E).hom
        (M.associator A B (M.tensorObj C E)).hom)
      (D.comp (M.tensorHom (M.associator A B C).hom (D.id E))
        (D.comp (M.associator A (M.tensorObj B C) E).hom
          (M.tensorHom (D.id A) (M.associator B C E).hom))) := by
  vicar_monoidal using M

/-- Every raw tensor choice has its own unit comparison. -/
example :
    D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom := by
  vicar_monoidal using M

/-- Raw normalization exposes its selected quotient to the native continuation. -/
example :
    D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom := by
  vicar_monoidal_nf using M; vicar_monoidal

/-- Solving one selected goal cannot normalize the next pending raw goal. -/
example {A B : O} (f : D.Hom A B) :
    D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom ∧
      D.Rel (D.comp (D.id A) f) f := by
  constructor
  vicar_monoidal using M
  guard_target = D.Rel (D.comp (D.id A) f) f
  exact CategoryLaws.id_comp f

/-- Arbitrary raw generators are retained during structural normalization. -/
example {A B C A' B' C' : O} (f : D.Hom A A') (g : D.Hom B B')
    (h : D.Hom C C') :
    D.Rel
      (D.comp (M.tensorHom (M.tensorHom f g) h) (M.associator A' B' C').hom)
      (D.comp (M.associator A B C).hom (M.tensorHom f (M.tensorHom g h))) := by
  vicar_monoidal using M

/-- The raw semantic bridge also preserves interchange between four arbitrary atoms. -/
example {A B C A' B' C' : O} (f : D.Hom A B) (g : D.Hom A' B')
    (h : D.Hom B C) (i : D.Hom B' C') :
    D.Rel (D.comp (M.tensorHom f g) (M.tensorHom h i))
      (M.tensorHom (D.comp f h) (D.comp g i)) := by
  vicar_monoidal using M

end Raw

section Lawless

/-- Raw operations supply neither monoidal nor category laws by themselves. -/
example {O : Type*} {D : CategoryData O} (M : MonoidalData D)
    (h : D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom) :
    D.Rel (M.leftUnitor M.tensorUnit).hom (M.rightUnitor M.tensorUnit).hom := by
  fail_if_success vicar_monoidal using M
  exact h

end Lawless

section LawlessCurrying

variable {O P Q : Type*} {D : CategoryData O} {E : CategoryData P}
  {T : CategoryData Q} [CategoryLaws T]

/-- Neither source index needs laws to uncurry a family into a genuine bifunctor. -/
example (F : RawFunctor D (rawFunctorCategory E T)) : RawBifunctor D E T :=
  RawBifunctor.ofCurried F

/-- Naturality relates both execution orders without assuming laws on the indices. -/
example (F : RawFunctor D (rawFunctorCategory E T))
    {A B : O} {A' B' : P} (f : D.Hom A B) (g : E.Hom A' B') :
    T.Rel ((RawBifunctor.ofCurried F).map f g)
      (T.comp ((F.map f).app A') ((F.obj B).map g)) :=
  RawBifunctor.ofCurried_map_other_order F f g

end LawlessCurrying

section ConcreteLawlessCurrying

open Tests.ViCAR.Category

/-- A genuinely unlawful Boolean index can still index a constant semantic family. -/
def constantPoint : RawFunctor unlawfulData sumData where
  obj _ := ()
  map _ := []
  map_rel _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Both indexing directions use data which provably cannot satisfy category laws. -/
def constantFamily : RawFunctor unlawfulData (rawFunctorCategory unlawfulData sumData) where
  obj _ := constantPoint
  map _ := { app _ := [], naturality _ := rfl }
  map_rel _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

example : ¬ CategoryLaws unlawfulData := unlawful_has_no_laws

/-- Uncurrying really evaluates an arbitrary pair of those unlawful generating arrows. -/
example :
    (RawBifunctor.ofCurried constantFamily).map
      (A := ()) (B := ()) (A' := ()) (B' := ()) true false = [] := rfl

end ConcreteLawlessCurrying

section AmbientTensor

open Tests.ViCAR.InstanceSelection

local instance ambientSum : MonoidalCategory (relData.{0}).QuotientCat :=
  rawSum.{0}.monoidalCategory

/-- Explicit product coherence remains usable while the ambient quotient uses sums. -/
example :
    relData.{0}.Rel (rawProduct.{0}.leftUnitor rawProduct.{0}.tensorUnit).hom
      (rawProduct.{0}.rightUnitor rawProduct.{0}.tensorUnit).hom := by
  vicar_monoidal using rawProduct.{0}

/-- Selecting a product inside the previous proof has not replaced the sum instance. -/
example : (𝟙_ (relData.{0}).QuotientCat).obj = (PEmpty : RelCat.{0}) := rfl

end AmbientTensor

section Matrix

open _root_.ViCAR.MatrixModel
open scoped Classical
attribute [local instance] Mat.kroneckerMonoidal Mat.kroneckerSymmetric

/-- Native Kronecker coherence also applies when a factor has dimension zero. -/
example (A B C : Mat ℤ) :
    (α_ (ofDim ℤ 0 ⊗ A) B C).hom ≫ (α_ (ofDim ℤ 0) A (B ⊗ C)).hom =
      ((α_ (ofDim ℤ 0) A B).hom ▷ C) ≫
        (α_ (ofDim ℤ 0) (A ⊗ B) C).hom ≫
        (ofDim ℤ 0 ◁ (α_ A B C).hom) := by
  vicar_monoidal

/-- Ordinary rectangular, potentially nonunitary matrices remain arbitrary atoms. -/
example (f : ofDim ℤ 2 ⟶ ofDim ℤ 3) (g : ofDim ℤ 0 ⟶ ofDim ℤ 5)
    (h : ofDim ℤ 1 ⟶ ofDim ℤ 2) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  vicar_monoidal

/-- The concrete matrix raw adapter also reuses native coherence. -/
example :
    (data ℤ).Rel ((monoidalData ℤ).leftUnitor (monoidalData ℤ).tensorUnit).hom
      ((monoidalData ℤ).rightUnitor (monoidalData ℤ).tensorUnit).hom := by
  vicar_monoidal using monoidalData ℤ

end Matrix

section ZX

open _root_.ViCAR.ZXModel VyZX

/-- Full actual ZX interchange uses the same C5-to-C6 typed scheduling interface. -/
example {n m k p q r : Nat} (f : ZX n m) (g : ZX m k)
    (h : ZX p q) (i : ZX q r) :
    ZX.Exact ((f.stack h).compose (g.stack i)) ((f.compose g).stack (h.compose i)) := by
  vicar_monoidal using monoidal .exact

/-- Actual boundary-reparenthesizing graphs retain their arithmetic transports. -/
example {n m p q r s : Nat} (f : ZX n m) (g : ZX p q) (h : ZX r s) :
    ZX.Exact (((f.stack g).stack h).compose (ZX.associator m q s))
      ((ZX.associator n p r).compose (f.stack (g.stack h))) := by
  vicar_monoidal using monoidal .exact

/-- The same actual graphs can be used under the projective scalar policy. -/
example {n m p q r s : Nat} (f : ZX n m) (g : ZX p q) (h : ZX r s) :
    ZX.Proportional (((f.stack g).stack h).compose (ZX.associator m q s))
      ((ZX.associator n p r).compose (f.stack (g.stack h))) := by
  vicar_monoidal using monoidal .projective

/-- Zero-register transports are included in exact structural inverse cancellation. -/
example (n m : Nat) :
    ZX.Exact
      ((ZX.associator 0 n m).compose (ZX.invassociator 0 n m))
      (ZX.wires ((0 + n) + m)) := by
  vicar_monoidal using monoidal .exact

/-- Structural normalization does not assign arbitrary swaps the identity action. -/
example : True := by
  fail_if_success
    have : ZX.Exact (ZX.blockSwap 1 1) (ZX.wires (1 + 1)) := by
      vicar_monoidal using monoidal .exact
  trivial

/-- Exact amplitudes and the projective zero orbit survive the tactic boundary. -/
example : True := by
  fail_if_success
    have : ZX.Exact (ZX.zSpider 0 0 0) ZX.empty := by
      vicar_monoidal using monoidal .exact
  fail_if_success
    have : ZX.Proportional (ZX.zSpider 0 0 Real.pi) ZX.empty := by
      vicar_monoidal using monoidal .projective
  trivial

end ZX

end Tests.ViCAR.MonoidalAutomation
