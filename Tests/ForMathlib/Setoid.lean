/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Order.Setoid.Map
public import Mathlib.Data.Nat.ModEq
public meta import ForMathlib.Order.Setoid.Map

/-!
# Arithmetic and indexed uses of the shared setoid API

Parity supplies unequal representatives and maps with equal quotient semantics.
Disjoint sums retain tags even across infinite dependent families.
-/

@[expose] public section

namespace Tests.ForMathlib.Setoids

/-- Choosing the endpoint relations leaves application of a supplied function executable. -/
noncomputable def chosenSetoid : Setoid Nat :=
  Classical.choice (show Nonempty (Setoid Nat) from ⟨⊥⟩)

def runChosen (f : Setoid.Hom chosenSetoid chosenSetoid) (n : Nat) : Nat := f n

/-- info: 7 -/
#guard_msgs in
#eval runChosen ⟨fun n => n, fun h => h⟩ 7

def parity : Setoid Nat := Setoid.ker (fun n : Nat => n % 2)

def shiftTwo : Setoid.Hom parity parity where
  toFun n := n + 2
  respects := by
    intro a b h
    change a % 2 = b % 2 at h
    change (a + 2) % 2 = (b + 2) % 2
    simpa [Nat.add_mod] using h

/-- Native relation-homomorphism results apply directly through the shared class. -/
example {a b : Nat} (h : parity a b) : parity (shiftTwo a) (shiftTwo b) :=
  map_rel shiftTwo h

/-- A native refinement map supplies the quotient map without a new preservation proof. -/
def forgetParity : Setoid.Hom parity (⊤ : Setoid Nat) :=
  Setoid.Hom.ofRelHom (RelHom.ofLE le_top)

example (n : Nat) : forgetParity.quotientMap (Quotient.mk parity n) =
    Quotient.mk (⊤ : Setoid Nat) n := rfl

example (a b : Nat) : forgetParity.quotientMap (Quotient.mk parity a) =
    forgetParity.quotientMap (Quotient.mk parity b) := Quotient.sound trivial

theorem shift_is_not_identity : shiftTwo ≠ Setoid.Hom.id parity := by
  intro h
  have := congrArg (fun f : Setoid.Hom parity parity => f 0) h
  contradiction

theorem shift_has_identity_semantics : shiftTwo.quotientMap = (Setoid.Hom.id parity).quotientMap :=
  (Setoid.Hom.quotientMap_eq_iff _ _).2 (by
    intro n
    change (n + 2) % 2 = n % 2
    simp)

/-- A second parity-preserving map makes composition order observable. -/
def double : Setoid.Hom parity parity where
  toFun n := 2 * n
  respects := by
    intro a b _
    change (2 * a) % 2 = (2 * b) % 2
    simp

example : Setoid.Hom.comp double shiftTwo 0 = 4 := rfl
example : Setoid.Hom.comp shiftTwo double 0 = 2 := rfl

/-- Different carriers check composition inference independently of endomorphisms. -/
example (r : Setoid Int) (f : Setoid.Hom (⊥ : Setoid Bool) parity)
    (g : Setoid.Hom parity r) : ⇑(g.comp f) = g ∘ f := by simp

example : Quotient.mk (Setoid.Hom.setoid parity parity) shiftTwo =
    Quotient.mk _ (Setoid.Hom.id parity) :=
  Quotient.sound ((Setoid.Hom.quotientMap_eq_iff _ _).1 shift_has_identity_semantics)

/-- Native kernel exactness identifies precisely the maps with the same quotient function. -/
example (f g : Setoid.Hom parity parity) :
    Quotient.mk (Setoid.Hom.setoid parity parity) f = Quotient.mk _ g ↔
      f.quotientMap = g.quotientMap := by
  rw [Setoid.Hom.setoid_eq_ker, Quotient.eq]
  rfl

/-- Every function of parity classes has a representative-preserving realization. -/
example (f : Quotient parity → Quotient parity) :
    (Setoid.Hom.quotientHomEquiv parity parity)
      (Quotient.mk _ (Setoid.Hom.ofQuotient f)) = f :=
  Setoid.Hom.quotientMap_ofQuotient f

/-- The first-isomorphism construction keeps forward computation on representatives. -/
example (f : Setoid.Hom parity parity) :
    Setoid.Hom.quotientHomEquiv parity parity (Quotient.mk _ f) = f.quotientMap := rfl

/-- Its inverse still uses the supplied representative section, without choosing another one. -/
example (f : Quotient parity → Quotient parity) :
    (Setoid.Hom.quotientHomEquiv parity parity).symm f =
      Quotient.mk _ (Setoid.Hom.ofQuotient f) := rfl

/-- Map composition is tested at quotient level, not equality of representative functions. -/
example : (Setoid.Hom.comp shiftTwo shiftTwo).quotientMap = _root_.id := by
  rw [Setoid.Hom.quotientMap_comp, shift_has_identity_semantics,
    Setoid.Hom.quotientMap_id]
  rfl

example : Setoid.sumQuotientEquiv parity parity
    (Quotient.mk _ (Sum.inl 2)) = Sum.inl (Quotient.mk parity 0) :=
  congrArg Sum.inl (Quotient.sound rfl)

def finiteParity (n : Nat) : Setoid (Fin (n + 2)) :=
  Setoid.ker (fun x => x.val % 2)

/-- Forget the varying finite bound while preserving parity. -/
def finiteValue (n : Nat) : Setoid.Hom (finiteParity n) parity :=
  ⟨Fin.val, fun h => h⟩

/-- The exact fiber relation retains parity as well as the tag. -/
example (n : Nat) (a b : Fin (n + 2)) :
    Setoid.sigma finiteParity ⟨n, a⟩ ⟨n, b⟩ ↔ a.val % 2 = b.val % 2 := by
  simp only [Setoid.sigma_mk_rel_iff]
  rfl

example : Quotient.mk (Setoid.sigma finiteParity) ⟨2, (0 : Fin 4)⟩ =
    Quotient.mk _ ⟨2, (2 : Fin 4)⟩ :=
  Quotient.sound ((Setoid.sigma_mk_rel_iff _ _ _ _).2 rfl)

example : Quotient.mk (Setoid.sigma finiteParity) ⟨2, (0 : Fin 4)⟩ ≠
    Quotient.mk _ ⟨2, (1 : Fin 4)⟩ := by
  intro h
  have hrel := (Setoid.sigma_mk_rel_iff _ _ _ _).1 (Quotient.exact h)
  change 0 % 2 = 1 % 2 at hrel
  contradiction

/-- Descending an infinite dependent family uses only the public morphism API. -/
example (n : Nat) :
    (Setoid.Hom.sigmaDesc finiteValue).comp (Setoid.Hom.sigmaIn finiteParity n) =
      finiteValue n := by simp

example (g : Setoid.Hom (Setoid.sigma finiteParity) parity)
    (h : ∀ n, g.comp (Setoid.Hom.sigmaIn finiteParity n) = finiteValue n) :
    g = Setoid.Hom.sigmaDesc finiteValue := Setoid.Hom.sigmaDesc_unique _ _ h

/-- The dependent family has infinitely many components of different finite sizes. -/
example (n : Nat) (a : Fin (n + 2)) :
    Setoid.sigmaQuotientEquiv finiteParity (Quotient.mk _ ⟨n, a⟩) =
      ⟨n, Quotient.mk (finiteParity n) a⟩ := rfl

example : Quotient.mk (Setoid.sigma finiteParity) ⟨0, (0 : Fin 2)⟩ ≠
    Quotient.mk _ ⟨1, (0 : Fin 3)⟩ := by
  intro h
  have := Setoid.sigma_rel_index (Quotient.exact h)
  contradiction

example : Setoid.sumQuotientEquiv parity parity ∘
    (Setoid.Hom.sumMap shiftTwo shiftTwo).quotientMap =
      Sum.map shiftTwo.quotientMap shiftTwo.quotientMap ∘
        Setoid.sumQuotientEquiv parity parity := Setoid.Hom.quotientMap_sumMap _ _

/-- The native dependent-product quotient map handles an infinite parity sequence. -/
example (q : Quotient (@piSetoid Nat (fun _ => Nat) (fun _ => parity))) (i : Nat) :
    (Setoid.piQuotientEquiv (fun _ : Nat => parity)).symm
        ((Setoid.Hom.piMap (fun _ => shiftTwo)).quotientMap q) i =
      shiftTwo.quotientMap ((Setoid.piQuotientEquiv (fun _ : Nat => parity)).symm q i) :=
  Setoid.Hom.quotientMap_piMap _ _ _

end Tests.ForMathlib.Setoids
