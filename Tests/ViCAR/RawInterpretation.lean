/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Functor.Native
public import ViCAR.Models.Setoids.PathLimits

/-!
# Interpretation boundaries for exact quotients and lawless diagrams

A raw indexing algebra with natural-number loops provably fails the category
laws. Its interpretation acts by even shifts on parity representatives, so raw
arrows and cone legs remain distinguishable while their quotient semantics agree.
The native free-path limit and colimit properties consume arbitrary native cones
and cocones, and transfer through the quotient interpretation into ordinary types.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ViCAR ViCAR.Setoids

namespace Tests.ViCAR.RawInterpretation

section ExactQuotient

universe u v u' v'
variable {K : Type u} {D : CategoryData.{u,v} K} [CategoryLaws D]
  {C : Type u'} [Category.{v'} C]

example (F : RawFunctor D (CategoryData.ofCategory C)) :
    RawFunctor.quotientUniversalEquiv.symm (RawFunctor.quotientUniversalEquiv F) = F :=
  RawFunctor.quotientRestrict_lift F

example (G : D.QuotientCat ⥤ C) :
    RawFunctor.quotientUniversalEquiv (RawFunctor.quotientUniversalEquiv.symm G) = G :=
  RawFunctor.quotientLift_restrict G

example (F : RawFunctor D (CategoryData.ofCategory C)) {i j : K} (f : D.Hom i j) :
    F.quotientLift.map (D.quotientMap f) = F.map f := RawFunctor.quotientLift_map F f

example (F : RawFunctor D (CategoryData.ofCategory C)) (G : D.QuotientCat ⥤ C)
    (h : RawFunctor.quotientRestrict G = F) : G = F.quotientLift :=
  RawFunctor.quotientLift_unique F G h

example {F G : RawFunctor D (CategoryData.ofCategory C)} (α : RawNatTrans F G) :
    RawNatTrans.quotientUniversalEquiv.symm (RawNatTrans.quotientUniversalEquiv α) = α :=
  RawNatTrans.quotientUniversalEquiv.left_inv α

example {F G : RawFunctor D (CategoryData.ofCategory C)} (α : RawNatIso F G) :
    RawNatIso.quotientUniversalEquiv.symm (RawNatIso.quotientUniversalEquiv α) = α :=
  RawNatIso.quotientUniversalEquiv.left_inv α

end ExactQuotient

/-- Every natural number is a loop, and the given composition has no left identity. -/
abbrev lawless : CategoryData Unit where
  Hom _ _ := Nat
  Rel f g := f = g
  id _ := 0
  comp f g := f + g + 1

theorem lawless_no_laws : ¬ CategoryLaws lawless := by
  intro h
  have impossible := h.id_comp (A := ()) (B := ()) (0 : Nat)
  change (1 : Nat) = 0 at impossible
  exact Nat.one_ne_zero impossible

/-- Unequal natural-number representatives can have the same parity semantics. -/
abbrev parity : Obj := ⟨Nat, Setoid.ker (fun n : Nat => n % 2)⟩

def evenShift (k : Nat) : Map parity parity where
  toFun n := n + 2 * k
  respects := by
    intro a b h
    change a % 2 = b % 2 at h
    change (a + 2 * k) % 2 = (b + 2 * k) % 2
    simpa [Nat.add_mod, Nat.mul_mod] using h

theorem evenShift_rel (k l : Nat) : Map.Rel (evenShift k) (evenShift l) := by
  intro n
  change (n + 2 * k) % 2 = (n + 2 * l) % 2
  simp [Nat.add_mod]

example : evenShift 0 ≠ evenShift 1 := by
  intro h
  have := congrArg (fun f : Map parity parity => f 0) h
  change (0 : Nat) = 2 at this
  omega

example : map (evenShift 0) = map (evenShift 1) :=
  (map_eq_iff _ _).2 (evenShift_rel 0 1)

/-- The source is lawless, while target parity makes all functor laws valid. -/
abbrev diagram : RawFunctor lawless data where
  obj _ := parity
  map n := evenShift n
  map_rel h := by cases h; exact Map.Rel.refl _
  map_id _ := by
    intro n
    change (n + 2 * 0) % 2 = n % 2
    simp
  map_comp f g := by
    intro n
    change (n + 2 * (f + g + 1)) % 2 = (n + 2 * f + 2 * g) % 2
    simp [Nat.add_mod]

def vertex : RawCarrier lawless := ⟨()⟩

/-- The free source has a genuine two-generator cycle. -/
def cycle : (Paths.of (RawCarrier lawless)).obj vertex ⟶
    (Paths.of (RawCarrier lawless)).obj vertex :=
  (Paths.of (RawCarrier lawless)).map (X := vertex) (Y := vertex) (1 : Nat) ≫
    (Paths.of (RawCarrier lawless)).map (X := vertex) (Y := vertex) (2 : Nat)

example : diagram.toPaths.map cycle = map (Map.comp (evenShift 1) (evenShift 2)) := by
  rw [cycle, Functor.map_comp]
  simp only [Paths.of_map]
  rfl

def cone (k : Nat) : RawCone diagram parity where
  leg _ := evenShift k
  comm f := by
    intro n
    change (n + 2 * k + 2 * f) % 2 = (n + 2 * k) % 2
    simp [Nat.add_mod]

def cocone (k : Nat) : RawCocone diagram parity where
  leg _ := evenShift k
  comm f := by
    intro n
    change (n + 2 * f + 2 * k) % 2 = (n + 2 * k) % 2
    simp [Nat.add_mod]

/-- Generator cone compatibility extends to the nontrivial cycle. -/
example : map ((cone 1).leg ()) ≫ diagram.toPaths.map cycle = map ((cone 1).leg ()) :=
  (rawCone_compatible_iff diagram (cone 1).leg).1 (fun _ _ f => (cone 1).comm f)
    vertex vertex cycle

example : diagram.toPaths.map cycle ≫ map ((cocone 1).leg ()) =
    map ((cocone 1).leg ()) :=
  (rawCocone_compatible_iff diagram (cocone 1).leg).1 (fun _ _ f => (cocone 1).comm f)
    vertex vertex cycle

/-- The exact cone quotient equates pointwise related, unequal representative legs. -/
example : (RawCone.quotientEquiv diagram parity) (Quotient.mk _ (cone 0)) =
    (RawCone.quotientEquiv diagram parity) (Quotient.mk _ (cone 1)) := by
  apply congrArg (RawCone.quotientEquiv diagram parity)
  apply Quotient.sound
  intro j
  exact evenShift_rel 0 1

example : (RawCocone.quotientEquiv diagram parity) (Quotient.mk _ (cocone 0)) =
    (RawCocone.quotientEquiv diagram parity) (Quotient.mk _ (cocone 1)) := by
  apply congrArg (RawCocone.quotientEquiv diagram parity)
  apply Quotient.sound
  intro j
  exact evenShift_rel 0 1

/-- Arbitrary native cones are consumed by the representative compatible-family limit. -/
example (c : Limits.Cone diagram.toPaths) (j : Paths (RawCarrier lawless)) :
    (rawLimitPathIsLimit diagram).lift c ≫ (rawLimitCone diagram).toPaths.π.app j =
      c.π.app j := (rawLimitPathIsLimit diagram).fac c j

example (c : Limits.Cocone diagram.toPaths) (j : Paths (RawCarrier lawless)) :
    (rawColimitCocone diagram).toPaths.ι.app j ≫ (rawColimitPathIsColimit diagram).desc c =
      c.ι.app j := (rawColimitPathIsColimit diagram).fac c j

/-- Choosing representatives of native legs does not change the cone. -/
example (c : Limits.Cone diagram.toPaths) : (RawCone.ofPaths c).toPaths = c := by simp

example (c : Limits.Cocone diagram.toPaths) : (RawCocone.ofPaths c).toPaths = c := by simp

/-- The same lawless-index constructions have ordinary quotient-type universal properties. -/
example : IsLimit (quotientFunctor.mapCone (rawLimitCone diagram).toPaths) :=
  rawLimitTypeIsLimit diagram

example : IsColimit (quotientFunctor.mapCocone (rawColimitCocone diagram).toPaths) :=
  rawColimitTypeIsColimit diagram

/-- Native limit factorization computes the original parity class after interpretation. -/
example (q : quotientType parity) :
    ((rawLimitTypeIsLimit diagram).lift (quotientFunctor.mapCone (cone 1).toPaths) ≫
      (quotientFunctor.mapCone (rawLimitCone diagram).toPaths).π.app
        ((Paths.of (RawCarrier lawless)).obj vertex)) q = q := by
  rw [(rawLimitTypeIsLimit diagram).fac]
  refine Quotient.inductionOn q (fun n => ?_)
  apply Quotient.sound
  change (n + 2 * 1) % 2 = n % 2
  simp

/-- The native colimit descends the supplied cocone and preserves parity semantics. -/
example (q : quotientType parity) :
    ((quotientFunctor.mapCocone (rawColimitCocone diagram).toPaths).ι.app
        ((Paths.of (RawCarrier lawless)).obj vertex) ≫
      (rawColimitTypeIsColimit diagram).desc
        (quotientFunctor.mapCocone (cocone 1).toPaths)) q = q := by
  rw [(rawColimitTypeIsColimit diagram).fac]
  refine Quotient.inductionOn q (fun n => ?_)
  apply Quotient.sound
  change (n + 2 * 1) % 2 = n % 2
  simp

end Tests.ViCAR.RawInterpretation
