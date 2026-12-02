/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal
public import VyZX.CoreRules.Structure
public import VyZX.CoreData.Proportional

/-!
# Exact and projective raw ZX categories

Both models retain the existing typed VyZX syntax. Exact equality compares complete
complex matrices, while projective equality permits an arbitrary nonzero complex
factor. Composition executes the left diagram first in both models.
-/

@[expose] public section

namespace ViCAR.ZXModel

open VyZX

/-- Select which existing VyZX relation is used in the raw model. -/
inductive Mode where
  | exact
  | projective

/-- Raw diagrams with a specified scalar policy. Objects count wires. -/
def data (mode : Mode) : CategoryData Nat where
  Hom := ZX
  Rel := match mode with
    | .exact => ZX.Exact
    | .projective => ZX.Proportional
  id := ZX.wires
  comp := ZX.compose

/-- Every exact equation is valid for either scalar policy. -/
theorem rel_of_exact (mode : Mode) {n m : Nat} {a b : ZX n m}
    (h : ZX.Exact a b) : (data mode).Rel a b := by
  cases mode with
  | exact => exact h
  | projective => exact h.proportional

instance categoryLaws (mode : Mode) : CategoryLaws (data mode) where
  equiv n m := by
    cases mode with
    | exact => exact (ZX.exactSetoid n m).iseqv
    | projective => exact (ZX.proportionalSetoid n m).iseqv
  comp_congr := by
    cases mode with
    | exact => exact ZX.Exact.compose
    | projective => exact ZX.Proportional.compose
  id_comp f := rel_of_exact mode (ZX.wires_compose f)
  comp_id f := rel_of_exact mode (ZX.compose_wires f)
  assoc f g h := rel_of_exact mode (ZX.compose_assoc f g h)

/-- The exact model's quotient identifies exactly equal amplitude matrices. -/
abbrev ExactCategory := (data .exact).QuotientCat

/-- The projective quotient identifies precisely nonzero-scalar proportional matrices. -/
abbrev ProjectiveCategory := (data .projective).QuotientCat

@[simp] theorem exact_quotient_eq_iff {n m : Nat} (a b : ZX n m) :
    (data .exact).quotientMap a = (data .exact).quotientMap b ↔ ZX.Exact a b :=
  (data .exact).quotientMap_eq_iff a b

@[simp] theorem projective_quotient_eq_iff {n m : Nat} (a b : ZX n m) :
    (data .projective).quotientMap a = (data .projective).quotientMap b ↔
      ZX.Proportional a b :=
  (data .projective).quotientMap_eq_iff a b

/-- Forgetting exact scalar information defines a raw functor. -/
def toProjective : RawFunctor (data .exact) (data .projective) where
  obj := id
  map := id
  map_rel := ZX.Exact.proportional
  map_id n := ZX.Proportional.refl (ZX.wires n)
  map_comp f g := ZX.Proportional.refl (f.compose g)

/-- Adjoint preserves the selected semantic relation. -/
theorem dagger_congr (mode : Mode) {n m : Nat} {a b : ZX n m}
    (h : (data mode).Rel a b) : (data mode).Rel a.adjoint b.adjoint := by
  cases mode with
  | exact => exact ZX.Exact.adjoint h
  | projective => exact ZX.Proportional.adjoint h

/-- Identity wire bundles are self-adjoint in their exact semantics. -/
theorem dagger_id (mode : Mode) (n : Nat) :
    (data mode).Rel (ZX.wires n).adjoint (ZX.wires n) := by
  apply rel_of_exact mode
  change _ = _
  simp only [ZX.denote_adjoint, ZX.denote_wires, Matrix.conjTranspose_one]

/-- Adjoint reverses left-first sequential composition already at the syntax level. -/
theorem dagger_comp {n m k : Nat} (a : ZX n m) (b : ZX m k) :
    (a.compose b).adjoint = b.adjoint.compose a.adjoint := rfl

/-- Adjoint preserves the order of parallel blocks already at the syntax level. -/
theorem dagger_stack {n m p q : Nat} (a : ZX n m) (b : ZX p q) :
    (a.stack b).adjoint = a.adjoint.stack b.adjoint := rfl

/-- Adjoint is an involution on the original diagrams, before quotienting. -/
theorem dagger_involutive {n m : Nat} (a : ZX n m) : a.adjoint.adjoint = a :=
  ZX.adjoint_adjoint a

end ViCAR.ZXModel
