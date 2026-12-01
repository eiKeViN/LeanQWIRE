/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Setoids.PathLimits

/-!
# Directed generators and their colimit equivalence closure

A lawless one-object index acts by natural-number shifts on discrete naturals.
The successor loop leaves no compatible limit points. The colimit's directed
one-step relation has no edge from `2` to `1`, while its equivalence closure does
relate these representatives. Both constructions retain their native free-path
universal properties and their interpretation as ordinary quotient types.
-/

@[expose] public section

namespace Tests.ViCAR.RawInterpretation.Closure

open CategoryTheory CategoryTheory.Limits _root_.ViCAR _root_.ViCAR.Setoids

/-- Source arrows compose additively, but the specified relation is not reflexive. -/
abbrev shiftIndex : CategoryData Unit where
  Hom _ _ := Nat
  Rel _ _ := False
  id _ := 0
  comp := Nat.add

theorem shiftIndex_has_no_laws : ¬ CategoryLaws shiftIndex := by
  intro h
  exact (h.equiv () ()).refl 0

/-- The source is lawless, while its target action remains nontrivial after quotienting. -/
abbrev shiftDiagram : RawFunctor shiftIndex data where
  obj _ := discrete Nat
  map (n : Nat) := ⟨fun (x : Nat) => x + n, fun h => congrArg (· + n) h⟩
  map_rel h := False.elim h
  map_id _ _ := Nat.add_zero _
  map_comp _ _ _ := (Nat.add_assoc _ _ _).symm

/-- Compatibility with the successor generator would require a fixed natural number. -/
theorem limit_isEmpty : IsEmpty (rawLimitObj shiftDiagram) := ⟨fun x => by
  have h := x.property () () 1
  change (show Nat from x.val ()) + 1 = (show Nat from x.val ()) at h
  omega⟩

/-- Natural-number shifts cannot produce this reverse one-step transport. -/
theorem no_reverse_step :
    ¬ RawColimitStep shiftDiagram ⟨(), (2 : Nat)⟩ ⟨(), (1 : Nat)⟩ := by
  intro h
  obtain ⟨n, hn⟩ := (rawColimitStep_iff shiftDiagram _ _).1 h
  change 2 + n = 1 at hn
  have hh := Nat.le_add_right 2 (show Nat from n)
  rw [hn] at hh
  exact Nat.not_succ_le_self 1 hh

/-- Symmetric closure introduces the reverse of the successor transport. -/
theorem reverse_equivalence :
    Rel (rawColimitObj shiftDiagram) ⟨(), (2 : Nat)⟩ ⟨(), (1 : Nat)⟩ := by
  apply Relation.EqvGen.symm
  apply Relation.EqvGen.rel
  exact RawColimitStep.edge (F := shiftDiagram) (1 : Nat) (1 : Nat) (2 : Nat) rfl

/-- Every natural number belongs to the colimit class of zero. -/
theorem zero_equivalent (n : Nat) :
    Rel (rawColimitObj shiftDiagram) ⟨(), (0 : Nat)⟩ ⟨(), n⟩ := by
  apply Relation.EqvGen.rel
  exact RawColimitStep.edge (F := shiftDiagram) n (0 : Nat) n (Nat.zero_add n)

noncomputable example : IsLimit (rawLimitCone shiftDiagram).toPaths :=
  rawLimitPathIsLimit shiftDiagram

noncomputable example : IsColimit (rawColimitCocone shiftDiagram).toPaths :=
  rawColimitPathIsColimit shiftDiagram

/-- Representative choices disappear for arbitrary native cone legs. -/
example (c : Limits.Cone shiftDiagram.toPaths) : (RawCone.ofPaths c).toPaths = c := by simp

example (c : Limits.Cocone shiftDiagram.toPaths) : (RawCocone.ofPaths c).toPaths = c := by simp

/-- The empty compatible-family construction also has the ordinary Type limit property. -/
noncomputable example :
    IsLimit (quotientFunctor.mapCone (rawLimitCone shiftDiagram).toPaths) :=
  rawLimitTypeIsLimit shiftDiagram

noncomputable example :
    IsColimit (quotientFunctor.mapCocone (rawColimitCocone shiftDiagram).toPaths) :=
  rawColimitTypeIsColimit shiftDiagram

end Tests.ViCAR.RawInterpretation.Closure
