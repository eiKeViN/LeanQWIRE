/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Theory.Interpretation
import Mathlib.Data.ZMod.Defs

/-!
# Generated theory consumers

These clients distinguish the source's scalar-congruence relation from syntax equality,
exercise arbitrary selected carriers, and instantiate abstract consequences in concrete
models. Raw multiplicities are deliberately not normalized away.
-/

noncomputable section

namespace TensorLean.Tests.Theory

open TensorLean TensorLean.Theory

private def selected : Domain ℕ := ⟨[0, 2]⟩
private def duplicate : Domain ℕ := ⟨[0, 0]⟩
private def empty : Domain ℕ := ⟨[]⟩

private def scalar (g : Bool) : AProp Bool 0 0 := .generator g 0 0
private def presentation : List (Rule Bool) := [⟨0, 0, scalar false, .identity 0⟩]
private def allLabels : Setoid Bool := ⟨fun _ _ => True,
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
private def sig : Signature Bool := .ofList allLabels presentation

/-- The entire natural-number carrier is not required to be selected. -/
example : selected.WellFormed ∧ ¬ selected.Supported 1 := by
  simp [selected, Domain.WellFormed, Domain.Supported]

/-- No concrete matrix entries are chosen to use a declared equation. -/
private theorem scalar_rule (d : Domain ℕ) : Equivalent d sig (scalar false) (.identity 0) := by
  apply rules_hold
  simp [sig, Signature.ofList, rulesOfList, presentation]

/-- The generator equivalence really identifies different labels. -/
example : (false : Bool) ≠ true ∧ sig.labels.r false true := by
  exact ⟨by decide, trivial⟩

private theorem scalar_true_rule (d : Domain ℕ) :
    Equivalent d sig (scalar true) (.identity 0) :=
  (labels_hold d sig (g := true) (h := false) trivial 0 0).trans (scalar_rule d)

/-- Abstract rule consequences compose and tensor before instantiation. -/
example : Equivalent selected sig
    (.compose (.stack (scalar false) (scalar true)) (scalar true))
    (.compose (.stack (.identity 0) (.identity 0)) (.identity 0)) :=
  ((scalar_rule selected).stack (scalar_true_rule selected)).compose (scalar_true_rule selected)

private def oneModel (d : Domain ℕ) : Model d sig ℕ :=
  Model.ofList d allLabels presentation (fun _ _ _ => 1)
    (fun _ _ _ _ _ _ _ => rfl) (by
      intro rule hr
      simp only [presentation, List.mem_singleton] at hr
      subst rule
      intro v w _ _
      simp [scalar, AProp.eval, Tensor.identity, Subsingleton.elim v w])

/-- Sound instantiation applies to an abstract derived equation. -/
example : AProp.SemanticEq selected (oneModel selected).interpretation
    (.stack (scalar true) (scalar false)) (.stack (.identity 0) (.identity 0)) :=
  (oneModel selected).sound ((scalar_true_rule selected).stack (scalar_rule selected))

/-- The constructed quotient satisfies the declared rule itself. -/
example : AProp.SemanticEq selected (initialModel selected sig).interpretation
    (scalar false) (.identity 0) :=
  (initialModel selected sig).rules_valid _ _ (by
    simp [sig, Signature.ofList, rulesOfList, presentation])

/-- The generated relation is strictly coarser than literal polynomial equality. -/
example : symbolicInterpretation (A := ℕ) false [] [] ≠ (1 : Polynomial Bool ℕ) := by
  intro h
  have he := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℕ)
    (fun _ : Application Bool ℕ => 0)) h
  simp [symbolicInterpretation] at he

/-- The same rule remains valid for raw repeated selected enumerations. -/
example : Equivalent duplicate sig (scalar false) (.identity 0) := scalar_rule duplicate

private def freeSig : Signature Bool := ⟨(⊥ : Setoid Bool), fun _ _ => False⟩

private def zeroModel (d : Domain ℕ) : Model d freeSig ℕ where
  interpretation := fun _ _ _ => 0
  labels_valid := fun _ _ _ _ _ _ _ => rfl
  rules_valid := fun _ _ h => h.elim

/-- One concrete valuation can refute an alleged abstract equality, even on an empty
selected domain: the zero-arity boundary still has its one empty assignment. -/
example (d : Domain ℕ) : ¬ Equivalent d freeSig (scalar false) (.identity 0) := by
  intro h
  have he := (zeroModel d).sound h Fin.elim0 Fin.elim0
    ((d.supported_power _ _).mpr (fun i => Fin.elim0 i))
    ((d.supported_power _ _).mpr (fun i => Fin.elim0 i))
  simp [zeroModel, scalar, AProp.eval, Tensor.identity] at he

/-- Positive boundaries over empty support make the source entry relation vacuous. -/
example (t s : AProp Bool 1 1) : Equivalent empty freeSig t s := by
  intro v w hv _
  have impossible := (empty.supported_power 1 v).mp hv 0
  simp [empty, Domain.Supported] at impossible

/-- Raw duplicate contraction produces 2, whereas one identity entry is 1. Abstract scalar
congruence must not silently add the well-formed-domain identity law. -/
example : ¬ Equivalent duplicate freeSig
    (.compose (.identity 1) (.identity 1)) (.identity 1) := by
  intro h
  have supported : (duplicate.power 1).Supported (fun _ => 0) :=
    (duplicate.supported_power 1 _).mpr (fun _ => by simp [duplicate, Domain.Supported])
  have he := (zeroModel duplicate).sound h (fun _ => 0) (fun _ => 0) supported supported
  have hl : AProp.eval duplicate (zeroModel duplicate).interpretation
      (.compose (.identity 1) (.identity 1)) (fun _ => 0) (fun _ => 0) = 2 := by
    decide
  have hr : AProp.eval duplicate (zeroModel duplicate).interpretation
      (.identity 1) (fun _ => 0) (fun _ => 0) = 1 := by
    decide
  rw [hl, hr] at he
  contradiction

private def gate : AProp Bool 1 1 := .generator false 1 1
private def pair : AProp Bool 1 1 := .compose gate gate
private def involution : Signature Bool :=
  .ofList ((⊥ : Setoid Bool)) [⟨1, 1, pair, .identity 1⟩]

private def replaced : AProp.RewriteResult pair pair (.identity 1) :=
  (AProp.rewrite pair pair (.identity 1)).get (by decide +kernel)

/-- A checked graph rewrite consumes a rule of the abstract generated theory, rather than
requiring a separately assumed equality of concrete matrix entries. -/
example : Equivalent selected involution pair replaced.term :=
  Equivalent.rewrite (by simp [selected, Domain.WellFormed]) replaced (rules_hold selected involution (by
    simp [involution, Signature.ofList, rulesOfList]))

/-- Quotient evaluation agrees with the concrete valuation on arbitrary scalar expressions. -/
example (p : Polynomial Bool ℕ) :
    (oneModel selected).lift ((scalarCongruence selected sig).mk' p) =
      (oneModel selected).evaluate p := Model.lift_mk _ _

private def coefficientParity : RingCon ℕ := RingCon.ker (Nat.castRingHom (ZMod 2))
private def labelSig : Signature Bool := ⟨allLabels, fun _ _ => False⟩

private def parityModel : Model selected labelSig coefficientParity.Quotient :=
  Model.ofCongruence selected labelSig coefficientParity
    (fun g _ _ => if g then 3 else 1)
    (by
      intro g h _ xs ys _ _
      cases g <;> cases h <;>
        change (_ : ZMod 2) = _ <;> decide)
    (fun _ _ h => h.elim)

/-- A concrete scalar relation need not be equality of representatives: different entries
instantiate the abstract generator equivalence through their native congruence classes. -/
example : (3 : ℕ) ≠ 1 ∧ AProp.SemanticEq selected parityModel.interpretation
    (scalar true) (scalar false) :=
  ⟨by decide, parityModel.sound (labels_hold selected labelSig trivial 0 0)⟩

end TensorLean.Tests.Theory
