/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Ancilla
public import ForPhyslib.QuantumInfo.Channels.SourcePreservation

/-! # Source symmetry with an explicit control restriction

Source-preserving reversible circuits may modify targets, but cannot let a changed target control
an unmatched update to a source. Conjugation is sound when the conjugating permutation acts on
sources independently of targets. This condition is essential for the source-noop assertion.
-/

@[expose] public section

namespace LeanQWIRE

namespace Reversible

variable {S T : Type*}

/-- A reversible operation leaves the source register unchanged. -/
def SourcePreserving (e : Equiv.Perm (S × T)) : Prop :=
  ∀ s t, (e (s, t)).1 = s

/-- The source action is independent of the target state. -/
def SourceAction (e : Equiv.Perm (S × T)) (a : Equiv.Perm S) : Prop :=
  ∀ s t, (e (s, t)).1 = a s

theorem SourcePreserving.refl : SourcePreserving (Equiv.refl (S × T)) := by
  intro s t; rfl

theorem SourcePreserving.trans {e f : Equiv.Perm (S × T)}
    (he : SourcePreserving e) (hf : SourcePreserving f) : SourcePreserving (e.trans f) := by
  intro s t
  exact (hf _ _).trans (he s t)

theorem SourcePreserving.symm {e : Equiv.Perm (S × T)} (he : SourcePreserving e) :
    SourcePreserving e.symm := by
  intro s t
  have h := he (e.symm (s, t)).1 (e.symm (s, t)).2
  simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h.symm

theorem SourceAction.symm {e : Equiv.Perm (S × T)} {a : Equiv.Perm S}
    (he : SourceAction e a) : SourceAction e.symm a.symm := by
  intro s t
  have h := he (e.symm (s, t)).1 (e.symm (s, t)).2
  have h' : s = a (e.symm (s, t)).1 := by
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h
  exact (a.symm_apply_eq.mpr h').symm

/-- A target-independent source action can be computed, used, and uncomputed safely. -/
theorem SourcePreserving.conjugate {e f : Equiv.Perm (S × T)} {a : Equiv.Perm S}
    (he : SourceAction e a) (hf : SourcePreserving f) :
    SourcePreserving ((e.trans f).trans e.symm) := by
  intro s t
  change (e.symm (f (e (s, t)))).1 = s
  rw [he.symm _ _, hf _ _, he s t, Equiv.symm_apply_apply]

/-- Constructive symmetry certificates with the necessary restriction on source controls. -/
inductive SourceSymmetric : Equiv.Perm (S × T) → Prop where
  | id : SourceSymmetric (Equiv.refl _)
  | target (e) (h : SourcePreserving e) : SourceSymmetric e
  | seq {e f} : SourceSymmetric e → SourceSymmetric f → SourceSymmetric (e.trans f)
  | conjugate (e) (a) (h : SourceAction e a) {f} : SourceSymmetric f →
      SourceSymmetric ((e.trans f).trans e.symm)

theorem SourceSymmetric.sourcePreserving {e : Equiv.Perm (S × T)}
    (h : SourceSymmetric e) : SourcePreserving e := by
  induction h with
  | id => exact SourcePreserving.refl
  | target _ h => exact h
  | seq _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | conjugate _ _ h _ ih => exact ih.conjugate h

/-- Reversal preserves the source contract. -/
theorem SourceSymmetric.reverse {e : Equiv.Perm (S × T)} (h : SourceSymmetric e) :
    SourceSymmetric e.symm := .target _ h.sourcePreserving.symm

end Reversible

/-- Every finite reversible basis permutation has a checked inverse in the circuit language. -/
theorem permutation_inverse {w : Wire} (hw : w.IsQuantum) (e : Equiv.Perm w.Basis)
    (mode : Mode) :
    (Circuit.seq (.gate (.permute hw e)) (.gate (.permute hw e.symm))).denote mode =
      LinearMap.id := by
  ext ρ i j
  simp [Circuit.denote, Gate.denote, MatrixMap.submatrix]

set_option maxRecDepth 4096 in
/-- A source-preserving reversible circuit can clean up a prepared source qubit. -/
theorem source_preserving_cleanup {w : Wire} (hw : w.IsQuantum)
    (e : Equiv.Perm (Bool × w.Basis)) (he : Reversible.SourcePreserving e) (b : Bool) :
    (Circuit.seq (.par (.gate (.init b)) (.id w))
      (.seq (.gate (.permute ⟨trivial, hw⟩ e))
        (.par (.gate (.assert b)) (.id w)))).ValidAncilla := by
  simpa only [Circuit.ValidAncilla, Circuit.denote, Gate.denote, LinearMap.comp_assoc] using
    MatrixMap.discard_eq_select_of_source_preserving e he b

end LeanQWIRE
