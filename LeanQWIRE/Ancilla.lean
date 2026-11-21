/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Circuit

/-! # ReQWIRE's ancilla contract

Validity compares the two linear maps on every input matrix. Initialization/cleanup theorems are
therefore valid under arbitrary input scaling, not just a particular normalized input state.
-/

@[expose] public section

namespace LeanQWIRE

/-- Ancilla assertions are valid when safe and asserted denotations coincide. -/
def Circuit.ValidAncilla {a b : Wire} (c : Circuit a b) : Prop :=
  c.denote .safe = c.denote .asserted

/-- Assertion-free syntax certifies the full semantic ancilla contract. -/
theorem Circuit.validAncilla_of_assertionFree {a b : Wire} (c : Circuit a b)
    (h : c.AssertionFree) : c.ValidAncilla := by
  unfold ValidAncilla
  induction c with
  | id => rfl
  | relabel => rfl
  | gate g => exact g.denote_eq_of_assertionFree h
  | seq c d ihc ihd =>
    simp only [AssertionFree] at h
    simp only [denote, ihc h.1, ihd h.2]
  | par c d ihc ihd =>
    simp only [AssertionFree] at h
    simp only [denote, ihc h.1, ihd h.2]
  | lift c d ihc ihd =>
    simp only [AssertionFree] at h
    simp only [denote, ihc h.1, ihd h.2]

/-- Validity is compositional under sequential composition. -/
theorem Circuit.ValidAncilla.seq {a b c : Wire} {f : Circuit a b} {g : Circuit b c}
    (hf : f.ValidAncilla) (hg : g.ValidAncilla) : (f.seq g).ValidAncilla := by
  simp only [ValidAncilla] at hf hg ⊢
  simp only [denote, hf, hg]

/-- Validity is compositional under tensor products. -/
theorem Circuit.ValidAncilla.par {a b c d : Wire} {f : Circuit a b} {g : Circuit c d}
    (hf : f.ValidAncilla) (hg : g.ValidAncilla) : (f.par g).ValidAncilla := by
  simp only [ValidAncilla] at hf hg ⊢
  simp only [denote, hf, hg]

/-- Preparing a bit and asserting that same value cancels in both interpretations. -/
theorem init_assert_same (mode : Mode) (b : Bool) :
    (Circuit.seq (.gate (.init b)) (.gate (.assert b))).denote mode = LinearMap.id := by
  cases mode <;> simp [Circuit.denote, Gate.denote]

/-- Matching initialization and cleanup satisfies the ReQWIRE contract. -/
theorem init_assert_valid (b : Bool) :
    (Circuit.seq (.gate (.init b)) (.gate (.assert b))).ValidAncilla := by
  simp [Circuit.ValidAncilla, init_assert_same]

/-- An incorrect assertion removes the whole branch, exposing a false cleanup claim. -/
theorem init_assert_different (b : Bool) :
    (Circuit.seq (.gate (.init b)) (.gate (.assert (!b)))).denote .asserted = 0 := by
  cases b <;> simp [Circuit.denote, Gate.denote]

/-- Uncomputing any unitary restores the entire input matrix. -/
theorem unitary_inverse {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup w.Basis ℂ) (mode : Mode) :
    (Circuit.seq (.gate (.unitary hw U)) (.gate (.unitary hw U⁻¹))).denote mode =
      LinearMap.id := by
  simp only [Circuit.denote, Gate.denote, MatrixMap.conj_comp]
  have h : (U⁻¹).val * U.val = (1 : Matrix w.Basis w.Basis ℂ) := by
    exact congrArg Subtype.val (inv_mul_cancel U)
  rw [h]
  exact MatrixMap.congruence_one_eq_id

/-- Initialize, compute, uncompute, and clear an ancilla while preserving the data block. -/
theorem compute_uncompute_cleanup {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup (Wire.tensor .qubit w).Basis ℂ) (b : Bool) (mode : Mode) :
    (Circuit.seq
      (.par (.gate (.init b)) (.id w))
      (.seq (.seq (.gate (.unitary ⟨trivial, hw⟩ U))
                  (.gate (.unitary ⟨trivial, hw⟩ U⁻¹)))
            (.par (.gate (.assert b)) (.id w)))).denote mode = LinearMap.id := by
  simp only [Circuit.denote, Gate.denote, MatrixMap.conj_comp]
  have h : (U⁻¹).val * U.val = (1 : Matrix (Bool × w.Basis) (Bool × w.Basis) ℂ) := by
    exact congrArg Subtype.val (inv_mul_cancel U)
  rw [h, MatrixMap.congruence_one_eq_id]
  simp only [LinearMap.comp_id]
  rw [← MatrixMap.kron_comp_distrib]
  cases mode <;> simp [MatrixMap.kron_id_id]

end LeanQWIRE
