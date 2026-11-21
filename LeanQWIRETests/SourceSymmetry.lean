/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Symmetric

/-! # Regression for the control restriction in source symmetry

An unchanged source can be flipped by conjugation if the conjugating CNOT reads a target that the
middle operation changes. This is a counterexample to the unrestricted source-noop lemma in the
pinned Coq `Symmetric.v`, not a theorem imported from that lemma.
-/

@[expose] public section

namespace LeanQWIRETests.SourceSymmetry
open LeanQWIRE

/-- CNOT whose control is the target register and whose target is the source register. -/
def feedback : Equiv.Perm (Bool × Bool) where
  toFun p := (p.1 ^^ p.2, p.2)
  invFun p := (p.1 ^^ p.2, p.2)
  left_inv := by rintro ⟨s, t⟩; cases s <;> cases t <;> rfl
  right_inv := by rintro ⟨s, t⟩; cases s <;> cases t <;> rfl

def flipTarget : Equiv.Perm (Bool × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨s, t⟩; cases t <;> rfl
  right_inv := by rintro ⟨s, t⟩; cases t <;> rfl

theorem middle_preserves_source : Reversible.SourcePreserving flipTarget := by
  intro s t; rfl

theorem feedback_is_involution : feedback.symm = feedback := rfl

/-- The unrestricted conjugation rule would incorrectly certify a source flip. -/
theorem unrestricted_conjugation_changes_source :
    ¬ Reversible.SourcePreserving ((feedback.trans flipTarget).trans feedback) := by
  intro h
  have bad := h false false
  exact Bool.noConfusion bad

/-- Prepare a source, apply the problematic conjugation, and assert the source unchanged. -/
def badCleanup : Circuit (.tensor .unit .qubit) (.tensor .unit .qubit) :=
  .seq (.par (.gate (.init false)) (.id .qubit))
    (.seq (.gate (.permute ⟨trivial, trivial⟩ feedback))
      (.seq (.gate (.permute ⟨trivial, trivial⟩ flipTarget))
        (.seq (.gate (.permute ⟨trivial, trivial⟩ feedback))
          (.par (.gate (.assert false)) (.id .qubit)))))

theorem badCleanup_safe : badCleanup.denote .safe (1 : Matrix (Unit × Bool) (Unit × Bool) ℂ)
    ((), false) ((), false) = 1 := by
  simp [badCleanup, Circuit.denote, Gate.denote, LinearMap.comp_apply,
    MatrixMap.traceToUnit_kron_id_apply, MatrixMap.submatrix,
    MatrixMap.prepareBasis_kron_id_apply, feedback, flipTarget]

theorem badCleanup_asserted : badCleanup.denote .asserted
    (1 : Matrix (Unit × Bool) (Unit × Bool) ℂ) ((), false) ((), false) = 0 := by
  simp only [badCleanup, Circuit.denote, Gate.denote, MatrixMap.submatrix_kron_id]
  simp [LinearMap.comp_apply, MatrixMap.submatrix,
    MatrixMap.prepareBasis_kron_id_apply, feedback, flipTarget]

theorem badCleanup_invalid : ¬ badCleanup.ValidAncilla := by
  intro h
  have h' := congrArg
    (fun f : MatrixMap (Unit × Bool) (Unit × Bool) ℂ => f 1 ((), false) ((), false)) h
  exact one_ne_zero (badCleanup_safe.symm.trans (h'.trans badCleanup_asserted))

end LeanQWIRETests.SourceSymmetry
