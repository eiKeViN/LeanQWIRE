/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Wiesner
public import SQIR.NondeterministicSemantics

/-! # Wiesner's measured protocol and its complete classical output distribution -/
@[expose] public section
namespace SQIR.Examples.Wiesner
set_option backward.isDefEq.respectTransparency false

/-- Observe all requested positions, retaining the source's nondestructive measurements. -/
def observeList {n : Nat} : List (Fin n) → Program n
  | [] => .skip
  | q :: qs => (Program.observe q).seq (observeList qs)

private theorem observeList_entry {n : Nat} (qs : List (Fin n))
    (ρ : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    (observeList qs).denote ρ x y = if ∀ q ∈ qs, x q = y q then ρ x y else 0 := by
  induction qs generalizing ρ with
  | nil => simp [observeList]
  | cons q qs ih =>
    simp only [observeList, Program.denote_seq, LinearMap.comp_apply, Program.denote_observe,
      ih, Measurement.measure_apply, List.mem_cons, forall_eq_or_imp]
    by_cases hq : x q = y q <;> by_cases hr : ∀ r ∈ qs, x r = y r <;>
      simp [hq,hr]

/-- The actual encoding, reading-basis change and final measurements. -/
noncomputable def measured (n : Nat) (d a b : Register n) : Program n :=
  (Program.unitary (circuit n d a b)).seq (observeList (List.finRange n))

/-- The measured circuit has the complete intended classical outcome distribution. -/
theorem measured_output (n : Nat) (d a b : Register n) :
    (measured n d a b).denote (Program.pureDensity (Pi.single (fun _ => false) 1)) =
      Matrix.diagonal (fun x => (Complex.normSq (output d a b x) : ℂ)) := by
  simp only [measured, Program.denote_seq, LinearMap.comp_apply, Program.denote_unitary,
    UnitaryProgram.channel, Program.conj_pureDensity, correct]
  ext x y
  rw [observeList_entry]
  have he : (∀ q ∈ List.finRange n, x q = y q) ↔ x = y := by
    simp [funext_iff]
  simp only [he]
  by_cases h : x = y
  · subst y
    simp [Program.pureDensity, Matrix.vecMulVec, Complex.mul_conj]
  · simp [h]

/-- The source probability law is realized by the actual measured command's diagonal entry. -/
theorem measured_probability (n : Nat) (d a b : Register n) :
    (measured n d a b).denote (Program.pureDensity (Pi.single (fun _ => false) 1)) d d =
      (((1/2 : ℝ)^mismatchCount a b) : ℂ) := by
  rw [measured_output]
  simp only [Matrix.diagonal_apply_eq]
  have hc := correct_probability n d a b
  rw [correct] at hc
  simpa only [Complex.ofReal_pow] using congrArg Complex.ofReal hc

end SQIR.Examples.Wiesner
