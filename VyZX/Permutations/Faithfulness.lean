/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Extraction
public import VyZX.CoreData.Proportional

/-! # Faithfulness and scalar rigidity of wire permutation matrices

Every wire map fixes the all-zero basis assignment. Its unit coefficient forces
the factor of any proportionality to be one, including at register width zero.
Single-coordinate Boolean assignments then distinguish every pair of wire maps.
-/

@[expose] public section
namespace VyZX
open SQIR

/-- The all-zero computational basis assignment is fixed with exact coefficient one. -/
@[simp] theorem wirePermutationMatrix_zeroBasis {n : Nat} (e : Equiv.Perm (Fin n)) :
    wirePermutationMatrix e (fun _ => false) (fun _ => false) = 1 := by
  simp [wirePermutationMatrix_apply]

/-- Full matrix semantics distinguishes all forward wire permutations. -/
theorem wirePermutationMatrix_injective (n : Nat) :
    Function.Injective (wirePermutationMatrix : Equiv.Perm (Fin n) → Operator n n) := by
  intro e f h
  have pullback (x : Register n) : (fun q => x (e q)) = (fun q => x (f q)) := by
    have hm := congrArg (fun M : Operator n n => M x (fun q => x (e q))) h
    simp only [wirePermutationMatrix_apply, ite_true] at hm
    split_ifs at hm with hf
    · exact hf.symm
    · exact (zero_ne_one (hm.symm)).elim
  apply Equiv.ext
  intro q
  have hq := congrFun (pullback (fun j => decide (j = e q))) q
  have hf : f q = e q := of_decide_eq_true (by simpa only [decide_true] using hq.symm)
  exact hf.symm

/-- No nontrivial scalar can identify two wire permutation matrices. -/
theorem wirePermutationMatrix_scalar_rigid {n : Nat} (e f : Equiv.Perm (Fin n))
    (c : ℂ) (h : wirePermutationMatrix e = c • wirePermutationMatrix f) : c = 1 ∧ e = f := by
  have hc := congrArg (fun M : Operator n n => M (fun _ => false) (fun _ => false)) h
  simp only [wirePermutationMatrix_zeroBasis, Matrix.smul_apply, smul_eq_mul, mul_one] at hc
  have hc' : c = 1 := hc.symm
  refine ⟨hc', wirePermutationMatrix_injective n ?_⟩
  simpa only [hc', one_smul] using h

/-- The structural extractor completely characterizes exact matrix equality. -/
theorem PermutationDiagram.exact_iff_permutation_eq {n : Nat} {d e : ZX n n}
    (p : PermutationDiagram d) (q : PermutationDiagram e) :
    ZX.Exact d e ↔ p.permutation = q.permutation := by
  change d.denote = e.denote ↔ _
  rw [p.denote, q.denote]
  exact ⟨fun h => wirePermutationMatrix_injective n h, congrArg wirePermutationMatrix⟩

/-- Proportional structural wire maps have factor exactly one and equal extraction. -/
theorem PermutationDiagram.proportionalBy_iff {n : Nat} {d e : ZX n n}
    (p : PermutationDiagram d) (q : PermutationDiagram e) (c : ℂ) :
    ZX.ProportionalBy c d e ↔ c = 1 ∧ p.permutation = q.permutation := by
  constructor
  · rintro ⟨h, _⟩
    rw [p.denote, q.denote] at h
    exact wirePermutationMatrix_scalar_rigid _ _ _ h
  · rintro ⟨rfl, h⟩
    exact (ZX.exact_iff_by_one d e).mp ((p.exact_iff_permutation_eq q).mpr h)

/-- Scalar quotienting identifies no additional structural wire maps. -/
theorem PermutationDiagram.proportional_iff {n : Nat} {d e : ZX n n}
    (p : PermutationDiagram d) (q : PermutationDiagram e) :
    ZX.Proportional d e ↔ p.permutation = q.permutation := by
  constructor
  · rintro ⟨c, h⟩
    exact ((p.proportionalBy_iff q c).mp h).2
  · intro h
    exact ((p.exact_iff_permutation_eq q).mpr h).proportional

end VyZX
