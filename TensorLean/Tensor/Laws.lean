/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Basic

/-!
# Structural tensor laws

These results preserve ordered boundary and scalar information. No-duplicates premises appear
only at delta elimination; congruence and raw contraction do not need them.
-/

@[expose] public section

namespace TensorLean.Tensor

variable {A R : Type*} {n m p q k : ℕ}

/-- The delta tensor is symmetric in its two boundary assignments. -/
theorem identity_symm [DecidableEq A] [Zero R] [One R] (v w : Boundary A n) :
    identity n v w = (identity n w v : R) := by simp [identity, eq_comm]

/-- Juxtaposed identities are the identity on the concatenated boundary. -/
theorem stack_identity [DecidableEq A] [Semiring R] (n m : ℕ) :
    stack (identity n) (identity m) = (identity (n + m) : Tensor A R _ _) := by
  funext v w
  have heq : v = w ↔ left v = left w ∧ right v = right w := by
    constructor
    · intro h; subst w; exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hr⟩
      calc v = append (left v) (right v) := (append_left_right v).symm
           _ = append (left w) (right w) := by rw [hl, hr]
           _ = w := append_left_right w
  simp only [stack, identity, heq]
  split_ifs <;> simp_all

/-- The identity permutation has the delta semantics. -/
@[simp] theorem permutation_refl [DecidableEq A] [Zero R] [One R] :
    permutation (Equiv.refl (Fin n)) = (identity n : Tensor A R n n) := rfl

/-- A wire permutation on the right reindexes the output boundary. -/
theorem compose_permutation [DecidableEq A] [Semiring R] (d : Domain A)
    (hd : d.WellFormed) (f : Tensor A R n m) (e : Fin m ≃ Fin k) :
    EqOn d (compose d f (permutation e)) (fun v w => f v (w ∘ e)) := by
  intro v w _ hw
  have hs : (d.power m).Supported (w ∘ e) :=
    (d.supported_power _ _).mpr (fun i => (d.supported_power _ _).mp hw (e i))
  change (d.power m).sum (fun u => f v u * (if u = w ∘ e then 1 else 0)) = _
  convert Domain.sum_ite_eq (d.power m) (d.wellFormed_power hd m) (w ∘ e) hs
    (fun u => f v u) using 1
  apply Domain.sum_congr
  intro u _
  by_cases h : u = w ∘ e <;> simp [h]

/-- Sequential wire permutations compose in the written diagram order. -/
theorem permutation_comp [DecidableEq A] [Semiring R] (d : Domain A)
    (hd : d.WellFormed) (e : Fin n ≃ Fin m) (e' : Fin m ≃ Fin k) :
    EqOn d (compose d (permutation e : Tensor A R n m) (permutation e'))
      (permutation (e.trans e')) := by
  exact compose_permutation d hd (permutation e : Tensor A R n m) e'

/-- Concatenation preserves support coordinatewise. -/
theorem supported_append (d : Domain A) {v : Boundary A n} {w : Boundary A m}
    (hv : (d.power n).Supported v) (hw : (d.power m).Supported w) :
    (d.power (n + m)).Supported (append v w) := by
  apply (d.supported_power _ _).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [append] using (d.supported_power _ _).mp hv j
  · simpa [append] using (d.supported_power _ _).mp hw j

/-- Contraction respects supported tensor equivalence without a no-duplicates premise. -/
theorem contract_congr [Semiring R] {d : Domain A} {f g : Tensor A R (n + k) (m + k)}
    (h : EqOn d f g) : EqOn d (contract d f) (contract d g) := by
  intro v w hv hw
  apply Domain.sum_congr
  intro u hu
  exact h _ _ (supported_append d hv hu) (supported_append d hw hu)

/-- Closing an identity register retains the cardinality scalar, including multiplicities. -/
theorem closed_identity [DecidableEq A] [Semiring R] (d : Domain A) (k : ℕ)
    (v w : Boundary A 0) :
    contract (n := 0) (m := 0) (k := k) d (identity (0 + k) : Tensor A R _ _) v w =
      ((d.power k).elements.length : R) := by
  change (d.power k).sum (fun u => (if append v u = append w u then 1 else 0)) = _
  have hvw : v = w := Subsingleton.elim _ _
  subst w
  simp only [ite_true]
  rw [Domain.sum_const]
  simp

end TensorLean.Tensor
