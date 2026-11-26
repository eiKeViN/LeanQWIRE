/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Row
public import HeisenbergLogic.Logic
public import Init.Data.Vector.OfFn

/-! # Fixed-row stabilizer tableaus and elementary row operations

A tableau contains exactly one phased Pauli row at every row index. Its semantics is the
intersection of the rows' +1 eigenspaces. Multiplying one row into a distinct retained row
preserves that intersection without a commutativity premise. Row permutations also preserve
the same intersection. No operation here deletes dependent or signed-identity rows.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer

/-- An `n`-wire tableau with exactly `m` retained phased Pauli rows. -/
abbrev Tableau (n m : Nat) := Fin m → PhasedPauli n

namespace Tableau

variable {n m : Nat}

/-- Row-order-preserving list representation of a fixed-row tableau. -/
def toList (t : Tableau n m) : List (PhasedPauli n) := List.ofFn t

/-- A dynamically sized row list becomes a tableau whose row count is its actual length. -/
def ofList (rows : List (PhasedPauli n)) : Tableau n rows.length := rows.get

/-- Eagerly retain every local label in an array-backed vector, preserving the exact row.
This prevents later clients from repeatedly evaluating a word's accumulated function history. -/
def rowSnapshot (r : PhasedPauli n) : PhasedPauli n :=
  let labels : Vector Pauli n := Vector.ofFn r.word
  { phase := r.phase, word := fun q => labels[q.val] }

@[simp] theorem rowSnapshot_eq (r : PhasedPauli n) : rowSnapshot r = r := by
  cases r
  simp [rowSnapshot]

/-- Retain the complete tableau as an array-backed vector with materialized local labels.
Callers bind this vector before constructing a function-valued tableau, so retrieving a row
uses the stored data rather than evaluating its accumulated row-operation history again. -/
def materialize (t : Tableau n m) : Vector (PhasedPauli n) m :=
  Vector.ofFn (fun r => rowSnapshot (t r))

@[simp] theorem materialize_getElem (t : Tableau n m) (r : Fin m) :
    (materialize t)[r.val] = t r := by
  simp [materialize, rowSnapshot_eq]

/-- The materialized rows recover exactly the original function-valued tableau. -/
theorem materialize_eq (t : Tableau n m) :
    (fun r : Fin m => (materialize t)[r.val]) = t := by
  funext r
  exact materialize_getElem t r

@[simp] theorem length_toList (t : Tableau n m) : (toList t).length = m := by
  simp [toList]

@[simp] theorem toList_ofList (rows : List (PhasedPauli n)) :
    toList (ofList rows) = rows := List.ofFn_get rows

/-- Simultaneous +1-eigenvector satisfaction of every retained row. -/
def Holds (t : Tableau n m) (ψ : SQIR.Register n → ℂ) : Prop :=
  ∀ r, Satisfies (t r).matrix ψ

/-- The indexed tableau semantics agrees with the existing list-of-operators semantics. -/
theorem holds_iff_satisfiesAll (t : Tableau n m) (ψ : SQIR.Register n → ℂ) :
    Holds t ψ ↔ SatisfiesAll ((toList t).map PhasedPauli.matrix) ψ := by
  constructor
  · intro h A hA
    rcases List.mem_map.mp hA with ⟨a, ha, rfl⟩
    rcases List.mem_ofFn.mp ha with ⟨r, hr⟩
    rw [← hr]
    exact h r
  · intro h r
    exact h _ (List.mem_map.mpr ⟨t r, List.mem_ofFn.mpr ⟨r, rfl⟩, rfl⟩)

theorem holds_ofList_iff (rows : List (PhasedPauli n)) (ψ : SQIR.Register n → ℂ) :
    Holds (ofList rows) ψ ↔ SatisfiesAll (rows.map PhasedPauli.matrix) ψ := by
  rw [holds_iff_satisfiesAll, toList_ofList]

/-- Equality of simultaneous row constraints on every, possibly unnormalized, input vector. -/
def Equivalent (t u : Tableau n m) : Prop := ∀ ψ, Holds t ψ ↔ Holds u ψ

namespace Equivalent

theorem refl (t : Tableau n m) : Equivalent t t := fun _ => Iff.rfl

theorem symm {t u : Tableau n m} (h : Equivalent t u) : Equivalent u t :=
  fun ψ => (h ψ).symm

theorem trans {t u v : Tableau n m} (h : Equivalent t u) (h' : Equivalent u v) :
    Equivalent t v := fun ψ => (h ψ).trans (h' ψ)

end Equivalent

/-- Multiply the pivot into a target row, retaining every other row. Semantic equivalence
requires distinct indices; self replacement is an executable operation without that guarantee. -/
def replaceMul (t : Tableau n m) (pivot target : Fin m) : Tableau n m :=
  Function.update t target ((t pivot).mul (t target))

@[simp] theorem replaceMul_target (t : Tableau n m) (pivot target : Fin m) :
    replaceMul t pivot target target = (t pivot).mul (t target) := by
  simp [replaceMul]

theorem replaceMul_apply_ne (t : Tableau n m) (pivot target r : Fin m) (h : r ≠ target) :
    replaceMul t pivot target r = t r := by
  simp [replaceMul, h]

theorem replaceMul_pivot (t : Tableau n m) (pivot target : Fin m) (h : pivot ≠ target) :
    replaceMul t pivot target pivot = t pivot := replaceMul_apply_ne t pivot target pivot h

private theorem satisfies_inverse (a : PhasedPauli n) (ψ : SQIR.Register n → ℂ)
    (h : Satisfies a.matrix ψ) : Satisfies a.inverse.matrix ψ := by
  have hi := PhasedPauli.matrix_inverse_mul a
  have hm := congrArg (fun v => a.inverse.matrix.mulVec v) h
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] at hm
  exact hm.symm

/-- Retaining the pivot makes distinct-row multiplication reversible at the fixed-space
level. The proof uses the pivot's actual inverse and does not assume the rows commute. -/
theorem replaceMul_equiv (t : Tableau n m) (pivot target : Fin m) (h : pivot ≠ target) :
    Equivalent t (replaceMul t pivot target) := by
  intro ψ
  constructor
  · intro ht r
    by_cases hr : r = target
    · subst r
      simpa only [replaceMul, Function.update_self, PhasedPauli.matrix_mul] using
        (ht pivot).mul (ht target)
    · simpa only [replaceMul, Function.update_of_ne hr] using ht r
  · intro hu r
    have hpivot : Satisfies (t pivot).matrix ψ := by
      simpa only [replaceMul, Function.update_of_ne h] using hu pivot
    by_cases hr : r = target
    · subst r
      have hprod : Satisfies ((t pivot).matrix * (t target).matrix) ψ := by
        simpa only [replaceMul, Function.update_self, PhasedPauli.matrix_mul] using hu target
      have hinverse := satisfies_inverse (t pivot) ψ hpivot
      have hrecover := hinverse.mul hprod
      have hi := PhasedPauli.matrix_inverse_mul (t pivot)
      simpa only [← mul_assoc, hi, one_mul] using hrecover
    · simpa only [replaceMul, Function.update_of_ne hr] using hu r

/-- Checked client operation: reject self replacement before changing a row. -/
def replaceMul? (t : Tableau n m) (pivot target : Fin m) : Option (Tableau n m) :=
  if pivot = target then none else some (replaceMul t pivot target)

@[simp] theorem replaceMul?_self (t : Tableau n m) (pivot : Fin m) :
    replaceMul? t pivot pivot = none := by simp [replaceMul?]

theorem replaceMul?_of_ne (t : Tableau n m) (pivot target : Fin m) (h : pivot ≠ target) :
    replaceMul? t pivot target = some (replaceMul t pivot target) := by
  simp [replaceMul?, h]

/-- Every successful checked row multiplication preserves the complete row conjunction. -/
theorem replaceMul?_equiv {t u : Tableau n m} {pivot target : Fin m}
    (h : replaceMul? t pivot target = some u) : Equivalent t u := by
  by_cases hpt : pivot = target
  · simp [replaceMul?, hpt] at h
  · simp only [replaceMul?, hpt, ↓reduceIte, Option.some.injEq] at h
    subst u
    exact replaceMul_equiv t pivot target hpt

/-- Reorder rows through an actual permutation of the complete row index type. -/
def reindex (t : Tableau n m) (e : Equiv.Perm (Fin m)) : Tableau n m := t ∘ e

@[simp] theorem reindex_apply (t : Tableau n m) (e : Equiv.Perm (Fin m)) (r : Fin m) :
    reindex t e r = t (e r) := rfl

/-- A row-index permutation retains exactly the same simultaneous constraints. -/
theorem reindex_equiv (t : Tableau n m) (e : Equiv.Perm (Fin m)) :
    Equivalent t (reindex t e) := by
  intro ψ
  constructor
  · intro h r
    exact h (e r)
  · intro h r
    simpa only [reindex_apply, Equiv.apply_symm_apply] using h (e.symm r)

/-- Reordering a complete row list preserves its simultaneous constraints. -/
theorem equivalent_of_toList_perm {t u : Tableau n m} (h : (toList t).Perm (toList u)) :
    Equivalent t u := by
  intro ψ
  rw [holds_iff_satisfiesAll, holds_iff_satisfiesAll]
  have hp := h.map PhasedPauli.matrix
  simp only [SatisfiesAll, hp.mem_iff]

end Tableau
end HeisenbergLogic.Stabilizer
