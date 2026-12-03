/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Embedding.Basic

/-!
# Compatible extension and totalization of partial equivalences

Finite-map search can build native `PEquiv`s incrementally. A consistent existing pair is
accepted unchanged; inserting a fresh pair requires both endpoints to be unused. Finite
checks promote total partial equivalences to embeddings or equivalences without choosing
an inverse.
-/

@[expose] public section

namespace PEquiv

universe u v

variable {α : Type u} {β : Type v}

section Insert

variable [DecidableEq α] [DecidableEq β]

/-- Insert a pair whose source and target are both outside the current partial bijection. -/
def insertFresh (p : α ≃. β) (a : α) (b : β) (ha : p a = none)
    (hb : p.symm b = none) : α ≃. β where
  toFun x := if x = a then some b else p x
  invFun y := if y = b then some a else p.symm y
  inv x y := by
    by_cases hx : x = a <;> by_cases hy : y = b
    · subst x; subst y; simp
    · subst x
      simp only [ite_eq_right hy]
      constructor
      · intro h
        have h' := (p.eq_some_iff).mp h
        rw [ha] at h'
        cases h'
      · intro h
        exact (hy (Option.some.inj h).symm).elim
    · subst y
      simp only [ite_eq_right hx]
      constructor
      · intro h
        exact (hx (Option.some.inj h).symm).elim
      · intro h
        have h' := (p.eq_some_iff).mpr h
        rw [hb] at h'
        cases h'
    · simp only [ite_eq_right hx, ite_eq_right hy]
      exact p.eq_some_iff

@[simp] theorem insertFresh_apply (p : α ≃. β) (a : α) (b : β)
    (ha : p a = none) (hb : p.symm b = none) (x : α) :
    insertFresh p a b ha hb x = if x = a then some b else p x := rfl

@[simp] theorem insertFresh_self (p : α ≃. β) (a : α) (b : β)
    (ha : p a = none) (hb : p.symm b = none) :
    insertFresh p a b ha hb a = some b := by simp

/-- Fresh insertion extends the original partial equivalence without changing any pair. -/
theorem le_insertFresh (p : α ≃. β) (a : α) (b : β)
    (ha : p a = none) (hb : p.symm b = none) : p ≤ insertFresh p a b ha hb := by
  intro x y hxy
  by_cases hx : x = a
  · subst x
    rw [ha] at hxy
    cases hxy
  · simpa [insertFresh, hx] using hxy

/-- Accept an already consistent pair, or insert a pair with two fresh endpoints.
Conflicting source assignments and collisions at the target are rejected. -/
def insertPair (p : α ≃. β) (a : α) (b : β) : Option (α ≃. β) :=
  if p a = some b then some p
  else if h : p a = none ∧ p.symm b = none then some (insertFresh p a b h.1 h.2)
  else none

/-- Every successful pair insertion contains the requested pair. -/
theorem insertPair_eq_some_apply {p q : α ≃. β} {a : α} {b : β}
    (h : insertPair p a b = some q) : q a = some b := by
  unfold insertPair at h
  split at h
  · rename_i hab
    cases h
    exact hab
  · split at h
    · cases h
      simp
    · cases h

/-- Every successful pair insertion retains all previous assignments. -/
theorem le_of_insertPair_eq_some {p q : α ≃. β} {a : α} {b : β}
    (h : insertPair p a b = some q) : p ≤ q := by
  unfold insertPair at h
  split at h
  · cases h; exact le_rfl
  · split at h
    · cases h
      exact le_insertFresh _ _ _ _ _
    · cases h

/-- Successful insertion is exactly existing agreement or freshness of both endpoints. -/
theorem insertPair_isSome_iff (p : α ≃. β) (a : α) (b : β) :
    (insertPair p a b).isSome ↔ p a = some b ∨ (p a = none ∧ p.symm b = none) := by
  by_cases h : p a = some b
  · simp [insertPair, h]
  · by_cases hf : p a = none ∧ p.symm b = none
    · simp [insertPair, hf]
    · simp [insertPair, h, hf]

/-- Insert a finite sequence of pair constraints, stopping at the first conflict. -/
def insertPairs (p : α ≃. β) : List (α × β) → Option (α ≃. β)
  | [] => some p
  | (a, b) :: pairs => (p.insertPair a b).bind fun q => q.insertPairs pairs

@[simp] theorem insertPairs_nil (p : α ≃. β) : p.insertPairs [] = some p := rfl

/-- Finite constraint insertion never overwrites previously mapped endpoints. -/
theorem le_of_insertPairs_eq_some {pairs : List (α × β)} {p q : α ≃. β}
    (h : insertPairs p pairs = some q) : p ≤ q := by
  induction pairs generalizing p with
  | nil => cases h; exact le_rfl
  | cons pair pairs ih =>
      obtain ⟨r, hr, hq⟩ := Option.bind_eq_some_iff.mp h
      exact (le_of_insertPair_eq_some hr).trans (ih hq)

/-- Every finite requested constraint is present after successful insertion. -/
theorem insertPairs_eq_some_apply {pairs : List (α × β)} {p q : α ≃. β}
    (h : insertPairs p pairs = some q) {a : α} {b : β} (hab : (a, b) ∈ pairs) :
    q a = some b := by
  induction pairs generalizing p with
  | nil => cases hab
  | cons pair pairs ih =>
      obtain ⟨r, hr, hq⟩ := Option.bind_eq_some_iff.mp h
      rcases List.mem_cons.mp hab with hp | hp
      · cases hp
        exact le_of_insertPairs_eq_some hq _ _ (insertPair_eq_some_apply hr)
      · exact ih hq hp

end Insert

/-- The native forward map is a total embedding when every source has an image. -/
def embeddingOfTotal (p : α ≃. β) (h : ∀ a, (p a).isSome) : α ↪ β where
  toFun a := (p a).get (h a)
  inj' := by
    intro a b hab
    change (p a).get (h a) = (p b).get (h b) at hab
    apply p.inj (b := (p a).get (h a))
    · exact (Option.some_get (h a)).symm
    · change p b = some ((p a).get (h a))
      rw [hab]
      exact (Option.some_get (h b)).symm

@[simp] theorem embeddingOfTotal_apply (p : α ≃. β) (h : ∀ a, (p a).isSome) (a : α) :
    some (embeddingOfTotal p h a) = p a := Option.some_get (h a)

/-- Totality of both directions gives an equivalence using the stored inverse. -/
def equivOfTotal (p : α ≃. β) (h : ∀ a, (p a).isSome)
    (hi : ∀ b, (p.symm b).isSome) : α ≃ β where
  toFun := p.embeddingOfTotal h
  invFun := p.symm.embeddingOfTotal hi
  left_inv a := by
    have ha : p a = some (p.embeddingOfTotal h a) := (embeddingOfTotal_apply p h a).symm
    have hb := (p.eq_some_iff).mpr ha
    have hc := embeddingOfTotal_apply p.symm hi (p.embeddingOfTotal h a)
    rw [hb] at hc
    exact Option.some.inj hc
  right_inv b := by
    have hb : p.symm b = some (p.symm.embeddingOfTotal hi b) :=
      (embeddingOfTotal_apply p.symm hi b).symm
    have ha := (p.eq_some_iff).mp hb
    have hc := embeddingOfTotal_apply p h (p.symm.embeddingOfTotal hi b)
    rw [ha] at hc
    exact Option.some.inj hc

@[simp] theorem equivOfTotal_apply (p : α ≃. β) (h : ∀ a, (p a).isSome)
    (hi : ∀ b, (p.symm b).isSome) (a : α) :
    some (equivOfTotal p h hi a) = p a := embeddingOfTotal_apply p h a

@[simp] theorem equivOfTotal_symm_apply (p : α ≃. β) (h : ∀ a, (p a).isSome)
    (hi : ∀ b, (p.symm b).isSome) (b : β) :
    some ((equivOfTotal p h hi).symm b) = p.symm b := embeddingOfTotal_apply p.symm hi b

/-- Check that a finite partial equivalence is defined on every source element. -/
def toEmbedding? [Fintype α] (p : α ≃. β) : Option (α ↪ β) :=
  if h : ∀ a, (p a).isSome then some (p.embeddingOfTotal h) else none

/-- Check totality in both directions before returning a genuine equivalence. -/
def toEquiv? [Fintype α] [Fintype β] (p : α ≃. β) : Option (α ≃ β) :=
  if h : ∀ a, (p a).isSome then
    if hi : ∀ b, (p.symm b).isSome then some (p.equivOfTotal h hi) else none
  else none

/-- A checked embedding uses exactly the original forward partial map. -/
theorem toEmbedding?_eq_some_apply [Fintype α] {p : α ≃. β} {f : α ↪ β}
    (hf : p.toEmbedding? = some f) (a : α) : some (f a) = p a := by
  unfold toEmbedding? at hf
  split at hf
  · cases hf; exact embeddingOfTotal_apply _ _ _
  · cases hf

/-- A checked equivalence uses exactly the original forward partial map. -/
theorem toEquiv?_eq_some_apply [Fintype α] [Fintype β] {p : α ≃. β} {f : α ≃ β}
    (hf : p.toEquiv? = some f) (a : α) : some (f a) = p a := by
  unfold toEquiv? at hf
  split at hf
  · split at hf
    · cases hf; exact equivOfTotal_apply _ _ _ _
    · cases hf
  · cases hf

/-- A checked equivalence uses exactly the original stored inverse. -/
theorem toEquiv?_eq_some_symm_apply [Fintype α] [Fintype β] {p : α ≃. β} {f : α ≃ β}
    (hf : p.toEquiv? = some f) (b : β) : some (f.symm b) = p.symm b := by
  unfold toEquiv? at hf
  split at hf
  · split at hf
    · cases hf; exact equivOfTotal_symm_apply _ _ _ _
    · cases hf
  · cases hf

end PEquiv
