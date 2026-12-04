/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphData

/-! # Edge-list parity for graph-state generator propagation

The list order and duplicate edges are retained. Appending one edge toggles precisely its
incidence bit; consequently repeated controlled-Z edges have even neighbor multiplicity.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer

variable {n : Nat}

/-- Undirected incidence of a source loop-free edge at an ordered pair of vertices. -/
def edgeIncident (e : Edge n) (a b : Fin n) : Bool :=
  decide ((e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.2 = a ∧ e.val.1 = b))

private theorem foldl_xor_acc {E : Type*} (f : E → Bool) (es : List E) (b : Bool) :
    es.foldl (fun x e => x ^^ f e) b =
      (b ^^ es.foldl (fun x e => x ^^ f e) false) := by
  induction es generalizing b with
  | nil => cases b <;> rfl
  | cons e es ih =>
    calc
      _ = ((b ^^ f e) ^^ es.foldl (fun x e => x ^^ f e) false) := ih _
      _ = (b ^^ (f e ^^ es.foldl (fun x e => x ^^ f e) false)) := Bool.xor_assoc _ _ _
      _ = _ := by rw [← ih (f e)]; simp

@[simp] theorem neighborParity_nil (a b : Fin n) : neighborParity [] a b = false := rfl

/-- Concatenating source edge lists adds their incidence multiplicities modulo two. -/
theorem neighborParity_append (es fs : List (Edge n)) (a b : Fin n) :
    neighborParity (es ++ fs) a b = (neighborParity es a b ^^ neighborParity fs a b) := by
  unfold neighborParity
  rw [List.foldl_append, foldl_xor_acc]

@[simp] theorem neighborParity_singleton (e : Edge n) (a b : Fin n) :
    neighborParity [e] a b = edgeIncident e a b := by
  simp [neighborParity, edgeIncident]

/-- One source edge toggles exactly its undirected incidence bit. -/
theorem neighborParity_append_singleton (es : List (Edge n)) (e : Edge n) (a b : Fin n) :
    neighborParity (es ++ [e]) a b = (neighborParity es a b ^^ edgeIncident e a b) := by
  rw [neighborParity_append, neighborParity_singleton]

/-- The same parity equation at a source-list head. -/
theorem neighborParity_cons (e : Edge n) (es : List (Edge n)) (a b : Fin n) :
    neighborParity (e :: es) a b = (edgeIncident e a b ^^ neighborParity es a b) := by
  simpa only [List.singleton_append, neighborParity_singleton] using
    neighborParity_append [e] es a b

@[simp] theorem edgeIncident_self (e : Edge n) (a : Fin n) : edgeIncident e a a = false := by
  have h : ¬ ((e.val.1 = a ∧ e.val.2 = a) ∨ (e.val.2 = a ∧ e.val.1 = a)) := by
    rintro (h | h)
    · exact e.property (h.1.trans h.2.symm)
    · exact e.property (h.2.trans h.1.symm)
  exact decide_eq_false h

/-- Incidence is independent of which endpoint is listed first in the observation. -/
theorem edgeIncident_comm (e : Edge n) (a b : Fin n) :
    edgeIncident e a b = edgeIncident e b a := by
  simp only [edgeIncident]
  congr 1
  apply propext
  constructor <;> rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · exact Or.inr ⟨hb, ha⟩
  · exact Or.inl ⟨hb, ha⟩
  · exact Or.inr ⟨hb, ha⟩
  · exact Or.inl ⟨hb, ha⟩

@[simp] theorem edgeIncident_left (e : Edge n) (b : Fin n) :
    edgeIncident e e.val.1 b = decide (e.val.2 = b) := by
  simp [edgeIncident, Ne.symm e.property]

@[simp] theorem edgeIncident_right (e : Edge n) (b : Fin n) :
    edgeIncident e e.val.2 b = decide (e.val.1 = b) := by
  simp [edgeIncident, e.property]

@[simp] theorem neighborParity_self (es : List (Edge n)) (a : Fin n) :
    neighborParity es a a = false := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [neighborParity_cons, ih]

/-- A graph with no source edges has its original input X generator, including spectators. -/
@[simp] theorem graphGenerator_nil (v : Fin n) :
    graphGenerator [] v = PhasedPauli.atom v .x := by
  unfold graphGenerator PhasedPauli.atom
  congr 1
  funext q
  simp [PauliString.single, PauliString.identity, Function.update_apply, eq_comm]

/-- Appending an edge leaves the exact graph-generator phase at zero. -/
@[simp] theorem graphGenerator_phase (es : List (Edge n)) (v : Fin n) :
    (graphGenerator es v).phase = 0 := rfl

/-- Away from its sole X coordinate, a graph generator toggles Z at each incident endpoint. -/
theorem graphGenerator_append_word_of_ne (es : List (Edge n)) (e : Edge n)
    (v q : Fin n) (hq : q ≠ v) :
    (graphGenerator (es ++ [e]) v).word q =
      if edgeIncident e v q then Pauli.product ((graphGenerator es v).word q) .z
      else (graphGenerator es v).word q := by
  simp only [graphGenerator, hq, ↓reduceIte, neighborParity_append_singleton]
  cases neighborParity es v q <;> cases edgeIncident e v q <;> rfl

/-- An edge never changes a graph generator's distinguished X coordinate. -/
@[simp] theorem graphGenerator_word_self (es : List (Edge n)) (v : Fin n) :
    (graphGenerator es v).word v = .x := by simp [graphGenerator]

end HeisenbergLogic.Applications
