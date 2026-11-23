/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-! # Executable finite connectivity graphs and checked simple paths

Directed hardware edges remain explicit. Routing paths may traverse either direction and never
repeat a vertex. Bounded breadth-by-length search enumerates adjacent simple prefixes; every
returned path is independently checked. The finite search is complete for every simple path.
-/

@[expose] public section
namespace VOQC

structure ConnectivityGraph (n : Nat) where
  edge : Fin n → Fin n → Bool

namespace ConnectivityGraph

def adjacent {n} (g : ConnectivityGraph n) (a b : Fin n) : Bool :=
  decide (a ≠ b) && (g.edge a b || g.edge b a)

@[simp] theorem adjacent_self {n} (g : ConnectivityGraph n) (a : Fin n) : g.adjacent a a = false := by
  simp [adjacent]

theorem adjacent_symm {n} (g : ConnectivityGraph n) (a b : Fin n) :
    g.adjacent a b = g.adjacent b a := by
  simp [adjacent, ne_comm, Bool.or_comm]

/-- Mathlib's graph carries the symmetric, loop-free connectivity used by routing. -/
def toSimpleGraph {n} (g : ConnectivityGraph n) : SimpleGraph (Fin n) where
  Adj a b := g.adjacent a b = true
  symm := ⟨fun a b h => by simpa [g.adjacent_symm b a] using h⟩
  loopless := ⟨fun a => by simp⟩

def ValidPath {n} (g : ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some a ∧ p.getLast? = some b ∧
    List.IsChain (fun x y => g.adjacent x y = true) p ∧ p.Nodup

instance {n} (g : ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) :
    Decidable (g.ValidPath a b p) := by unfold ValidPath; infer_instance

def checkPath {n} (g : ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) : Bool :=
  decide (g.ValidPath a b p)

@[simp] theorem checkPath_iff {n} (g : ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) :
    g.checkPath a b p = true ↔ g.ValidPath a b p := by simp [checkPath]

/-- All vertices ordered canonically, with an optional reference vertex excluded. -/
def ordering {n} (_g : ConnectivityGraph n) (avoid : Option (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => some v != avoid)

@[simp] theorem mem_ordering {n} (g : ConnectivityGraph n) (avoid : Option (Fin n)) (v : Fin n) :
    v ∈ g.ordering avoid ↔ some v ≠ avoid := by simp [ordering]

theorem ordering_nodup {n} (g : ConnectivityGraph n) (avoid : Option (Fin n)) :
    (g.ordering avoid).Nodup := (List.nodup_finRange n).filter _

def neighbors {n} (g : ConnectivityGraph n) (a : Fin n) : List (Fin n) :=
  (List.finRange n).filter (g.adjacent a)

/-- Adjacent simple prefixes of exactly `fuel+1` vertices, without revisiting the first vertex. -/
def frontier {n} (g : ConnectivityGraph n) : Nat → Fin n → List (List (Fin n))
  | 0, a => [[a]]
  | fuel+1, a => (g.neighbors a).flatMap fun b =>
      ((g.frontier fuel b).filter (fun p => decide (a ∉ p))).map (a :: ·)

def candidates {n} (g : ConnectivityGraph n) (a : Fin n) : List (List (Fin n)) :=
  (List.range n).flatMap (fun fuel => g.frontier fuel a)

/-- Search in increasing path length, stopping as soon as a checked path is found. -/
def searchLevels {n} (g : ConnectivityGraph n) (a b : Fin n) : Nat → Nat → Option (List (Fin n))
  | 0, _ => none
  | fuel+1, depth => match (g.frontier depth a).find? (g.checkPath a b) with
    | some p => some p
    | none => g.searchLevels a b fuel (depth+1)

/-- A shortest-by-length checked path, or none when the component does not reach the target. -/
def getPath {n} (g : ConnectivityGraph n) (a b : Fin n) : Option (List (Fin n)) :=
  g.searchLevels a b n 0

private theorem find_sound {A : Type*} (test : A → Bool) (xs : List A) (p : A)
    (h : xs.find? test = some p) : test p = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases ht : test x
    · simp [List.find?, ht] at h
      exact ih h
    · simp [List.find?, ht] at h
      subst p
      exact ht

private theorem searchLevels_valid {n} (g : ConnectivityGraph n) (a b : Fin n)
    (fuel depth : Nat) (p : List (Fin n)) (h : g.searchLevels a b fuel depth = some p) :
    g.ValidPath a b p := by
  induction fuel generalizing depth with
  | zero => simp [searchLevels] at h
  | succ fuel ih =>
    cases hf : (g.frontier depth a).find? (g.checkPath a b) with
    | none => exact ih (depth+1) (by simpa [searchLevels, hf] using h)
    | some p' =>
      simp only [searchLevels, hf, Option.some.injEq] at h
      subst p
      exact (g.checkPath_iff a b p').mp (find_sound _ _ _ hf)

/-- Every returned path has correct endpoints, legal undirected edges, bounds and no repeated nodes. -/
theorem getPath_valid {n} (g : ConnectivityGraph n) (a b : Fin n) (p : List (Fin n))
    (h : g.getPath a b = some p) : g.ValidPath a b p :=
  searchLevels_valid g a b n 0 p h

/-- Standard line, with the same nearest-neighbor relation as Mathlib's path graph. -/
def line (n : Nat) : ConnectivityGraph n :=
  ⟨fun a b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val)⟩

def ring (n : Nat) : ConnectivityGraph n :=
  ⟨fun a b => (line n).edge a b || decide
    ((a.val = 0 ∧ b.val + 1 = n) ∨ (b.val = 0 ∧ a.val + 1 = n))⟩

/-- Row-major rectangular grid; equality of rows/columns prevents wraparound edges. -/
def grid (rows cols : Nat) : ConnectivityGraph (rows * cols) :=
  ⟨fun a b => decide
    ((a.val / cols = b.val / cols ∧ (a.val % cols + 1 = b.val % cols ∨ b.val % cols + 1 = a.val % cols)) ∨
     (a.val % cols = b.val % cols ∧ (a.val / cols + 1 = b.val / cols ∨ b.val / cols + 1 = a.val / cols)))⟩

def allToAll (n : Nat) : ConnectivityGraph n := ⟨fun a b => decide (a ≠ b)⟩

@[simp] theorem line_edge {n} (a b : Fin n) :
    (line n).edge a b = true ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by simp [line]

@[simp] theorem allToAll_adjacent {n} (a b : Fin n) :
    (allToAll n).adjacent a b = true ↔ a ≠ b := by simp [allToAll, adjacent, ne_comm]

end ConnectivityGraph
end VOQC
