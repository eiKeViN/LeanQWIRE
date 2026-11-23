/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.ConnectivityGraph.SearchCorrectness

/-! # Source-compatible path validation and checked natural-number I/O

The source permits revisiting vertices other than the target. `SourceValidPath` retains that
contract, while the internal shortest-path search returns the stronger nonrepeating paths.
-/

@[expose] public section
namespace VOQC.ConnectivityGraph

/-- The source path contract: at least one edge, correct endpoints, adjacency, and no early target. -/
def SourceValidPath {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some a ∧ p.getLast? = some b ∧
    List.IsChain (fun x y => g.adjacent x y = true) p ∧
    2 ≤ p.length ∧ b ∉ p.dropLast

instance {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) :
    Decidable (g.SourceValidPath a b p) := by
  unfold SourceValidPath
  infer_instance

def checkSourcePath {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) (p : List (Fin n)) : Bool :=
  decide (g.SourceValidPath a b p)

@[simp] theorem checkSourcePath_iff {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (p : List (Fin n)) : g.checkSourcePath a b p = true ↔ g.SourceValidPath a b p := by
  simp [checkSourcePath]

/-- Every generated path between distinct endpoints satisfies the original, weaker contract. -/
theorem sourceValidPath_of_validPath {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (p : List (Fin n)) (hab : a ≠ b) (hp : g.ValidPath a b p) :
    g.SourceValidPath a b p := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_⟩
  · cases p with
    | nil => simp [ValidPath] at hp
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = a := Option.some.inj hp.1
        have hy : x = b := Option.some.inj hp.2.1
        exact (hab (hx.symm.trans hy)).elim
      | cons y ys => simp
  · obtain ⟨pre, he⟩ := List.getLast?_eq_some_iff.mp hp.2.1
    rw [he, List.dropLast_concat]
    have hn := hp.2.2.2
    rw [he] at hn
    intro hmem
    exact (List.nodup_append.mp hn).2.2 b hmem b (by simp) rfl

theorem getPath_sourceValid {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (p : List (Fin n)) (hab : a ≠ b) (hp : g.getPath a b = some p) :
    g.SourceValidPath a b p :=
  g.sourceValidPath_of_validPath a b p hab (g.getPath_valid a b p hp)

/-- Check all distinct endpoint pairs supplied by an external path oracle. -/
def checkOracle {n} (g : VOQC.ConnectivityGraph n) (oracle : Fin n → Fin n → List (Fin n)) : Bool :=
  decide (∀ a b, a ≠ b → g.SourceValidPath a b (oracle a b))

@[simp] theorem checkOracle_iff {n} (g : VOQC.ConnectivityGraph n)
    (oracle : Fin n → Fin n → List (Fin n)) :
    g.checkOracle oracle = true ↔ ∀ a b, a ≠ b → g.SourceValidPath a b (oracle a b) := by
  simp [checkOracle]

/-- Decode every natural-number operand, rejecting the entire list on any invalid bound. -/
def decodeVertices (n : Nat) : List Nat → Option (List (Fin n))
  | [] => some []
  | v :: vs => if h : v < n then (decodeVertices n vs).map (⟨v,h⟩ :: ·) else none

@[simp] theorem decodeVertices_roundtrip {n} (p : List (Fin n)) :
    decodeVertices n (p.map Fin.val) = some p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [decodeVertices, a.isLt, ih]

theorem decodeVertices_exact {n} {xs : List Nat} {p : List (Fin n)}
    (h : decodeVertices n xs = some p) : p.map Fin.val = xs := by
  induction xs generalizing p with
  | nil => simpa [decodeVertices] using h.symm
  | cons v vs ih =>
    simp only [decodeVertices] at h
    split_ifs at h with hv
    cases ht : decodeVertices n vs with
    | none => simp [ht] at h
    | some tail =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst p
      simp [ih ht]

/-- Check both operand bounds and the original source path contract. -/
def checkRawPath {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (xs : List Nat) : Option (List (Fin n)) := do
  let p ← decodeVertices n xs
  if g.checkSourcePath a b p then some p else none

theorem checkRawPath_sound {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (xs : List Nat) (p : List (Fin n)) (h : g.checkRawPath a b xs = some p) :
    p.map Fin.val = xs ∧ g.SourceValidPath a b p := by
  unfold checkRawPath at h
  cases hd : decodeVertices n xs with
  | none => simp [hd] at h
  | some q =>
    rw [hd] at h
    change (if g.checkSourcePath a b q then some q else none) = some p at h
    split_ifs at h with hc
    cases h
    exact ⟨decodeVertices_exact hd, (checkSourcePath_iff g a b _).mp hc⟩

@[simp] theorem checkRawPath_roundtrip {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (p : List (Fin n)) (hp : g.SourceValidPath a b p) :
    g.checkRawPath a b (p.map Fin.val) = some p := by
  simp [checkRawPath, hp]

end VOQC.ConnectivityGraph
