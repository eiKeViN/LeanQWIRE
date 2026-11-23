/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.ConnectivityGraph.Basic

/-! # Finite path-search completeness and Mathlib reachability bridges -/

@[expose] public section
namespace VOQC.ConnectivityGraph

private theorem find_complete {A : Type*} (test : A → Bool) (xs : List A) (p : A)
    (hm : p ∈ xs) (hp : test p = true) : (xs.find? test).isSome = true := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    cases hx : test x
    · have hne : p ≠ x := by intro h; subst p; simp [hx] at hp
      have ht : p ∈ xs := by simpa [hne] using hm
      simpa [List.find?, hx] using ih ht
    · simp [List.find?, hx]

/-- Every simple adjacency chain is generated at its exact vertex-count depth. -/
theorem mem_frontier {n} (g : VOQC.ConnectivityGraph n) (a : Fin n) (p : List (Fin n))
    (hh : p.head? = some a) (hc : List.IsChain (fun x y => g.adjacent x y = true) p)
    (hn : p.Nodup) : p ∈ g.frontier (p.length-1) a := by
  induction p generalizing a with
  | nil => simp at hh
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    cases xs with
    | nil => simp [frontier]
    | cons b tail =>
      have hnd := List.nodup_cons.mp hn
      have hchain := List.isChain_cons.mp hc
      have hab : g.adjacent a b = true := hchain.1 b (by simp)
      have ht := ih b rfl hchain.2 hnd.2
      change a :: b :: tail ∈ (g.neighbors a).flatMap (fun c =>
        ((g.frontier tail.length c).filter (fun p => decide (a ∉ p))).map (a :: ·))
      apply List.mem_flatMap.mpr
      refine ⟨b, by simp [neighbors, hab], ?_⟩
      apply List.mem_map.mpr
      refine ⟨b :: tail, ?_, rfl⟩
      apply List.mem_filter.mpr
      exact ⟨by simpa using ht, by simpa using hnd.1⟩

private theorem searchLevels_complete {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (fuel depth k : Nat) (p : List (Fin n)) (hk : k < fuel)
    (hm : p ∈ g.frontier (depth+k) a) (hp : g.checkPath a b p = true) :
    (g.searchLevels a b fuel depth).isSome = true := by
  induction fuel generalizing depth k with
  | zero => omega
  | succ fuel ih =>
    cases hf : (g.frontier depth a).find? (g.checkPath a b) with
    | some q => simp [searchLevels, hf]
    | none =>
      cases k with
      | zero =>
        have h := find_complete (g.checkPath a b) (g.frontier depth a) p (by simpa using hm) hp
        simp [hf] at h
      | succ k =>
        have hmem : p ∈ g.frontier ((depth+1)+k) a := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
        simpa [searchLevels, hf] using ih (depth+1) k (by omega) hmem

/-- Finiteness bounds every nonrepeating path by the number of hardware vertices. -/
theorem validPath_length_le {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) (p : List (Fin n))
    (hp : g.ValidPath a b p) : p.length ≤ n := by
  have hinj : Function.Injective p.get := List.nodup_iff_injective_get.mp hp.2.2.2
  have h := Fintype.card_le_of_injective p.get hinj
  simpa using h

/-- Search is complete for every finite simple path; it has no hidden fuel premise. -/
theorem getPath_complete {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) (p : List (Fin n))
    (hp : g.ValidPath a b p) : (g.getPath a b).isSome = true := by
  have hlen := validPath_length_le g a b p hp
  have hpos : 0 < p.length := by
    cases p <;> simp_all [ValidPath]
  have hm := mem_frontier g a p hp.1 hp.2.2.1 hp.2.2.2
  exact searchLevels_complete g a b n 0 (p.length-1) p (by omega)
    (by simpa using hm) ((checkPath_iff g a b p).mpr hp)

theorem getPath_isSome_iff {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) :
    (g.getPath a b).isSome = true ↔ ∃ p, g.ValidPath a b p := by
  constructor
  · intro h
    cases hg : g.getPath a b with
    | none => simp [hg] at h
    | some p => exact ⟨p, g.getPath_valid a b p hg⟩
  · rintro ⟨p, hp⟩
    exact g.getPath_complete a b p hp

/-- A Mathlib reachable pair supplies a simple path accepted by the executable search. -/
theorem getPath_of_reachable {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (h : g.toSimpleGraph.Reachable a b) : (g.getPath a b).isSome = true := by
  apply h.elim_path
  intro p
  apply g.getPath_complete a b p.val.support
  refine ⟨?_, ?_, p.val.isChain_adj_support, p.property.support_nodup⟩
  · rw [List.head?_eq_some_head p.val.support_ne_nil, p.val.head_support]
  · rw [List.getLast?_eq_some_getLast p.val.support_ne_nil, p.val.getLast_support]

/-- The line shape uses Mathlib's existing finite path graph, not a separate graph convention. -/
theorem line_toSimpleGraph (n : Nat) : (line n).toSimpleGraph = SimpleGraph.pathGraph n := by
  ext a b
  rw [SimpleGraph.pathGraph_adj]
  change (line n).adjacent a b = true ↔ _
  simp [adjacent, line, Fin.ext_iff]
  omega

theorem line_getPath_complete {n} (a b : Fin n) : ((line n).getPath a b).isSome = true := by
  apply getPath_of_reachable
  rw [line_toSimpleGraph]
  exact SimpleGraph.preconnected_pathGraph n a b

private theorem frontier_length {n} (g : VOQC.ConnectivityGraph n) (fuel : Nat) (a : Fin n)
    (p : List (Fin n)) (hp : p ∈ g.frontier fuel a) : p.length = fuel+1 := by
  induction fuel generalizing a p with
  | zero =>
    simp only [frontier, List.mem_singleton] at hp
    subst p
    rfl
  | succ fuel ih =>
    obtain ⟨b, _, hmem⟩ := List.mem_flatMap.mp hp
    obtain ⟨tail, ht, he⟩ := List.mem_map.mp hmem
    subst p
    have hf := (List.mem_filter.mp ht).1
    simp only [List.length_cons, ih b tail hf]

private theorem searchLevels_shortest {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (fuel depth k : Nat) (p q : List (Fin n)) (hk : k < fuel)
    (hq : q ∈ g.frontier (depth+k) a) (hcheck : g.checkPath a b q = true)
    (hp : g.searchLevels a b fuel depth = some p) : p.length ≤ depth+k+1 := by
  induction fuel generalizing depth k with
  | zero => omega
  | succ fuel ih =>
    cases hf : (g.frontier depth a).find? (g.checkPath a b) with
    | some found =>
      have hmem := List.mem_of_find?_eq_some hf
      have hlen := frontier_length g depth a found hmem
      simp only [searchLevels, hf, Option.some.injEq] at hp
      subst p
      omega
    | none =>
      cases k with
      | zero =>
        have he := find_complete (g.checkPath a b) (g.frontier depth a) q (by simpa using hq) hcheck
        simp [hf] at he
      | succ k =>
        have hmem : q ∈ g.frontier ((depth+1)+k) a := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hq
        have hret : g.searchLevels a b fuel (depth+1) = some p := by simpa [searchLevels, hf] using hp
        have hlen := ih (depth+1) k (by omega) hmem hret
        omega

/-- Returned paths minimize vertex count among every valid simple path between the endpoints. -/
theorem getPath_shortest {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n)
    (p q : List (Fin n)) (hp : g.getPath a b = some p) (hq : g.ValidPath a b q) :
    p.length ≤ q.length := by
  have hlen := validPath_length_le g a b q hq
  have hpos : 0 < q.length := by cases q <;> simp_all [ValidPath]
  have hm := mem_frontier g a q hq.1 hq.2.2.1 hq.2.2.2
  have h := searchLevels_shortest g a b n 0 (q.length-1) p q (by omega)
    (by simpa using hm) ((checkPath_iff g a b q).mpr hq) hp
  omega

end VOQC.ConnectivityGraph
