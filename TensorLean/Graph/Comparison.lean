/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Comparison.Search

/-!
# Proof-producing graph comparison

The search proposes shape certificates. A separate final label check discharges the chosen
generator relation before returning a relation witness or an exact graph isomorphism.
The Boolean interface is one-sided: success implies isomorphism; failure may be caused by
the supplied order, label filter or search budget.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G H V W E F A R : Type*} {n m : ℕ}

/-- Search with a sound Boolean label filter and verify the labels of the final shape.
The intended generator relation need not have a decision procedure. -/
def findRelIsoByWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (r : G → H → Prop) (test : G → H → Bool)
    (sound : ∀ a b, test a b = true → r a b)
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) :
    Option {s : IsoShape g h // s.LabelsRelated r} := do
  let s ← findIsoShapeByWith test left right g h config
  s.checkLabels r test sound

/-- Indexed relation comparison with explicitly justified executable label tests. -/
def findRelIsoBy {v w e f : ℕ} (r : G → H → Prop) (test : G → H → Bool)
    (sound : ∀ a b, test a b = true → r a b)
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) :
    Option {s : IsoShape g h // s.LabelsRelated r} :=
  findRelIsoByWith r test sound (.fin v e) (.fin w f) g h config

/-- Exact-label comparison returns the checked vertex and edge isomorphism. -/
def findIsoWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F] [DecidableEq G]
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m)
    (config : Comparison.SearchConfig := {}) : Option (Iso g h) := do
  let s ← findRelIsoByWith Eq (fun a b => decide (a = b))
    (fun _ _ h => of_decide_eq_true h) left right g h config
  return s.val.toIso s.property

/-- Exact graph comparison for the standard indexed representation. -/
def findIso [DecidableEq G] {v w e f : ℕ}
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph G (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Option (Iso g h) :=
  findIsoWith (.fin v e) (.fin w f) g h config

/-- Executable partial graph test with supplied finite traversal orders. -/
def isoPartialTestWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F] [DecidableEq G]
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m)
    (config : Comparison.SearchConfig := {}) : Bool :=
  (findIsoWith left right g h config).isSome

/-- Boolean comparison reports only a successful proof-producing search. -/
def isoPartialTest [DecidableEq G] {v w e f : ℕ}
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph G (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Bool :=
  (findIso g h config).isSome

/-- Every accepted generic comparison gives an exact graph isomorphism. -/
theorem isoPartialTestWith_sound [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F] [DecidableEq G]
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m)
    (config : Comparison.SearchConfig := {})
    (accepted : isoPartialTestWith left right g h config = true) : Isomorphic g h := by
  obtain ⟨i, _⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨i⟩

/-- Indexed acceptance is sound even with restrictive budgets or incomplete search. -/
theorem isoPartialTest_sound [DecidableEq G] {v w e f : ℕ}
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph G (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {})
    (accepted : isoPartialTest g h config = true) : Isomorphic g h := by
  obtain ⟨i, _⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨i⟩

/-- Successful comparison preserves raw tensor semantics, including duplicate domains. -/
theorem isoPartialTest_toTensor [DecidableEq G] {v w e f : ℕ}
    [DecidableEq A] [CommSemiring R]
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph G (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {})
    (accepted : isoPartialTest g h config = true)
    (d : Domain A) (I : G → List A → List A → R) : h.toTensor d I = g.toTensor d I := by
  obtain ⟨i⟩ := isoPartialTest_sound g h config accepted
  exact i.toTensor_eq d I

end TensorLean.Hypergraph
