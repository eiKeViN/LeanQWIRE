/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Matching
public import TensorLean.Graph.Comparison.Search

/-!
# Search for checked incidence embeddings

The shared edge search matches each pattern edge once, permitting unused host edges.
After completing the remaining vertex map, the independent embedding checker verifies
totality, injectivity and every ordered port list. Pattern boundary images may be internal
host vertices; context reconstruction remains a separate obligation for rewriting.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G H V W E F : Type*} {i j n m : ℕ}

/-- Search chosen orders for a checked shape embedding, with execution counters.
The Boolean label test is only a search filter; the certificate leaves labels as obligations. -/
def findEmbeddingShapeByReportWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (labelTest : G → H → Bool) (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {})
    (accept : EmbeddingShape g h → Bool := fun _ => true) :
    Comparison.SearchReport (EmbeddingShape g h) :=
  if Fintype.card V ≤ Fintype.card W ∧ Fintype.card E ≤ Fintype.card F then
    Comparison.searchEdgesBy config labelTest g h left.edges right.edges
      ⟨⊥, ⊥⟩ fun maps =>
        match Comparison.completeOn maps.vertices left.vertices right.vertices with
        | none => none
        | some vertices => (checkEmbeddingShape g h vertices maps.edges).filter accept
  else ⟨none, 0, 0, false⟩

/-- First checked incidence embedding from the selected search orders. -/
def findEmbeddingShapeByWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (labelTest : G → H → Bool) (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) : Option (EmbeddingShape g h) :=
  (findEmbeddingShapeByReportWith labelTest left right g h config).result

/-- Shape-only matching permits parameters whose semantic equality is not executable. -/
def findEmbeddingShapeWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) : Option (EmbeddingShape g h) :=
  findEmbeddingShapeByWith (fun _ _ => true) left right g h config

/-- Indexed first-success matching with its execution counters. -/
def findEmbeddingShapeByReport {v w e f : ℕ} (labelTest : G → H → Bool)
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) :
    Comparison.SearchReport (EmbeddingShape g h) :=
  findEmbeddingShapeByReportWith labelTest (.fin v e) (.fin w f) g h config

/-- Indexed matching with an executable label filter. Acceptance certifies shape only. -/
def findEmbeddingShapeBy {v w e f : ℕ} (labelTest : G → H → Bool)
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Option (EmbeddingShape g h) :=
  (findEmbeddingShapeByReport labelTest g h config).result

/-- Indexed shape matching with generator labels returned as separate obligations. -/
def findEmbeddingShape {v w e f : ℕ}
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Option (EmbeddingShape g h) :=
  findEmbeddingShapeBy (fun _ _ => true) g h config

/-- Search and independently validate generator labels using a sound Boolean test. -/
def findEmbeddingByWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (r : G → H → Prop) (test : G → H → Bool)
    (sound : ∀ a b, test a b = true → r a b)
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) :
    Option {s : EmbeddingShape g h // s.LabelsRelated r} :=
  match findEmbeddingShapeByWith test left right g h config with
  | none => none
  | some s => s.checkLabels r test sound

/-- Indexed search returning a checked embedding and its proved generator relation. -/
def findEmbeddingBy {v w e f : ℕ} (r : G → H → Prop) (test : G → H → Bool)
    (sound : ∀ a b, test a b = true → r a b)
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) :
    Option {s : EmbeddingShape g h // s.LabelsRelated r} :=
  findEmbeddingByWith r test sound (.fin v e) (.fin w f) g h config

/-- Exact-label incidence matching for indexed finite graphs. -/
def findEmbedding [DecidableEq G] {v w e f : ℕ}
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph G (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) :
    Option {s : EmbeddingShape g h // s.LabelsRelated Eq} :=
  findEmbeddingBy Eq (fun a b => decide (a = b))
    (fun _ _ h => of_decide_eq_true h) g h config

/-- Search for at most `maxMatches` distinct incidence placements. Each restart has the
supplied step budget, so total edge/candidate attempts are bounded by their product.
The final checker validates every result; no enumeration-completeness claim is made. -/
def findEmbeddingShapesByWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (maxMatches : ℕ) (labelTest : G → H → Bool)
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) : List (EmbeddingShape g h) :=
  let rec collect : ℕ → List (EmbeddingShape g h) → List (EmbeddingShape g h)
    | 0, found => found.reverse
    | fuel + 1, found =>
        match (findEmbeddingShapeByReportWith labelTest left right g h config
          (fun s => !(found.any (fun t => s.samePlacement t)))).result with
        | none => found.reverse
        | some s => collect fuel (s :: found)
  collect maxMatches []

/-- Indexed bounded occurrence search, retaining distinct parallel-edge placements. -/
def findEmbeddingShapesBy {v w e f : ℕ} (maxMatches : ℕ) (labelTest : G → H → Bool)
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : List (EmbeddingShape g h) :=
  findEmbeddingShapesByWith maxMatches labelTest (.fin v e) (.fin w f) g h config

/-- Bounded occurrence search with the generator relation independently checked. -/
def findEmbeddingsByWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (maxMatches : ℕ) (r : G → H → Prop) (test : G → H → Bool)
    (sound : ∀ a b, test a b = true → r a b)
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) :
    List {s : EmbeddingShape g h // s.LabelsRelated r} :=
  (findEmbeddingShapesByWith maxMatches test left right g h config).filterMap
    (fun s => s.checkLabels r test sound)

/-- Indexed bounded search for embeddings with exact generator labels. -/
def findEmbeddings [DecidableEq G] {v w e f : ℕ} (maxMatches : ℕ)
    (g : Hypergraph G (Fin v) (Fin e) i j) (h : Hypergraph G (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) :
    List {s : EmbeddingShape g h // s.LabelsRelated Eq} :=
  findEmbeddingsByWith maxMatches Eq (fun a b => decide (a = b))
    (fun _ _ h => of_decide_eq_true h) (.fin v e) (.fin w f) g h config

end TensorLean.Hypergraph
