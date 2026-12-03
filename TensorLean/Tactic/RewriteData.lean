/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.Reify
public import TensorLean.AProp.Rewriting
public import TensorLean.AProp.Permutation

/-!
# Rewrite proposals and independent supplied-map checking

Native search proposes readable syntax and finite occurrence/reconstruction maps. The kernel
does not repeat matching or reconstruction search: it checks the selected embedding, cuts and
certifies that occurrence's complete context, and checks both reconstruction isomorphisms.
Strings serve only as untrusted syntax proposals; the checker consumes the elaborated terms.
-/

@[expose] public section

namespace TensorLean.Tactic

open TensorLean Hypergraph

/-- Render closed discrete syntax as a readable Lean constructor expression. The resulting
source remains untrusted and is independently elaborated and graph-checked by the tactics. -/
def renderDiscrete {atomCount : ℕ} : {n m : ℕ} → AProp (Fin atomCount) n m → String
  | _, _, .identity n => s!"(TensorLean.AProp.identity {n})"
  | _, _, .swap n m => s!"(TensorLean.AProp.swap {n} {m})"
  | _, _, .cup n => s!"(TensorLean.AProp.cup {n})"
  | _, _, .cap n => s!"(TensorLean.AProp.cap {n})"
  | _, _, @AProp.compose _ n middle k t s =>
      s!"(TensorLean.AProp.compose (n := {n}) (m := {middle}) (k := {k}) " ++
        s!"{renderDiscrete t} {renderDiscrete s})"
  | _, _, @AProp.stack _ n m p q t s =>
      s!"(TensorLean.AProp.stack (n := {n}) (m := {m}) (p := {p}) (q := {q}) " ++
        s!"{renderDiscrete t} {renderDiscrete s})"
  | _, _, .generator g n m =>
      s!"(TensorLean.AProp.generator (⟨{g.val}, by decide +kernel⟩ : Fin {atomCount}) {n} {m})"
  | n, _, .permutation ports =>
      let order := List.ofFn fun j => (ports.symm j).val
      s!"((TensorLean.AProp.permutationOfList (G := Fin {atomCount}) {n} " ++
        s!"{reprStr order}).get (by decide +kernel))"

/-- Merge identity blocks before using the native zero-wire stack proposal. -/
def cleanupStack {G : Type*} {n m p q : ℕ}
    (left : AProp G n m) (right : AProp G p q) : AProp G (n + p) (m + q) :=
  match left, right with
  | .identity n, .identity p => .identity (n + p)
  | left, right => AProp.Reconstruction.smartStack left right

/-- Total source-style syntax cleanup. Units and identity blocks are simplified recursively;
nonzero cups/caps and their closed loops are retained. This produces a proposal only. -/
def cleanupSyntax {G : Type*} : {n m : ℕ} → AProp G n m → AProp G n m
  | _, _, .compose t s => AProp.Reconstruction.smartCompose (cleanupSyntax t) (cleanupSyntax s)
  | _, _, .stack t s => cleanupStack (cleanupSyntax t) (cleanupSyntax s)
  | _, _, .swap 0 m => (AProp.identity (G := G) m).cast (Nat.zero_add m).symm rfl
  | _, _, .swap n 0 => (AProp.identity (G := G) n).cast rfl (Nat.zero_add n).symm
  | _, _, .cup 0 => .identity 0
  | _, _, .cap 0 => .identity 0
  | _, _, .permutation ports => AProp.Reconstruction.smartPermutation ports
  | _, _, t => t

/-- Render the total syntax cleanup proposal; complete graph checking supplies its proof. -/
def cleanupCandidate {atomCount n m : ℕ} (t : AProp (Fin atomCount) n m) : Option String :=
  some (renderDiscrete (cleanupSyntax t))

/-- Serialized search output. The six maps are read relative to the graphs' explicit
traversal lists; source strings have no role in the mathematical acceptance predicate. -/
structure RewriteCandidate where
  contextSource : String
  resultSource : String
  occurrenceVertices : List ℕ
  occurrenceEdges : List ℕ
  contextVertices : List ℕ
  contextEdges : List ℕ
  resultVertices : List ℕ
  resultEdges : List ℕ
  deriving Inhabited, Repr

/-- Search and render a typed replacement proposal, retaining every map needed for an
independent occurrence-specific context and reconstruction check. -/
def rewriteCandidate {atomCount n m i j : ℕ}
    (target : AProp (Fin atomCount) n m) (lhs rhs : AProp (Fin atomCount) i j)
    (occurrence : ℕ) : Option RewriteCandidate :=
  match AProp.rewrite target lhs rhs occurrence with
  | none => none
  | some r =>
      let pattern := lhs.toGraph
      let host := target.toGraph
      let contextGraph := r.contextTerm.toGraph
      let resultGraph := r.term.toGraph
      let replacement := r.decomposition.replace rhs.toGraph
      some {
        contextSource := renderDiscrete r.contextTerm
        resultSource := renderDiscrete r.term
        occurrenceVertices := pattern.order.vertices.map fun v =>
          host.order.vertices.idxOf (r.decomposition.occurrence.vertices v)
        occurrenceEdges := pattern.order.edges.map fun e =>
          host.order.edges.idxOf (r.decomposition.occurrence.edges e)
        contextVertices := r.decomposition.context.order.vertices.map fun v =>
          contextGraph.order.vertices.idxOf (r.contextReconstruction.iso.vertices v)
        contextEdges := r.decomposition.context.order.edges.map fun e =>
          contextGraph.order.edges.idxOf (r.contextReconstruction.iso.edges e)
        resultVertices := replacement.order.vertices.map fun v =>
          resultGraph.order.vertices.idxOf (r.resultReconstruction.iso.vertices v)
        resultEdges := replacement.order.edges.map fun e =>
          resultGraph.order.edges.idxOf (r.resultReconstruction.iso.edges e) }

/-- Propose a directed source sandwich around a selected occurrence. Reconstructing its
two individual surrounds does not certify the whole original target; generic client tactics
must independently check the target against the proposed original sandwich. -/
def sandwichSourceCandidate {atomCount n m i j : ℕ}
    (target : AProp (Fin atomCount) n m) (lhs : AProp (Fin atomCount) i j)
    (occurrence : ℕ) : Option (ℕ × String × String) :=
  match GraphRewrite.decompose lhs.toGraph target.toGraph occurrence with
  | none => none
  | some decomposition =>
      match Hypergraph.Decomposition.sandwichCandidate target.toGraph lhs.toGraph
          decomposition.occurrence with
      | none => none
      | some candidate =>
          match AProp.reconstructSandwich candidate with
          | none => none
          | some surrounds => some (surrounds.context.bypass,
              renderDiscrete surrounds.context.before, renderDiscrete surrounds.context.after)

/-- Recheck one selected occurrence from explicit vertex/edge positions. Out-of-range
indices and malformed list lengths are rejected before the complete incidence check. -/
def checkEmbeddingIndices {G H : Type*} {i j n m : ℕ}
    (pattern : FiniteGraph G i j) (host : FiniteGraph H n m)
    (vertices edges : List ℕ) : Option (EmbeddingShape pattern.graph host.graph) := do
  if vertices.length ≠ pattern.order.vertices.length ∨
      edges.length ≠ pattern.order.edges.length then none
  else do
    let vertexImages ← vertices.mapM (host.order.vertices[·]?)
    let edgeImages ← edges.mapM (host.order.edges[·]?)
    let vs ← (⊥ : pattern.Vertex ≃. host.Vertex).insertPairs
      (pattern.order.vertices.zip vertexImages)
    let es ← (⊥ : pattern.Edge ≃. host.Edge).insertPairs
      (pattern.order.edges.zip edgeImages)
    checkEmbeddingShape pattern.graph host.graph vs es

/-- Recheck a complete graph isomorphism using supplied position lists, never an
isomorphism candidate search. Boundary order, labels and every incidence remain checked. -/
def checkGraphIndices {G : Type*} [DecidableEq G] {n m : ℕ}
    (left right : FiniteGraph G n m) (vertices edges : List ℕ) :
    Option (Iso left.graph right.graph) := do
  if vertices.length ≠ left.order.vertices.length ∨ edges.length ≠ left.order.edges.length then
    none
  else do
    let vertexImages ← vertices.mapM (right.order.vertices[·]?)
    let edgeImages ← edges.mapM (right.order.edges[·]?)
    let vs ← (⊥ : left.Vertex ≃. right.Vertex).insertPairs
      (left.order.vertices.zip vertexImages)
    let es ← (⊥ : left.Edge ≃. right.Edge).insertPairs
      (left.order.edges.zip edgeImages)
    checkIso left.graph right.graph vs es

/-- Check a proposed rewrite without replaying matching or reconstruction search. The
canonical cut checker still certifies the entire host and alignment with the supplied
occurrence. Reconstruction certificates are built only after their explicit isos pass. -/
def checkRewriteCandidate {G : Type*} [DecidableEq G] {n m i j : ℕ}
    (target : AProp G n m) (lhs rhs : AProp G i j)
    (contextCandidate : AProp G (n + j) (m + i)) (resultCandidate : AProp G n m)
    (candidate : RewriteCandidate) : Option (AProp.RewriteResult target lhs rhs) :=
  match checkEmbeddingIndices lhs.toGraph target.toGraph
      candidate.occurrenceVertices candidate.occurrenceEdges with
  | none => none
  | some occurrence =>
      match GraphRewrite.decomposeAt lhs.toGraph target.toGraph occurrence with
      | none => none
      | some decomposition =>
          match checkGraphIndices decomposition.context contextCandidate.toGraph
              candidate.contextVertices candidate.contextEdges with
          | none => none
          | some contextIso =>
              match checkGraphIndices (decomposition.replace rhs.toGraph) resultCandidate.toGraph
                  candidate.resultVertices candidate.resultEdges with
              | none => none
              | some resultIso => some {
                  decomposition := decomposition
                  contextReconstruction := ⟨contextCandidate, contextIso⟩
                  resultReconstruction := ⟨resultCandidate, resultIso⟩ }

/-- Accepted supplied-map checking retains the actual elaborated replacement candidate. -/
theorem checkRewriteCandidate_term {G : Type*} [DecidableEq G] {n m i j : ℕ}
    {target : AProp G n m} {lhs rhs : AProp G i j}
    {contextCandidate : AProp G (n + j) (m + i)} {resultCandidate : AProp G n m}
    {candidate : RewriteCandidate} {r : AProp.RewriteResult target lhs rhs}
    (accepted : checkRewriteCandidate target lhs rhs contextCandidate resultCandidate candidate =
      some r) : r.term = resultCandidate := by
  unfold checkRewriteCandidate at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · split at accepted
      · cases accepted
      · split at accepted
        · cases accepted
        · cases accepted
          rfl

/-- The checked replacement preserves direct tensor semantics under its proved local rule. -/
theorem checkRewriteCandidate_sound {G A R : Type*} [DecidableEq G] [DecidableEq A]
    [CommSemiring R] {n m i j : ℕ}
    (target : AProp G n m) (lhs rhs : AProp G i j)
    (contextCandidate : AProp G (n + j) (m + i)) (resultCandidate : AProp G n m)
    (candidate : RewriteCandidate)
    (accepted : (checkRewriteCandidate target lhs rhs contextCandidate resultCandidate
      candidate).isSome = true)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (rule : AProp.SemanticEq d I lhs rhs) : AProp.SemanticEq d I target resultCandidate := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp accepted
  have result := r.semanticEq d hd I rule
  rwa [checkRewriteCandidate_term hr] at result

/-- Checked discrete rewrites transport back to arbitrary mathematical labels without
requiring executable label equality or full tensor equality decisions. -/
theorem checkRewriteCandidate_mapLabels {G H A R : Type*} [DecidableEq H] [DecidableEq A]
    [CommSemiring R] {n m i j : ℕ}
    (target : AProp H n m) (lhs rhs : AProp H i j)
    (contextCandidate : AProp H (n + j) (m + i)) (resultCandidate : AProp H n m)
    (candidate : RewriteCandidate)
    (accepted : (checkRewriteCandidate target lhs rhs contextCandidate resultCandidate
      candidate).isSome = true)
    (labels : H → G) (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R)
    (rule : AProp.SemanticEq d I (lhs.mapLabels labels) (rhs.mapLabels labels)) :
    AProp.SemanticEq d I (target.mapLabels labels) (resultCandidate.mapLabels labels) := by
  have rule' : AProp.SemanticEq d (fun h => I (labels h)) lhs rhs := by
    simpa only [AProp.SemanticEq, AProp.eval_mapLabels] using rule
  simpa only [AProp.SemanticEq, AProp.eval_mapLabels] using
    checkRewriteCandidate_sound target lhs rhs contextCandidate resultCandidate candidate
      accepted d hd (fun h => I (labels h)) rule'

end TensorLean.Tactic
