/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Checked
public meta import TensorLean.AProp.Checked
public import Lean

/-!
# Discrete reflection of typed diagrams

The search engine sees finite atom indices, never evaluates a generator label and never
decides equality of its tensor interpretation. Its output is a pair of ordinary index lists;
the kernel checks those maps through the complete graph checker. The shared label table is
transported back using `mapLabels`, with definitional reconstruction checked by the kernel.
-/

@[expose] public section

namespace TensorLean.Tactic

open TensorLean Hypergraph

/-- Recheck one explicit pair of vertex/edge index lists against the complete graph. -/
def checkIndices {G : Type*} [DecidableEq G] {n m : ℕ}
    (left right : AProp G n m) (vertices edges : List ℕ) :
    Option (Iso left.toGraph.graph right.toGraph.graph) := do
  let p := left.toGraph
  let q := right.toGraph
  let vs ← (⊥ : p.Vertex ≃. q.Vertex).insertPairs
    (p.order.vertices.zip (vertices.filterMap (q.order.vertices[·]?)))
  let es ← (⊥ : p.Edge ≃. q.Edge).insertPairs
    (p.order.edges.zip (edges.filterMap (q.order.edges[·]?)))
  checkIso p.graph q.graph vs es

/-- Untrusted candidate search returns only explicit finite map data. -/
def candidateIndices {G : Type*} [DecidableEq G] {n m : ℕ}
    (left right : AProp G n m) : Option (List ℕ × List ℕ) := do
  let p := left.toGraph
  let q := right.toGraph
  let iso ← findIsoWith p.order q.order p.graph q.graph
  return (p.order.vertices.map fun v => q.order.vertices.idxOf (iso.vertices v),
    p.order.edges.map fun e => q.order.edges.idxOf (iso.edges e))

/-- A successful supplied-map check proves direct semantic equality, under exactly the
duplicate-free selected-domain premise required by the graph/direct bridge. -/
theorem checkIndices_sound {G A R : Type*} [DecidableEq G] [DecidableEq A]
    [CommSemiring R] {n m : ℕ} (left right : AProp G n m) (vertices edges : List ℕ)
    (accepted : (checkIndices left right vertices edges).isSome = true)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    AProp.SemanticEq d I left right := by
  obtain ⟨iso, _⟩ := Option.isSome_iff_exists.mp accepted
  intro v w hv hw
  have hl := AProp.toGraph_toTensor d hd I left v w hv hw
  have hr := AProp.toGraph_toTensor d hd I right v w hv hw
  have hi := congrFun (congrFun (iso.toTensor_eq d I) v) w
  exact hl.symm.trans (hi.symm.trans hr)

/-- Relabelling a checked discrete proof works for arbitrary, even noncomputable labels. -/
theorem checkIndices_mapLabels {G H A R : Type*} [DecidableEq H] [DecidableEq A]
    [CommSemiring R] {n m : ℕ} (left right : AProp H n m) (vertices edges : List ℕ)
    (accepted : (checkIndices left right vertices edges).isSome = true)
    (labels : H → G) (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) :
    AProp.SemanticEq d I (left.mapLabels labels) (right.mapLabels labels) := by
  simpa only [AProp.SemanticEq, AProp.eval_mapLabels] using
    checkIndices_sound left right vertices edges accepted d hd (fun h => I (labels h))

end TensorLean.Tactic

public meta section

namespace TensorLean.Tactic

open Lean Meta

/-- One quotation sharing an explicit table of unevaluated Lean label expressions. -/
structure Reified where
  original : Expr
  term : Expr
  labels : Expr
  atoms : Array Expr
  source : Expr
  target : Expr
  deriving Inhabited

/-- Inspect constructors while treating generator labels as opaque mathematical data. -/
partial def collectAtoms (term : Expr) (atoms : Array Expr) : MetaM (Array Expr) := do
  let term ← whnf term
  let args := term.getAppArgs
  match term.getAppFn.constName? with
  | some ``AProp.generator =>
      let label := args[1]!
      for atom in atoms do
        if ← withNewMCtxDepth <| isDefEq atom label then return atoms
      return atoms.push label
  | some ``AProp.compose | some ``AProp.stack =>
      let atoms ← collectAtoms args[args.size - 2]! atoms
      collectAtoms args.back! atoms
  | some ``AProp.identity | some ``AProp.swap | some ``AProp.cup | some ``AProp.cap |
      some ``AProp.permutation => return atoms
  | _ => throwError "tensor reflection: expected visible APROP constructors, got{indentExpr term}"

def labelIndex (atoms : Array Expr) (label : Expr) : MetaM Nat := do
  for i in [:atoms.size] do
    if ← withNewMCtxDepth <| isDefEq atoms[i]! label then return i
  throwError "tensor reflection: internal label-table mismatch"

def indexExpr (size index : Nat) : MetaM Expr := do
  let bound := mkNatLit size
  let value := mkNatLit index
  let proof ← mkDecideProof (← mkLT value bound)
  return mkApp3 (mkConst ``Fin.mk) bound value proof

partial def discreteTerm (term : Expr) (atoms : Array Expr) : MetaM Expr := do
  let term ← whnf term
  let args := term.getAppArgs
  let labelType := mkApp (mkConst ``Fin) (mkNatLit atoms.size)
  let some name := term.getAppFn.constName? |
    throwError "tensor reflection: unsupported APROP expression"
  if name == ``AProp.generator then
    return ← mkAppOptM name #[some labelType,
      some (← indexExpr atoms.size (← labelIndex atoms args[1]!)), some args[2]!, some args[3]!]
  if name == ``AProp.compose || name == ``AProp.stack then
    let left ← discreteTerm args[args.size - 2]! atoms
    let right ← discreteTerm args.back! atoms
    return ← mkAppM name #[left, right]
  let levels := term.getAppFn.constLevels!
  let constant := mkConst name (levels.map fun _ => .zero)
  let mapped := args.set! 0 labelType
  return mkAppN constant mapped

/-- Quote several diagrams with one shared finite table. Generator terms themselves are
not executed. Every returned `mapLabels` reconstruction must be definitionally equal. -/
def reifyMany (terms : Array Expr) : MetaM (Array Reified) := do
  if terms.isEmpty then return #[]
  let firstType ← whnf (← inferType terms[0]!)
  unless firstType.isAppOfArity ``AProp 3 do
    throwError "tensor reflection: expected an APROP term"
  let generatorType := firstType.getAppArgs[0]!
  let mut atoms := #[]
  for term in terms do atoms ← collectAtoms term atoms
  let discreteType := mkApp (mkConst ``Fin) (mkNatLit atoms.size)
  let table ← mkListLit generatorType atoms.toList
  let labels ← withLocalDeclD `i discreteType fun i => do
    mkLambdaFVars #[i] (← mkAppM ``List.get #[table, i])
  terms.mapM fun original => do
    let type ← whnf (← inferType original)
    let args := type.getAppArgs
    let term ← discreteTerm original atoms
    let reconstructed ← mkAppM ``AProp.mapLabels #[labels, term]
    unless ← isDefEq original reconstructed do
      throwError "tensor reflection: label-table reconstruction failed"
    return { original, term, labels, atoms, source := args[1]!, target := args[2]! }

end TensorLean.Tactic
