/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.Reify
public meta import TensorLean.Tactic.Reify
public import TensorLean.Tactic.RewriteData
public meta import TensorLean.Tactic.RewriteData

/-!
# Checked structural diagram automation

`tensor_smc` quotes visible APROP constructors into a shared finite atom table, searches for
a graph isomorphism and submits only the resulting maps to the kernel checker. Arbitrary
generator parameters remain opaque. `tensor_clean lhs` and `tensor_clean rhs` propose a
source-style syntax cleanup, recheck its entire graph and replace just that side of the goal.
-/

public meta section

namespace TensorLean.Tactic

open Lean Meta Elab Tactic

/-- The semantic goal selected after exposing the generated theory's quotient model. -/
structure SemanticGoal where
  goal : MVarId
  domain : Expr
  interpretation : Expr
  left : Expr
  right : Expr
  signature : Option Expr := none

/-- Remove metadata and definitional wrappers, stopping at the intended relation head
before its scalar semantics is unfolded. This performs no semantic decision. -/
partial def relationHead (type : Expr) (extraHeads : Array Name := #[]) : MetaM Expr :=
    withIncRecDepth do
  let type := (← instantiateMVars type).consumeMData
  let type := mkAppN type.getAppFn.consumeMData type.getAppArgs |>.headBeta.consumeMData
  if type.isAppOf ``AProp.SemanticEq || type.isAppOf `TensorLean.Theory.Equivalent ||
      extraHeads.any type.isAppOf then
    return type
  if let .letE _ _ value body _ := type then
    return ← relationHead (body.instantiate1 value) extraHeads
  if let .fvar id := type.getAppFn then
    if let some value := (← id.getDecl).value? then
      return ← relationHead (mkAppN value type.getAppArgs) extraHeads
  if let some unfolded ← unfoldDefinition? type then
    if unfolded != type then return ← relationHead unfolded extraHeads
  return type

/-- Inspect a known relation after removing elaborator metadata and definitionally equal
wrappers, stopping before the semantic relation itself is unfolded into its implementation. -/
def semanticGoal (goal : MVarId) : MetaM SemanticGoal := goal.withContext do
  let type ← relationHead (← goal.getType)
  let args := type.getAppArgs
  if type.isAppOf ``AProp.SemanticEq then
    return {
      goal := goal
      domain := args[args.size - 4]!
      interpretation := args[args.size - 3]!
      left := args[args.size - 2]!
      right := args.back! }
  if type.isAppOf `TensorLean.Theory.Equivalent then
    let d := args[args.size - 6]!
    let sig := args[args.size - 5]!
    let left := args[args.size - 2]!
    let right := args.back!
    return {
      goal := goal
      domain := d
      interpretation := ← mkAppM `TensorLean.Theory.interpretation #[d, sig]
      left := left
      right := right
      signature := some sig }
  throwError "tensor automation: expected AProp.SemanticEq or Theory.Equivalent"

/-- Keep transformed goals in the relation selected by the original caller. -/
def SemanticGoal.goalType (context : SemanticGoal) (left right : Expr) : MetaM Expr := do
  if let some sig := context.signature then
    mkAppM `TensorLean.Theory.Equivalent #[context.domain, sig, left, right]
  else mkAppM ``AProp.SemanticEq #[context.domain, context.interpretation, left, right]

/-- Pass a source-theory proof to its constructed tensor model only inside proof generation. -/
def SemanticGoal.toSemantic (context : SemanticGoal) (left right proof : Expr) : MetaM Expr := do
  if let some sig := context.signature then
    let iff ← mkAppM `TensorLean.Theory.equivalent_iff_semanticEq
      #[context.domain, sig, left, right]
    mkAppM ``Iff.mp #[iff, proof]
  else return proof

/-- Reflect a model proof to the original generated-theory goal without exposing quotient
scalars or changing its user-visible relation. -/
def SemanticGoal.fromSemantic (context : SemanticGoal) (left right proof : Expr) : MetaM Expr := do
  if let some sig := context.signature then
    let iff ← mkAppM `TensorLean.Theory.equivalent_iff_semanticEq
      #[context.domain, sig, left, right]
    mkAppM ``Iff.mpr #[iff, proof]
  else return proof

/-- Find the selected-domain premise locally, or prove a concrete no-duplicates list by
ordinary simplification. This does not assume a complete enumeration of the carrier. -/
def wellFormedProof (d : Expr) : TacticM Expr := do
  let type ← mkAppM ``Domain.WellFormed #[d]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if ← isDefEq decl.type type then return decl.toExpr
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  let goals ← getGoals
  try
    setGoals [proof.mvarId!]
    evalTactic (← `(tactic| first | assumption | simp [Domain.WellFormed]))
    unless (← getGoals).isEmpty do
      throwError "tensor automation requires a proof that the selected domain is WellFormed"
    instantiateMVars proof
  finally setGoals goals

/-- Prove a closed checker proposition by ordinary kernel reduction and cache its checked
auxiliary theorem. Failure is reported before the surrounding tactic can close its goal. -/
def kernelDecideProof (proposition : Expr) : MetaM Expr := do
  let proof ← mkDecideProof proposition
  let name ← withOptions (Elab.async.set · false) <| mkAuxLemma [] proposition proof
  return mkConst name

/-- Search proposes only map data. An immediately kernel-checked auxiliary lemma certifies
the explicit-map check, so rejection remains catchable within ordinary tactic control. -/
def checkedPairProof (d I hd : Expr) (left right : Reified) : MetaM Expr := do
  let search ← mkAppM ``candidateIndices #[left.term, right.term]
  if search.hasFVar || search.hasMVar then
    throwError "tensor reflection: graph execution needs concrete boundary sizes and permutations"
  let some (vertices, edges) ←
      unsafe evalExpr (checkMeta := false) (Option (List Nat × List Nat)) (← inferType search) search |
    throwError "tensor_smc: no checked graph isomorphism found"
  let vertices := toExpr vertices
  let edges := toExpr edges
  let check ← mkAppM ``checkIndices #[left.term, right.term, vertices, edges]
  let accepted ← mkAppM ``Option.isSome #[check]
  let proposition ← mkEq accepted (mkConst ``Bool.true)
  let proof ← kernelDecideProof proposition
  mkAppM ``checkIndices_mapLabels
    #[left.term, right.term, vertices, edges, proof, left.labels, d, hd, I]

/-- Prove a direct semantic equation by one complete supplied-map check. -/
def solveSemantic (context : SemanticGoal) : TacticM Unit := context.goal.withContext do
  if ← isDefEq context.left context.right then
    let proof ← mkAppM ``AProp.SemanticEq.refl
      #[context.domain, context.interpretation, context.left]
    context.goal.assign (← context.fromSemantic context.left context.right proof)
    return
  let hd ← wellFormedProof context.domain
  let terms ← reifyMany #[context.left, context.right]
  let proof ← checkedPairProof context.domain context.interpretation hd terms[0]! terms[1]!
  context.goal.assign (← context.fromSemantic context.left context.right proof)

/-- Replace one side by a proved semantic step and retain the caller's selected relation.
The step is oriented from the original side to its replacement on either side. -/
def replaceBySemanticStep (context : SemanticGoal) (replacement step : Expr) (right : Bool) :
    TacticM MVarId := context.goal.withContext do
  let left := if right then context.left else replacement
  let rightTerm := if right then replacement else context.right
  let next ← mkFreshExprSyntheticOpaqueMVar (← context.goalType left rightTerm)
  let nextSemantic ← context.toSemantic left rightTerm next
  let proof ← if right then
      mkAppM ``AProp.SemanticEq.trans
        #[nextSemantic, ← mkAppM ``AProp.SemanticEq.symm #[step]]
    else mkAppM ``AProp.SemanticEq.trans #[step, nextSemantic]
  context.goal.assign (← context.fromSemantic context.left context.right proof)
  return next.mvarId!

/-- Elaborate the total syntax cleanup proposal and independently certify its entire graph. -/
def cleanSide (context : SemanticGoal) (right : Bool) : TacticM MVarId := context.goal.withContext do
  let original := if right then context.right else context.left
  let quoted := (← reifyMany #[original])[0]!
  let computation ← mkAppM ``cleanupCandidate #[quoted.term]
  if computation.hasFVar || computation.hasMVar then
    throwError "tensor_clean: graph execution needs concrete boundary sizes and permutations"
  let some source ← unsafe evalExpr (checkMeta := false) (Option String)
      (← inferType computation) computation |
    throwError "tensor_clean: no cleanup proposal"
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term source
  let candidate ← Term.elabTermEnsuringType stx (← inferType quoted.term)
  Term.synthesizeSyntheticMVarsNoPostponing
  let candidate ← instantiateMVars candidate
  let replacement ← mkAppM ``AProp.mapLabels #[quoted.labels, candidate]
  if ← isDefEq original replacement then return context.goal
  let hd ← wellFormedProof context.domain
  let quotedCandidate := { quoted with original := replacement, term := candidate }
  let step ← checkedPairProof context.domain context.interpretation hd quoted quotedCandidate
  replaceBySemanticStep context replacement step right

elab "tensor_smc" : tactic => do
  let context ← semanticGoal (← getMainGoal)
  solveSemantic context
  replaceMainGoal []

syntax (name := tensorClean) "tensor_clean" : tactic
syntax (name := tensorCleanLeft) "tensor_clean" " lhs" : tactic
syntax (name := tensorCleanRight) "tensor_clean" " rhs" : tactic

elab_rules : tactic
  | `(tactic| tensor_clean lhs) => do
    let context ← semanticGoal (← getMainGoal)
    let goal ← cleanSide context false
    replaceMainGoal [goal]
  | `(tactic| tensor_clean rhs) => do
    let context ← semanticGoal (← getMainGoal)
    let goal ← cleanSide context true
    replaceMainGoal [goal]
  | `(tactic| tensor_clean) => do
    let context ← semanticGoal (← getMainGoal)
    let left ← cleanSide context false
    let context ← semanticGoal left
    let goal ← cleanSide context true
    replaceMainGoal [goal]

end TensorLean.Tactic
