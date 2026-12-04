/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Adapter
public import TensorLean.Tactic.Rewrite
public meta import TensorLean.Tactic.RewriteData

/-!
# Automation through reflective client adapters

`tensor_quote using qleft, qright` exposes the APROP equation certified by two client
quotations. `tensor_client_rw h using P, qtarget, qlhs at lhs occurrence 0` proposes a
source sandwich at a selected graph occurrence, independently checks its entire original
graph, then replaces the client hole by its own relation `h`. The client rule need not
imply exact tensor equality. `← h`, `at rhs` and the omitted-side fallback are also supported.

Client syntax is supplied through semantic quotation certificates and a primitive denotation
bundle. Unsupported sandwich decompositions fail conservatively; compact contexts outside
this directed subfamily remain available to exact semantic APROP rewriting.
-/

public section

namespace TensorLean.Tactic

/-- Rewriting the right side transports the remaining goal through the symmetric step. -/
theorem clientRewriteRight {A R : Type*} [Semiring R] {d : Domain A}
    {D : ℕ → ℕ → Type*} {M : DiagramAdapter (R := R) d D} {n m : ℕ}
    {left right replacement : D n m} (step : M.Rel right replacement)
    (remaining : M.Rel left replacement) : M.Rel left right := remaining.trans step.symm

end TensorLean.Tactic

public meta section

namespace TensorLean.Tactic

open Lean Meta Elab Tactic

elab "tensor_quote" " using " left:term ", " right:term : tactic => withMainContext do
  let left ← Term.elabTerm left none
  let right ← Term.elabTerm right none
  let transfer ← mkAppM ``DiagramAdapter.equiv_of_quotes #[left, right]
  replaceMainGoal (← (← getMainGoal).apply transfer)

private def clientStep (primitives targetQuote lhsQuote rule : Expr)
    (occIndex : Nat) : TacticM Expr := do
  let targetType ← relationHead (← inferType targetQuote) #[``DiagramAdapter.Quote]
  let lhsType ← relationHead (← inferType lhsQuote) #[``DiagramAdapter.Quote]
  unless targetType.isAppOf ``DiagramAdapter.Quote &&
      lhsType.isAppOf ``DiagramAdapter.Quote do
    throwError "tensor_client_rw: expected semantic client quotation certificates"
  let targetArgs := targetType.getAppArgs
  let lhsArgs := lhsType.getAppArgs
  let model := targetArgs[targetArgs.size - 6]!
  let interpretation := targetArgs[targetArgs.size - 5]!
  let ruleType ← relationHead (← inferType rule) #[``DiagramAdapter.Rel]
  unless ruleType.isAppOf ``DiagramAdapter.Rel do
    throwError "tensor_client_rw: state the client rule with the selected adapter's Rel"
  let ruleArgs := ruleType.getAppArgs
  unless (← isDefEq model lhsArgs[lhsArgs.size - 6]!) &&
      (← isDefEq interpretation lhsArgs[lhsArgs.size - 5]!) &&
      (← isDefEq model ruleArgs[ruleArgs.size - 5]!) do
    throwError "tensor_client_rw: rule and quotations must use the same adapter and interpretation"
  unless ← isDefEq lhsArgs[lhsArgs.size - 2]! ruleArgs[ruleArgs.size - 2]! do
    throwError "tensor_client_rw: the pattern quotation must describe the rule's left endpoint"
  let modelType ← instantiateMVars (← inferType model)
  let modelArgs := modelType.getAppArgs
  let domain := modelArgs[modelArgs.size - 2]!
  let targetTerm := targetArgs.back!
  let lhsTerm := lhsArgs.back!
  let terms ← reifyMany #[targetTerm, lhsTerm]
  let target := terms[0]!
  let pattern := terms[1]!
  let search ← mkAppM ``sandwichSourceCandidate #[target.term, pattern.term, toExpr occIndex]
  if search.hasFVar || search.hasMVar then
    throwError "tensor_client_rw: graph execution needs concrete boundary sizes and permutations"
  let some (bypass, beforeSource, afterSource) ←
      unsafe evalExpr (checkMeta := false) (Option (Nat × String × String))
        (← inferType search) search |
    throwError "tensor_client_rw: unsupported sandwich at occurrence {occIndex}"
  let beforeTarget ← mkAppM ``Nat.add #[toExpr bypass, pattern.source]
  let afterSourceSize ← mkAppM ``Nat.add #[toExpr bypass, pattern.target]
  let before ← elabDiscrete beforeSource
    (discreteType target.atoms.size target.source beforeTarget)
  let after ← elabDiscrete afterSource
    (discreteType target.atoms.size afterSourceSize target.target)
  let before ← mkAppM ``AProp.mapLabels #[target.labels, before]
  let after ← mkAppM ``AProp.mapLabels #[target.labels, after]
  let labelType := (← whnf (← inferType targetTerm)).getAppArgs[0]!
  let surrounding ← mkAppOptM ``AProp.SandwichContext.mk
    #[some labelType, some target.source, some target.target, some pattern.source,
      some pattern.target, some (toExpr bypass), some before, some after]
  let original ← mkAppM ``AProp.SandwichContext.plug #[surrounding, lhsTerm]
  let originalPair ← reifyMany #[targetTerm, original]
  let hd ← wellFormedProof domain
  let certificate ← checkedPairProof domain interpretation hd originalPair[0]! originalPair[1]!
  mkAppM ``DiagramAdapter.DenotationData.rewrite_sandwich
    #[primitives, surrounding, targetQuote, lhsQuote, certificate, rule]

syntax (name := tensorClientRewrite) "tensor_client_rw " ("← ")? term
  " using " term ", " term ", " term (" at " (ident <|> "lhs" <|> "rhs"))?
  (" occurrence " num)? : tactic

@[tactic tensorClientRewrite]
def elabTensorClientRewrite : Lean.Elab.Tactic.Tactic := fun stx => withMainContext do
    let primitives ← Term.elabTerm stx[4] none
    let targetQuote ← Term.elabTerm stx[6] none
    let lhsQuote ← Term.elabTerm stx[8] none
    let rule ← Term.elabTerm stx[2] none
    let rule ← if stx[1].getNumArgs > 0 then
        mkAppM ``DiagramAdapter.Rel.symm #[rule] else pure rule
    let occIndex := (occurrenceNumber? stx[10]).getD 0
    let step ← clientStep primitives targetQuote lhsQuote rule occIndex
    let goal ← getMainGoal
    let original ← relationHead (← goal.getType) #[``DiagramAdapter.Rel]
    unless original.isAppOf ``DiagramAdapter.Rel do
      throwError "tensor_client_rw: expected a goal stated with the adapter's Rel"
    let originalArgs := original.getAppArgs
    let stepType ← relationHead (← inferType step) #[``DiagramAdapter.Rel]
    let stepArgs := stepType.getAppArgs
    unless ← isDefEq originalArgs[originalArgs.size - 5]! stepArgs[stepArgs.size - 5]! do
      throwError "tensor_client_rw: the quoted client and goal must use the same adapter"
    let applySide (right : Bool) : TacticM (List MVarId) := do
      let oldLeft := originalArgs[originalArgs.size - 2]!
      let oldRight := originalArgs.back!
      let selected := if right then oldRight else oldLeft
      unless ← isDefEq selected stepArgs[stepArgs.size - 2]! do
        throwError "tensor_client_rw: target quotation must describe the selected side"
      let replacement := stepArgs.back!
      let left := if right then oldLeft else replacement
      let rightTerm := if right then replacement else oldRight
      let next ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``DiagramAdapter.Rel
        #[originalArgs[originalArgs.size - 5]!, left, rightTerm])
      let proof ← if right then mkAppM ``clientRewriteRight #[step, next]
        else mkAppM ``DiagramAdapter.Rel.trans #[step, next]
      goal.assign proof
      return [next.mvarId!]
    let side := if stx[9].getNumArgs > 0 then some (sideName stx[9]) else none
    let goals ← match side with
      | some `lhs => applySide false
      | some `rhs => applySide true
      | some _ => throwError "tensor_client_rw: side must be lhs or rhs"
      | none =>
          let saved ← saveState
          try applySide false
          catch _ => saved.restore; applySide true
    replaceMainGoal goals

end TensorLean.Tactic
