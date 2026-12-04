/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.Rewrite

/-!
# Rewriting inside an explicit syntax context

`tensor_subst h at lhs` applies a proved rule to an actual APROP subterm. It uses only
composition/stacking congruence, so symbolic arities and raw selected domains are allowed.
This complements graph-occurrence rewriting when automatic context reconstruction is
unsupported. Its optional occurrence counts matching syntax nodes in preorder, not graph
placements. Structural reshaping can be proved separately with `tensor_smc`.
-/

public meta section

namespace TensorLean.Tactic

open Lean Meta Elab Tactic

private structure CongruenceStep where
  term : Expr
  proof : Expr

private def semanticRefl (context : SemanticGoal) (term : Expr) : MetaM Expr :=
  mkAppM ``AProp.SemanticEq.refl #[context.domain, context.interpretation, term]

private partial def findCongruenceStep (context : SemanticGoal)
    (pattern replacement rule term : Expr) (remaining : Nat) :
    MetaM (Nat × Option CongruenceStep) := withIncRecDepth do
  let mut remaining := remaining
  if ← withNewMCtxDepth <| isDefEq term pattern then
    if remaining == 0 then return (0, some ⟨replacement, rule⟩)
    remaining := remaining - 1
  let unfolded ← whnf term
  let args := unfolded.getAppArgs
  let name := unfolded.getAppFn.constName?
  unless name == some ``AProp.compose || name == some ``AProp.stack do
    return (remaining, none)
  let first := args[args.size - 2]!
  let second := args.back!
  let (afterFirst, changed) ← findCongruenceStep context pattern replacement rule first remaining
  let constructor := if name == some ``AProp.compose then ``AProp.compose else ``AProp.stack
  let congruence := if name == some ``AProp.compose then ``AProp.SemanticEq.compose
    else ``AProp.SemanticEq.stack
  if let some changed := changed then
    let result ← mkAppM constructor #[changed.term, second]
    let proof ← mkAppM congruence #[changed.proof, ← semanticRefl context second]
    return (afterFirst, some ⟨result, proof⟩)
  let (afterSecond, changed) ← findCongruenceStep context pattern replacement rule second afterFirst
  if let some changed := changed then
    let result ← mkAppM constructor #[first, changed.term]
    let proof ← mkAppM congruence #[← semanticRefl context first, changed.proof]
    return (afterSecond, some ⟨result, proof⟩)
  return (afterSecond, none)

private def substituteSide (context : SemanticGoal) (rule : Expr) (right : Bool)
    (index : Nat) : TacticM MVarId := context.goal.withContext do
  let args := (← relationHead (← inferType rule)).getAppArgs
  unless (← isDefEq args[args.size - 4]! context.domain) &&
      (← isDefEq args[args.size - 3]! context.interpretation) do
    throwError "tensor_subst: rule and goal must use the same domain and interpretation"
  let target := if right then context.right else context.left
  let (_, step) ← findCongruenceStep context args[args.size - 2]! args.back! rule target index
  let some step := step | throwError "tensor_subst: no matching syntax occurrence {index}"
  replaceBySemanticStep context step.term step.proof right

syntax (name := tensorSubstitute) "tensor_subst " ("← ")? term
  (" at " (ident <|> "lhs" <|> "rhs"))? (" occurrence " num)? : tactic

@[tactic tensorSubstitute]
def elabTensorSubstitute : Lean.Elab.Tactic.Tactic := fun stx => withMainContext do
  let context ← semanticGoal (← getMainGoal)
  let rule ← semanticRule stx[2] (stx[1].getNumArgs > 0)
  let index := (occurrenceNumber? stx[4]).getD 0
  let side := if stx[3].getNumArgs > 0 then some (sideName stx[3]) else none
  let goal ← match side with
    | some `lhs => substituteSide context rule false index
    | some `rhs => substituteSide context rule true index
    | some _ => throwError "tensor_subst: side must be lhs or rhs"
    | none =>
        let saved ← saveState
        try substituteSide context rule false index
        catch _ => saved.restore; substituteSide context rule true index
  replaceMainGoal [goal]

end TensorLean.Tactic
