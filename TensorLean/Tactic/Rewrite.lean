/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.SMC
public import TensorLean.Tactic.RewriteData
public meta import TensorLean.Tactic.RewriteData

/-!
# Checked rule rewriting at graph occurrences

`tensor_rw h at lhs occurrence 1` selects the second distinct incidence placement on the
left side. `at rhs` changes the other side and `← h` reverses the rule. Occurrences start
at zero. With no side, the left side is tried before the right side.

Visible generators are reflected into a finite atom table, so mathematical labels are
never executed. Native search proposes a placement, context and result. The proof rechecks
the supplied placement and both complete graph maps, including occurrence alignment; it
does not replay matching or graph-to-term search in the kernel. The local rule remains a
required proof. Unsupported reconstructions and unproved rules fail without changing goals.
-/

public meta section

namespace TensorLean.Tactic

open Lean Meta Elab Tactic

/-- Elaborate untrusted constructor text at its precise discrete diagram type. -/
def elabDiscrete (source : String) (type : Expr) : TacticM Expr := do
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term source
  let term ← Term.elabTermEnsuringType stx type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars term

/-- An explicit APROP type over the reifier's finite atom table. -/
def discreteType (atoms : Nat) (source target : Expr) : Expr :=
  mkApp3 (mkConst ``AProp [.zero]) (mkApp (mkConst ``Fin) (mkNatLit atoms)) source target

/-- Side names may be reserved by another diagram tactic's literal parser. -/
partial def sideName (stx : Syntax) : Name :=
  if stx.isIdent then stx.getId
  else if stx.getNumArgs > 0 then sideName stx.getArgs.back!
  else Name.mkSimple stx.getAtomVal

/-- Read the numeral inside the optional occurrence parser's grouping nodes. -/
partial def occurrenceNumber? (stx : Syntax) : Option Nat :=
  stx.isNatLit? <|> stx.getArgs.findSome? occurrenceNumber?

private def payloadExpr (candidate : RewriteCandidate) : MetaM Expr :=
  mkAppM ``RewriteCandidate.mk #[toExpr candidate.contextSource, toExpr candidate.resultSource,
    toExpr candidate.occurrenceVertices, toExpr candidate.occurrenceEdges,
    toExpr candidate.contextVertices, toExpr candidate.contextEdges,
    toExpr candidate.resultVertices, toExpr candidate.resultEdges]

/-- Use a supplied source-theory rule in its constructed scalar model. -/
def semanticRule (stx : Syntax) (reverse : Bool) : TacticM Expr := do
  let mut proof ← Term.elabTerm stx none
  let type ← relationHead (← inferType proof)
  if type.isAppOf `TensorLean.Theory.Equivalent then
    let args := type.getAppArgs
    let iff ← mkAppM `TensorLean.Theory.equivalent_iff_semanticEq
      #[args[args.size - 6]!, args[args.size - 5]!, args[args.size - 2]!, args.back!]
    proof ← mkAppM ``Iff.mp #[iff, proof]
  unless (← relationHead (← inferType proof)).isAppOf ``AProp.SemanticEq do
    throwError "tensor_rw: expected a proved AProp.SemanticEq or Theory.Equivalent rule"
  if reverse then mkAppM ``AProp.SemanticEq.symm #[proof] else pure proof

private def rewriteSide (context : SemanticGoal) (rule : Expr) (right : Bool)
    (occIndex : Nat) : TacticM MVarId := context.goal.withContext do
  let args := (← relationHead (← inferType rule)).getAppArgs
  unless (← isDefEq args[args.size - 4]! context.domain) &&
      (← isDefEq args[args.size - 3]! context.interpretation) do
    throwError "tensor_rw: the rule must use the goal's selected domain and interpretation"
  let pattern := args[args.size - 2]!
  let replacementRule := args.back!
  let target := if right then context.right else context.left
  let terms ← reifyMany #[target, pattern, replacementRule]
  let target := terms[0]!
  let pattern := terms[1]!
  let replacementRule := terms[2]!
  let search ← mkAppM ``rewriteCandidate #[target.term, pattern.term, replacementRule.term, toExpr occIndex]
  if search.hasFVar || search.hasMVar then
    throwError "tensor_rw: graph execution needs concrete boundary sizes and permutations"
  let some candidate ← unsafe evalExpr (checkMeta := false) (Option RewriteCandidate)
      (← inferType search) search |
    throwError "tensor_rw: no certified rewrite at occurrence {occIndex}"
  let contextSource ← mkAppM ``Nat.add #[target.source, pattern.target]
  let contextTarget ← mkAppM ``Nat.add #[target.target, pattern.source]
  let surrounding ← elabDiscrete candidate.contextSource
    (discreteType target.atoms.size contextSource contextTarget)
  let result ← elabDiscrete candidate.resultSource
    (discreteType target.atoms.size target.source target.target)
  let payload ← payloadExpr candidate
  let checked ← mkAppM ``checkRewriteCandidate
    #[target.term, pattern.term, replacementRule.term, surrounding, result, payload]
  let accepted ← mkAppM ``Option.isSome #[checked]
  let certificate ← kernelDecideProof (← mkEq accepted (mkConst ``Bool.true))
  let hd ← wellFormedProof context.domain
  let step ← mkAppM ``checkRewriteCandidate_mapLabels
    #[target.term, pattern.term, replacementRule.term, surrounding, result, payload, certificate,
      target.labels, context.domain, hd, context.interpretation, rule]
  let replacement ← mkAppM ``AProp.mapLabels #[target.labels, result]
  replaceBySemanticStep context replacement step right

syntax (name := tensorRewrite) "tensor_rw " ("← ")? term
  (" at " (ident <|> "lhs" <|> "rhs"))? (" occurrence " num)? : tactic

@[tactic tensorRewrite]
def elabTensorRewrite : Lean.Elab.Tactic.Tactic := fun stx => withMainContext do
    let context ← semanticGoal (← getMainGoal)
    let rule ← semanticRule stx[2] (stx[1].getNumArgs > 0)
    let occIndex := (occurrenceNumber? stx[4]).getD 0
    let side := if stx[3].getNumArgs > 0 then some (sideName stx[3]) else none
    let goal ← match side with
      | some `lhs => rewriteSide context rule false occIndex
      | some `rhs => rewriteSide context rule true occIndex
      | some _ => throwError "tensor_rw: side must be lhs or rhs"
      | none =>
          let saved ← saveState
          try rewriteSide context rule false occIndex
          catch _ =>
            saved.restore
            rewriteSide context rule true occIndex
    replaceMainGoal [goal]

end TensorLean.Tactic
