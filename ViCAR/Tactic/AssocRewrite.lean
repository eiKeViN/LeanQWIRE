/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Rewriting intervals of categorical compositions

This native-category engine uses Lean conversion proofs and native category associativity.
Only outer compositions are reassociated while selecting an interval; compositions
inside a tensor argument do not change its bounds.
Intervals count the arrows in the selected composition after flattening parentheses,
starting at one. Identities count as arrows; tensor expressions remain atomic here.
The public raw-relation adapter is supplied by `ViCAR.Tactic`.
-/

public meta section

namespace ViCAR.Tactic

open Lean Meta Elab Tactic Parser.Tactic Parser.Tactic.Conv

/-- Number of arrows in a syntactic composition, ignoring parentheses. -/
partial def compositionLength (e : Expr) : Nat :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.comp && e.getAppNumArgs == 7 then
    let args := e.getAppArgs
    compositionLength args[args.size - 2]! + compositionLength args[args.size - 1]!
  else 1

private def rewriteAssoc (reverse : Bool := false) : TacticM Unit := withMainContext do
  let e ← mkConstWithFreshMVarLevels ``CategoryTheory.Category.assoc
  let r ← (← getMainGoal).rewrite (← Conv.getLhs) e reverse
    (config := { occs := .pos [1] })
  Conv.updateLhs r.eNew r.eqProof

private def isComposition (e : Expr) : Bool :=
  e.consumeMData.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.comp &&
    e.consumeMData.getAppNumArgs == 7

private partial def rightAssociateOuter : TacticM Unit := withMainContext do
  let e ← instantiateMVars (← Conv.getLhs)
  if isComposition e then
    let args := e.consumeMData.getAppArgs
    if isComposition args[args.size - 2]! then
      rewriteAssoc
      rightAssociateOuter
    else
      evalTactic (← `(conv| rhs))
      rightAssociateOuter

private def normalizeOuter : TacticM Unit := do
  let (e, proof) ← Conv.convert (← Conv.getLhs) rightAssociateOuter
  Conv.updateLhs e proof

/-- Focus a valid interval using only outer associativity; tensor arguments stay atomic. -/
elab "vicar_checked_slice " a:num ppSpace b:num : conv => do
  let n := compositionLength (← instantiateMVars (← Conv.getLhs))
  let first := a.getNat
  let last := b.getNat
  unless 1 ≤ first && first ≤ last && last ≤ n do
    throwError "ViCAR composition interval {first}..{last} is invalid; expected 1 ≤ start ≤ end ≤ {n}"
  normalizeOuter
  for _ in [1:first] do
    evalTactic (← `(conv| rhs))
  let width := last - first + 1
  let remaining := n - first + 1
  if width < remaining then
    for _ in [1:width] do
      rewriteAssoc true
    evalTactic (← `(conv| lhs))
    normalizeOuter

private def equationSides (h? : Option (TSyntax `ident)) : TacticM (Expr × Expr) := do
  let ty ← match h? with
    | none => getMainTarget
    | some h => inferType (.fvar (← getFVarId h))
  let some (_, lhs, rhs) := (← whnfR ty).eq? |
    throwError "ViCAR associative rewriting expects an equality"
  return (lhs, rhs)

private def normalizeFocus : TacticM Unit := withMainContext do
  let result ← simpOnlyNames [``CategoryTheory.Category.assoc] (← Conv.getLhs)
  Conv.applySimpResult result

private def directionalProof (e : Expr) (reverse : Bool) : MetaM Expr := do
  if !reverse then return e
  forallTelescopeReducing (← inferType e) fun xs _ => do
    mkLambdaFVars xs (← mkEqSymm (mkAppN e xs))

private def rewriteFocus (rules : TSyntax ``Lean.Parser.Tactic.rwRuleSeq) : TacticM Unit := do
  let `(rwRuleSeq| [$rs,*]) := rules | throwUnsupportedSyntax
  for rule in rs.getElems do
    withMainContext do
      let term : TSyntax `term := ⟨rule.raw[1]⟩
      let e ← Term.withSynthesizeLight <| Term.elabTerm term none
      let e ← directionalProof e (!rule.raw[0].isNone)
      let e ← simpType (fun ty => simpOnlyNames [``CategoryTheory.Category.assoc] ty) e
      normalizeFocus
      let goal ← getMainGoal
      let lhs ← Conv.getLhs
      let saved ← saveState
      let result ← try
          goal.rewrite lhs e
        catch _ =>
          saved.restore
          let e ← Mathlib.Tactic.Reassoc.reassocExpr' e
          goal.rewrite lhs e
      Conv.updateLhs result.eNew result.eqProof
      normalizeFocus

private def focusedRewrite (rules : TSyntax ``Lean.Parser.Tactic.rwRuleSeq)
    (h? : Option (TSyntax `ident)) (rhs : Bool) (a b : Nat) : TacticM Bool := do
  let ty ← match h? with
    | none => getMainTarget
    | some h => inferType (.fvar (← getFVarId h))
  let (tyNew, proof) ← Conv.convert ty do
    if rhs then evalTactic (← `(conv| rhs)) else evalTactic (← `(conv| lhs))
    evalTactic (← `(conv| vicar_checked_slice
      $(Syntax.mkNumLit (toString a)) $(Syntax.mkNumLit (toString b))))
    rewriteFocus rules
  -- Conditional rule premises remain proof metavariables during conversion.
  -- Export them as real tactic goals instead of asking `conv` to solve them.
  let sideGoals ← getMVarsNoDelayed proof
  let mut equationRemains := true
  match h? with
  | none =>
    let newGoal ← (← getMainGoal).replaceTargetEq tyNew proof
    replaceMainGoal [newGoal]
    evalTactic (← `(tactic| try rfl))
    equationRemains := !(← newGoal.isAssigned)
  | some h =>
    let hId ← getFVarId h
    let decl ← hId.getDecl
    let hProof ← mkEqMP proof (mkFVar hId)
    -- Append the replacement so later rules keep their existing free-variable ids.
    liftMetaTactic1 fun goal => do
      let (_, goal) ← goal.note decl.userName hProof (some tyNew)
      goal.tryClear hId
  appendGoals sideGoals.toList
  return equationRemains

private def searchInterval (rules : TSyntax ``Lean.Parser.Tactic.rwRuleSeq)
    (h? : Option (TSyntax `ident)) : TacticM Bool := withMainContext do
  let (lhs, rhs) ← equationSides h?
  for (right, side) in [(false, lhs), (true, rhs)] do
    let n := compositionLength side
    for a in [1:n + 1] do
      for b in [a:n + 1] do
        let saved ← saveState
        try
          return ← focusedRewrite rules h? right a b
        catch _ => saved.restore
  throwError "ViCAR associative rewriting found no matching composition interval"

/-- Search each rule afresh, from the left side and then by interval start and length. -/
def associativeRewrite (rules : TSyntax ``Lean.Parser.Tactic.rwRuleSeq)
    (h? : Option (TSyntax `ident))
    (interval? : Option (Bool × Nat × Nat) := none) : TacticM Unit := withMainContext do
  if let some (right, a, b) := interval? then
    discard <| focusedRewrite rules h? right a b
  else
    let `(rwRuleSeq| [$rs,*]) := rules | throwUnsupportedSyntax
    for rule in rs.getElems do
      unless ← searchInterval (← `(rwRuleSeq| [$rule])) h? do return

/-- Native engine for the raw adapter: rewrite the first matching composition interval. -/
syntax "vicar_native_assoc_rw " rwRuleSeq (" at " ident)? : tactic
/-- Rewrite a selected interval on the left of the goal. -/
syntax "vicar_native_assoc_rw " rwRuleSeq " at_lhs " num ppSpace num : tactic
/-- Rewrite a selected interval on the right of the goal. -/
syntax "vicar_native_assoc_rw " rwRuleSeq " at_rhs " num ppSpace num : tactic
/-- Rewrite a selected side and interval of a local equation. -/
syntax "vicar_native_assoc_rw " rwRuleSeq " at " ident " lhs " num ppSpace num : tactic
/-- Rewrite a selected side and interval of a local equation. -/
syntax "vicar_native_assoc_rw " rwRuleSeq " at " ident " rhs " num ppSpace num : tactic

elab_rules : tactic
  | `(tactic| vicar_native_assoc_rw $rules:rwRuleSeq $[at $h:ident]?) =>
    associativeRewrite rules h
  | `(tactic| vicar_native_assoc_rw $rules:rwRuleSeq at_lhs $a:num $b:num) =>
    associativeRewrite rules none (some (false, a.getNat, b.getNat))
  | `(tactic| vicar_native_assoc_rw $rules:rwRuleSeq at_rhs $a:num $b:num) =>
    associativeRewrite rules none (some (true, a.getNat, b.getNat))
  | `(tactic| vicar_native_assoc_rw $rules:rwRuleSeq at $h:ident lhs $a:num $b:num) =>
    associativeRewrite rules (some h) (some (false, a.getNat, b.getNat))
  | `(tactic| vicar_native_assoc_rw $rules:rwRuleSeq at $h:ident rhs $a:num $b:num) =>
    associativeRewrite rules (some h) (some (true, a.getNat, b.getNat))

end ViCAR.Tactic
