/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Tactic.Bridge
public import ViCAR.Tactic.AssocRewrite

/-!
# Associative rewriting in the selected semantic relation

Rules and goals are interpreted in the same exact quotient. A selected interval
counts outer composition factors from one, independently of parentheses. The
`using D` selector handles consumers whose relation is spelled without `D.Rel`.
-/

public meta section

namespace ViCAR.Tactic

open Lean Meta Elab Tactic Parser.Tactic

/-- Lift relation-valued rules before rewriting the same selected relation. -/
def liftRules (rules : TSyntax ``Parser.Tactic.rwRuleSeq) (data? : Option Expr) :
    TacticM (TSyntax ``Parser.Tactic.rwRuleSeq) := do
  let `(rwRuleSeq| [$rs,*]) := rules | throwUnsupportedSyntax
  let mut lifted : Array (TSyntax ``Parser.Tactic.rwRule) := #[]
  for rule in rs.getElems do
    let term : TSyntax `term := ⟨rule.raw[1]⟩
    let proof ← Term.withSynthesizeLight <| Term.elabTerm term none
    let term ← Term.exprToSyntax (← liftRule proof data?)
    lifted := lifted.push ⟨rule.raw.setArg 1 term.raw⟩
  `(rwRuleSeq| [$lifted,*])

/-- Prepare a local or goal equality and invoke the shared native engine. -/
def rawAssociativeRewrite (rules : TSyntax ``Parser.Tactic.rwRuleSeq)
    (dataStx? : Option (TSyntax `term)) (h? : Option (TSyntax `ident))
    (interval? : Option (Bool × Nat × Nat) := none) : TacticM Unit := focus <| withMainContext do
  let type ← match h? with
    | none => getMainTarget
    | some h => inferType (mkFVar (← getFVarId h))
  let type ← instantiateMVars type
  let data? ← dataStx?.mapM (fun stx => Term.elabTerm stx none)
  let data? := data?.orElse (fun _ => rawData? type)
  match h? with
  | none => toCatTarget data?
  | some h => toCatLocal (← getFVarId h) data?
  let rules ← withMainContext <| liftRules rules data?
  unless (← getGoals).isEmpty do
    associativeRewrite rules h? interval?

/-- Rewrite the first matching composition interval, optionally in a hypothesis. -/
syntax "vicar_assoc_rw " rwRuleSeq (" using " term)? (" at " ident)? : tactic
/-- Rewrite the selected left interval of the goal. -/
syntax "vicar_assoc_rw " rwRuleSeq (" using " term)? " at_lhs " num ppSpace num : tactic
/-- Rewrite the selected right interval of the goal. -/
syntax "vicar_assoc_rw " rwRuleSeq (" using " term)? " at_rhs " num ppSpace num : tactic
/-- Rewrite the selected left interval of a hypothesis. -/
syntax "vicar_assoc_rw " rwRuleSeq (" using " term)?
  " at " ident " lhs " num ppSpace num : tactic
/-- Rewrite the selected right interval of a hypothesis. -/
syntax "vicar_assoc_rw " rwRuleSeq (" using " term)?
  " at " ident " rhs " num ppSpace num : tactic

elab_rules : tactic
  | `(tactic| vicar_assoc_rw $rules:rwRuleSeq $[using $data]? $[at $h:ident]?) =>
    rawAssociativeRewrite rules data h
  | `(tactic| vicar_assoc_rw $rules:rwRuleSeq $[using $data]? at_lhs $a:num $b:num) =>
    rawAssociativeRewrite rules data none (some (false, a.getNat, b.getNat))
  | `(tactic| vicar_assoc_rw $rules:rwRuleSeq $[using $data]? at_rhs $a:num $b:num) =>
    rawAssociativeRewrite rules data none (some (true, a.getNat, b.getNat))
  | `(tactic| vicar_assoc_rw $rules:rwRuleSeq $[using $data]? at $h:ident lhs $a:num $b:num) =>
    rawAssociativeRewrite rules data (some h) (some (false, a.getNat, b.getNat))
  | `(tactic| vicar_assoc_rw $rules:rwRuleSeq $[using $data]? at $h:ident rhs $a:num $b:num) =>
    rawAssociativeRewrite rules data (some h) (some (true, a.getNat, b.getNat))

end ViCAR.Tactic
