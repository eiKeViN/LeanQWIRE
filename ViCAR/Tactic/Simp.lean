/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Tactic.Bridge
public import ViCAR.Classes.Monoidal.Rewrite
public import Mathlib.Tactic.CategoryTheory.CancelIso

/-!
# Predictable categorical simplification

`vicar_simp` uses category laws, genuine inverse laws and explicitly supplied
rules. It does not unfold arbitrary atoms or use arbitrary local hypotheses.
Raw relations first pass through their exact quotient, retaining scalar policy.
-/

public meta section

namespace ViCAR.Tactic

open Lean Meta Elab Tactic Parser.Tactic

/-- Simplify only the selected locations using category and certified inverse laws. -/
syntax (name := vicarSimp) "vicar_simp" (" using " term)?
  (" [" term,* "]")? (location)? : tactic

elab_rules : tactic
  | `(tactic| vicar_simp $[using $data]? $[[$rules,*]]? $[$loc:location]?) =>
    focus <| withMainContext do
      let data? ← data.mapM (fun stx => Term.elabTerm stx none)
      -- Without an explicit selector, each rule retains its own relation. In
      -- particular a hypothesis-only command must not read the unselected goal.
      let selected := data?
      let location := loc.map expandLocation |>.getD (.targets #[] true)
      withLocation location (fun f => toCatLocal f data?) (toCatTarget data?)
        (fun _ => throwError "vicar_simp: no selected categorical relation")
      unless (← getGoals).isEmpty do
        let lifted ← withMainContext do
          let mut lifted : Array (TSyntax ``Parser.Tactic.simpLemma) := #[]
          for rule in rules.toArray.flatMap (·.getElems) do
            let proof ← Term.elabTerm rule none
            let term ← Term.exprToSyntax (← liftRule proof selected)
            lifted := lifted.push (← `(Parser.Tactic.simpLemma| $term:term))
          pure lifted
        withMainContext <| evalTactic (← `(tactic| simp only [CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id, CategoryTheory.Category.assoc,
          CategoryTheory.Iso.hom_inv_id, CategoryTheory.Iso.inv_hom_id,
          CategoryTheory.Iso.hom_inv_id_assoc, CategoryTheory.Iso.inv_hom_id_assoc,
          CategoryData.quotientMap_hom_inv_id, CategoryData.quotientMap_inv_hom_id,
          CategoryData.quotientMap_hom_inv_id_assoc, CategoryData.quotientMap_inv_hom_id_assoc,
          cancelIso, $[$lifted],*] $[$loc:location]?))

end ViCAR.Tactic
