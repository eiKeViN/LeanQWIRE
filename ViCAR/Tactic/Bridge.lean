/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal.Rewrite
public import Lean.Elab.Tactic.Simp
public meta import Lean.LabelAttribute

/-!
# Moving raw categorical relations to their exact quotient

`vicar_to_cat` turns a raw relation into an equality in its lawful quotient. It
normalizes only the interpretation of composition and identity. The original
relation is recovered by the goal's proof term, so raw representatives remain
unchanged. Use `using D` when a consumer spells its relation without `D.Rel`.
-/

public meta section

namespace ViCAR.Tactic

open Lean Meta Elab Tactic Parser.Tactic

/-- Consumer interpretation equations considered only at quotient-map boundaries. -/
initialize transportAttribute : LabelExtension ←
  registerLabelAttr `vicar_transport
    "Proven consumer operation interpretations for vicar_to_cat."

/-- Recover explicit raw data without unfolding a consumer's semantic relation. -/
def rawData? (type : Expr) : Option Expr :=
  let type := type.consumeMData
  if type.isAppOfArity ``CategoryData.Rel 6 then some type.getAppArgs[1]! else none

/-- The raw relation selected by `data?`, if it matches this proposition. -/
def rawRelation? (type : Expr) (data? : Option Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) :=
    withTransparency .default do
  let type := (← instantiateMVars type).consumeMData
  let some data := data?.orElse (fun _ => rawData? type) | return none
  -- Match the whole proposition: raw hom types need not determine their objects.
  let relation ← mkAppOptM ``CategoryData.Rel #[none, some data]
  let (args, _, _) ← forallMetaTelescope (← inferType relation)
  unless ← isDefEq (mkAppN relation args) type do
    if type.isAppOfArity ``Eq 3 then return none
    throwError "vicar_to_cat: the selected data does not define this relation"
  let args ← args.mapM instantiateMVars
  return some (data, args[0]!, args[1]!, args[2]!, args[3]!)

/-- Preserve endpoint objects when constructing the exact quotient comparison. -/
def quotientIff (data A B f g : Expr) : MetaM Expr :=
  mkAppOptM ``CategoryData.quotientMap_eq_iff
    #[none, some data, none, some A, some B, some f, some g]

/-- Recognize concrete operations only at the boundary of a quotient map. -/
def quotientTransport : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``CategoryData.quotientMap 6 do return .continue
  let names := [``CategoryData.quotientMap_comp, ``CategoryData.quotientMap_id,
    ``MonoidalData.quotientMap_tensorHom] ++ (transportAttribute.getState (← getEnv)).toList
  for name in names do
    let saved ← Meta.saveState
    try
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
      let proof ← mkConstWithFreshMVarLevels name
      -- Only proven interpretation rules may unfold selected data projections here.
      let result ← goal.mvarId!.rewrite e proof
        (config := { transparency := .default, occs := .pos [1] })
      unless result.mvarIds.isEmpty && result.eNew != e do
        saved.restore
        continue
      return .visit { expr := result.eNew, proof? := result.eqProof }
    catch _ => saved.restore
  return .continue

/-- Normalize the exact quotient interpretation without unfolding atomic arrows. -/
def quotientSimp (type : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.Context.ofNames [] true
  return (← Simp.main type ctx (methods := { pre := quotientTransport })).1

/-- Lift a possibly quantified or conditional relation proof, retaining its premises. -/
def liftRule (proof : Expr) (data? : Option Expr := none) : MetaM Expr := do
  forallTelescope (← inferType proof) fun xs type => do
    let proof := mkAppN proof xs
    let proof ← match ← rawRelation? type data? with
      | some (data, A, B, f, g) => do
        let iff ← quotientIff data A B f g
        mkAppM ``Iff.mpr #[iff, proof]
      | none => do
        unless type.isAppOfArity ``Eq 3 do
          throwError "ViCAR rewriting expects an equality or a selected raw morphism relation"
        pure proof
    let (type, proof) ← simpEq quotientSimp (← inferType proof) proof
    let proof ← mkExpectedTypeHint proof type
    mkLambdaFVars xs proof

/-- Convert a raw goal; native equality is already in the target representation. -/
def toCatTarget (data? : Option Expr := none) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  match ← rawRelation? type data? with
  | none =>
    unless type.isAppOfArity ``Eq 3 do
      throwError "vicar_to_cat: expected D.Rel f g or equality; select consumer data with `using D`"
  | some (data, A, B, f, g) =>
    let iff ← quotientIff data A B f g
    let implication ← mkAppM ``Iff.mp #[iff]
    replaceMainGoal (← goal.apply implication)
    let goal ← getMainGoal
    let type ← goal.getType
    let some (α, lhs, rhs) := type.eq? | throwError "vicar_to_cat: expected quotient equality"
    let left ← quotientSimp lhs
    let right ← quotientSimp rhs
    let leftProof ← left.proof?.getDM (mkEqRefl lhs)
    let rightProof ← right.proof?.getDM (mkEqRefl rhs)
    let eqFn := mkApp type.getAppFn α
    let proof ← mkCongr (← mkCongrArg eqFn leftProof) rightProof
    replaceMainGoal [← goal.replaceTargetEq (← mkEq left.expr right.expr) proof]

/-- Replace only the selected hypothesis by its quotient equality. -/
def toCatLocal (fvar : FVarId) (data? : Option Expr := none) : TacticM Unit :=
    withMainContext do
  let decl ← fvar.getDecl
  let proof ← liftRule (mkFVar fvar) data?
  let goal ← getMainGoal
  -- Append the converted proof so later local rules and instances retain their
  -- free-variable identities, even when they are needed by the new hom type.
  let (_, goal) ← goal.note decl.userName proof
  replaceMainGoal [← goal.tryClear fvar]

/-- `vicar_to_cat [using D] [at h ... ⊢]` preserves the exact selected relation. -/
syntax (name := toCat) "vicar_to_cat" (" using " term)? (location)? : tactic

elab_rules : tactic
  | `(tactic| vicar_to_cat $[using $data]? $[$loc:location]?) => withMainContext do
    let data? ← data.mapM (fun stx => Term.elabTerm stx none)
    let loc := loc.map expandLocation |>.getD (.targets #[] true)
    withLocation loc (fun f => toCatLocal f data?) (toCatTarget data?)
      (fun _ => throwError "vicar_to_cat: no selected categorical relation")

end ViCAR.Tactic
