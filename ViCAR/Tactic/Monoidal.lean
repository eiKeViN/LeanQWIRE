/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Tactic.Bridge
public import ViCAR.Tactic.Diagram.Operations
public import ViCAR.Tactic.Foliation
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Monoidal coherence in a selected raw interpretation

`vicar_monoidal` reuses Mathlib's monoidal coherence tactic. `using M` selects a
lawful raw tensor explicitly, interprets its structural arrows in its exact hom
quotient and returns the proof to the original relation. Braiding is retained as
an arbitrary atom; it is not treated as a freely erasable structural map.
-/

public meta section

namespace ViCAR.Tactic

open Lean Meta Elab Tactic Parser.Tactic

namespace Monoidal

/-- One selected raw structural operation and its native interpretation. -/
structure StructuralOperation where
  /-- Function returning the raw structural arrow. -/
  operation : Expr
  /-- The native associator or unitor constructor. -/
  nativeName : Name
  /-- Whether to take the inverse component of the native isomorphism. -/
  inverse : Bool

/-- Shared raw operation choices plus the structural maps needed by coherence. -/
structure Context extends Diagram.Context where
  /-- Native category of the selected hom quotient. -/
  category : Expr
  /-- Raw tensor-object function with only its record projection reduced. -/
  tensorObject : Expr
  /-- Raw tensor unit. -/
  unitObject : Expr
  /-- Associator and unitor components, preserving both orientations. -/
  structural : Array StructuralOperation

private def rawField (ctx : Diagram.Context) (name : Name) : MetaM Expr :=
  mkAppOptM name #[some ctx.objects, some ctx.data, some ctx.monoidal]

private def structuralOperation (operation : Expr) (inverse : Bool)
    (reduceProjection : Bool := true) : MetaM Expr := do
  forallTelescope (← inferType operation) fun xs _ => do
    let iso := mkAppN operation xs
    let name := if inverse then ``IsoData.inv else ``IsoData.hom
    let fallback ← mkAppM name #[iso]
    let arrow ← if reduceProjection then
        Diagram.selectedProjection iso (if inverse then 1 else 0) fallback
      else pure fallback
    mkLambdaFVars xs arrow

/-- Construct the explicit raw/native monoidal interpretation context. -/
def Context.ofMonoidal (monoidal : Expr) : MetaM Context := do
  let ctx ← Diagram.Context.ofMonoidal monoidal
  let tensorFallback ← rawField ctx ``MonoidalData.tensorObj
  let unitFallback ← rawField ctx ``MonoidalData.tensorUnit
  let tensorObject ← Diagram.selectedProjection monoidal 0 tensorFallback
  let unitObject ← Diagram.selectedProjection monoidal 1 unitFallback
  let mut structural := #[]
  for (rawName, field, nativeName) in
      [(``MonoidalData.associator, 3, ``CategoryTheory.MonoidalCategoryStruct.associator),
       (``MonoidalData.leftUnitor, 4, ``CategoryTheory.MonoidalCategoryStruct.leftUnitor),
       (``MonoidalData.rightUnitor, 5, ``CategoryTheory.MonoidalCategoryStruct.rightUnitor)] do
    let fallback ← rawField ctx rawName
    let selected ← Diagram.selectedProjection monoidal field fallback
    for inverse in [false, true] do
      -- Both spellings are useful: explicit raw projections and concrete source operations.
      structural := structural.push
        ⟨← structuralOperation fallback inverse false, nativeName, inverse⟩
      structural := structural.push ⟨← structuralOperation selected inverse, nativeName, inverse⟩
  return { ctx with
    category := ← mkAppM ``CategoryData.QuotientCat #[ctx.data]
    tensorObject, unitObject, structural }

private def wrapObject (ctx : Context) (A : Expr) : MetaM Expr :=
  mkAppOptM ``CategoryData.QuotientCat.mk #[some ctx.objects, some ctx.data, some A]

private def tensorObjectFallback (ctx : Context) : MetaM Expr :=
  rawField ctx.toContext ``MonoidalData.tensorObj

private partial def nativeObject (ctx : Context) (A : Expr) : MetaM Expr := do
  let A ← instantiateMVars A
  if ← withNewMCtxDepth <| withTransparency .default <| isDefEq A ctx.unitObject then
    return ← mkAppOptM ``CategoryTheory.MonoidalCategoryStruct.tensorUnit
      #[some ctx.category, none, none]
  let tensorFallback ← tensorObjectFallback ctx
  for operation in [tensorFallback, ctx.tensorObject] do
    if let some args ← Diagram.matchOperation? operation A then
      if args.size == 2 && Diagram.properSubexpression A args[0]! &&
          Diagram.properSubexpression A args[1]! then
        return ← mkAppM ``CategoryTheory.MonoidalCategoryStruct.tensorObj
          #[← nativeObject ctx args[0]!, ← nativeObject ctx args[1]!]
  wrapObject ctx A

private def nativeQuotientObject (ctx : Context) (X : Expr) : MetaM Expr := do
  if X.isAppOfArity ``CategoryData.QuotientCat.mk 3 then
    nativeObject ctx X.getAppArgs[2]!
  else
    pure X

private def typedAtom (ctx : Context) (e : Expr) : MetaM Expr := do
  let type ← inferType e
  let type ← whnfR type
  if type.isAppOfArity ``Quiver.Hom 4 then
    let args := type.getAppArgs
    let source ← nativeQuotientObject ctx args[2]!
    let target ← nativeQuotientObject ctx args[3]!
    let nativeType ← mkAppM ``Quiver.Hom #[source, target]
    mkExpectedTypeHint e nativeType
  else
    pure e

private def quotientMap (ctx : Context) (A B arrow : Expr) : MetaM Expr :=
  mkAppOptM ``CategoryData.quotientMap
    #[some ctx.objects, some ctx.data, none, some A, some B, some arrow]

private def consumerTransport? (e : Expr) : MetaM (Option Expr) := do
  for name in transportAttribute.getState (← getEnv) do
    let saved ← saveState
    try
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
      let proof ← mkConstWithFreshMVarLevels name
      let result ← goal.mvarId!.rewrite e proof
        (config := { transparency := .default, occs := .pos [1] })
      if result.mvarIds.isEmpty && result.eNew != e then return some result.eNew
      saved.restore
    catch _ => saved.restore
  return none

/-- Present interpreted operations using the native syntax expected by Mathlib.

Disabling consumer rules preserves unknown-head opacity for presentation clients;
proof automation retains its registered interpretation rules by default.
-/
partial def nativeMorphism (ctx : Context) (e : Expr)
    (useConsumerRules : Bool := true) : MetaM Expr := do
  let recurse (arrow : Expr) : MetaM Expr := nativeMorphism ctx arrow useConsumerRules
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``id 2 then
    return ← recurse e.getAppArgs[1]!
  if e.isAppOfArity ``CategoryTheory.CategoryStruct.comp 7 then
    let args := e.getAppArgs
    return ← mkAppM ``CategoryTheory.CategoryStruct.comp
      #[← recurse args[5]!, ← recurse args[6]!]
  if e.isAppOfArity ``CategoryTheory.CategoryStruct.id 3 then
    let X ← nativeQuotientObject ctx e.getAppArgs[2]!
    return ← mkAppM ``CategoryTheory.CategoryStruct.id #[X]
  if e.isAppOfArity ``MonoidalData.quotientTensor 11 then
    let args := e.getAppArgs
    if ← withNewMCtxDepth <| withTransparency .default <| isDefEq args[3]! ctx.monoidal then
      return ← mkAppM ``CategoryTheory.MonoidalCategoryStruct.tensorHom
        #[← recurse args[9]!, ← recurse args[10]!]
  if e.isAppOfArity ``CategoryData.quotientMap 6 then
    let args := e.getAppArgs
    if ← withNewMCtxDepth <| withTransparency .default <| isDefEq args[1]! ctx.data then
      if useConsumerRules then
        if let some interpreted ← consumerTransport? e then
          return ← recurse interpreted
      let raw := args[5]!
      if let some parts ← ctx.toContext.matchComposition? raw then
        let first ← quotientMap ctx parts[0]! parts[1]! parts[3]!
        let second ← quotientMap ctx parts[1]! parts[2]! parts[4]!
        return ← mkAppM ``CategoryTheory.CategoryStruct.comp
          #[← recurse first, ← recurse second]
      if let some parts ← ctx.toContext.matchTensor? raw then
        let first ← quotientMap ctx parts[0]! parts[1]! parts[4]!
        let second ← quotientMap ctx parts[2]! parts[3]! parts[5]!
        return ← mkAppM ``CategoryTheory.MonoidalCategoryStruct.tensorHom
          #[← recurse first, ← recurse second]
      if let some parts ← ctx.toContext.matchIdentity? raw then
        return ← mkAppM ``CategoryTheory.CategoryStruct.id #[← nativeObject ctx parts[0]!]
      for operation in ctx.structural do
        if let some objects ← Diagram.matchOperation? operation.operation raw then
          let objects ← objects.mapM (nativeObject ctx)
          let iso ← mkAppM operation.nativeName objects
          let name := if operation.inverse then ``CategoryTheory.Iso.inv
            else ``CategoryTheory.Iso.hom
          return ← mkAppM name #[iso]
  typedAtom ctx e

/-- Use C5's proved strong foliation before structural coherence normalization. -/
def foliateTarget (ctx : Diagram.Context) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let (type, proof) ← Diagram.transformRelation ctx .strong (← goal.getType)
  replaceMainGoal [← goal.replaceTargetEq type proof]

/-- Convert a raw goal and select exactly its requested quotient tensor locally. -/
def prepare (monoidal : Expr) : TacticM Unit := withMainContext do
  let ctx ← Context.ofMonoidal monoidal
  foliateTarget ctx.toContext
  toCatTarget (some ctx.data)
  withMainContext do
    let value ← mkAppOptM ``MonoidalData.monoidalCategory
      #[some ctx.objects, some ctx.data, none, some monoidal, none]
    let goal ← getMainGoal
    let goal ← goal.define (← mkFreshUserName `vicarMonoidal) (← inferType value) value
    let (_, goal) ← goal.intro1P
    replaceMainGoal [goal]
  withMainContext do
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let some (_, left, right) := type.eq? |
      throwError "vicar_monoidal: expected an equality after interpreting the selected relation"
    let left ← nativeMorphism ctx left
    let right ← nativeMorphism ctx right
    let type ← mkEq left right
    unless ← withTransparency .default <| isDefEq type (← goal.getType) do
      throwError "vicar_monoidal: native presentation does not match the selected tensor"
    replaceMainGoal [← goal.replaceTargetDefEq type]

/-- Preserve native endpoints while sharing C5's typed foliation implementation. -/
def prepareNative : TacticM Unit := withMainContext do
  let type ← instantiateMVars (← getMainTarget)
  let some (hom, _, _) := type.eq? |
    throwError "vicar_monoidal: expected native equality or select raw data with `using M`"
  unless hom.isAppOfArity ``Quiver.Hom 4 do
    throwError "vicar_monoidal: cannot infer the native category from this hom type"
  let category := hom.getAppArgs[0]!
  let monoidal ← mkAppOptM ``MonoidalData.ofCategory #[some category, none, none]
  foliateTarget (← Diagram.Context.ofMonoidal monoidal)

/-- Expose the proven component formulas of compound native isomorphisms. -/
def expandIsoComponents : TacticM Unit := do
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [CategoryTheory.eqToHom_refl, CategoryTheory.eqToIso_refl,
      CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_inv,
      CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_inv,
      CategoryTheory.Iso.refl_hom, CategoryTheory.Iso.refl_inv,
      CategoryTheory.MonoidalCategory.whiskerLeftIso_hom,
      CategoryTheory.MonoidalCategory.whiskerLeftIso_inv,
      CategoryTheory.MonoidalCategory.whiskerRightIso_hom,
      CategoryTheory.MonoidalCategory.whiskerRightIso_inv,
      CategoryTheory.MonoidalCategory.tensorIso_hom,
      CategoryTheory.MonoidalCategory.tensorIso_inv]))

/-- Already-normalized native goals can use the native engine without re-quoting them. -/
def solveNative? : TacticM Bool := withMainContext do
  let saved ← saveState
  try
    expandIsoComponents
    if (← getGoals).isEmpty then return true
    let goals ← Mathlib.Tactic.Monoidal.monoidal (← getMainGoal)
    if goals.isEmpty then
      replaceMainGoal []
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

end Monoidal

/-- Solve monoidal structural equations, optionally in an explicitly selected raw tensor. -/
syntax (name := vicarMonoidal) "vicar_monoidal" (" using " term)? : tactic
/-- Normalize both sides using Mathlib's monoidal normalizer and the selected raw bridge. -/
syntax (name := vicarMonoidalNf) "vicar_monoidal_nf" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| vicar_monoidal $[using $monoidal]?) => focus <| withMainContext do
    if monoidal.isNone && (← Monoidal.solveNative?) then return
    if let some monoidal := monoidal then
      Monoidal.prepare (← Term.elabTerm monoidal none)
    else
      Monoidal.prepareNative
    withMainContext do
      Monoidal.expandIsoComponents
      if (← getGoals).isEmpty then return
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [CategoryTheory.MonoidalCategory.tensorHom_def]))
      unless (← getGoals).isEmpty do
        replaceMainGoal (← Mathlib.Tactic.Monoidal.monoidal (← getMainGoal))
  | `(tactic| vicar_monoidal_nf $[using $monoidal]?) => focus <| withMainContext do
    if let some monoidal := monoidal then
      Monoidal.prepare (← Term.elabTerm monoidal none)
    else
      Monoidal.prepareNative
    withMainContext do
      Monoidal.expandIsoComponents
      if (← getGoals).isEmpty then return
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [CategoryTheory.MonoidalCategory.tensorHom_def]))
      unless (← getGoals).isEmpty do
        replaceMainGoal (← Mathlib.Tactic.Monoidal.monoidalNf (← getMainGoal))

end ViCAR.Tactic
