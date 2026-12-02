/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Diagram.Trimming
public import ViCAR.Tactic.Diagram.Reify
public import ViCAR.Tactic.Bridge

/-!
# Proof-producing foliation of elaborated monoidal expressions

`vicar_foliate weak` aligns parallel layers; `vicar_foliate strong` serializes
generators. `vicar_trim` removes syntactically empty layers after weak foliation.
The `using M` selector chooses raw data and its exact tensor explicitly. Without
it a native monoidal category is inferred from the selected equation's hom type.
Actual typed operations are returned, with opaque and structural atoms retained.
-/

public meta section

namespace ViCAR.Tactic.Diagram

open Lean Meta Elab Tactic Parser.Tactic

/-- Available sound syntax transformations. -/
inductive Transformation where
  | weak
  | strong
  | trim

/-- A concrete transformed arrow and the theorem relating it to the original. -/
structure Normalization where
  /-- The shared metadata tree, retaining original typed atoms. -/
  tree : Tree
  /-- The actual normalized raw arrow. -/
  arrow : Expr
  /-- Kernel proof that the normalized arrow has the original semantics. -/
  proof : Expr
  /-- Its normalized mathematical syntax, used for shape and size clients. -/
  form : Expr

/-- Normalize through the universally proved typed transformations. -/
def normalize (ctx : Context) (mode : Transformation) (A B e : Expr) :
    MetaM Normalization := do
  let tree ← reify ctx A B e
  let (formName, proofName) := match mode with
    | .weak => (``ViCAR.Diagram.Expr.weakForm, ``ViCAR.Diagram.Expr.eval_weakForm)
    | .strong => (``ViCAR.Diagram.Expr.strongForm, ``ViCAR.Diagram.Expr.eval_strongForm)
    | .trim => (``ViCAR.Diagram.Expr.trimForm, ``ViCAR.Diagram.Expr.eval_trimForm)
  let form ← mkAppM formName #[tree.reflected]
  let arrow ← materialize ctx form
  let proof ← mkAppM proofName #[tree.reflected]
  let expected ← mkAppOptM ``CategoryData.Rel
    #[some ctx.objects, some ctx.data, some A, some B, some arrow, some e]
  unless ← withTransparency .default <| isDefEq (← inferType proof) expected do
    throwError "ViCAR foliation: reflected evaluation does not match the original typed arrow"
  return { tree, arrow, proof := ← mkExpectedTypeHint proof expected, form }

/-- Infer only the native tensor associated with an explicitly typed native hom. -/
def nativeContext (type : Expr) : MetaM Context := do
  let type := (← instantiateMVars type).consumeMData
  let some (hom, _, _) := type.eq? |
    throwError "ViCAR foliation: select raw MonoidalData with `using M`"
  let hom := hom.consumeMData
  unless hom.isAppOfArity ``Quiver.Hom 4 do
    throwError "ViCAR foliation: cannot infer a native hom category; select `using M`"
  let category := hom.getAppArgs[0]!
  Context.ofMonoidal (← mkAppOptM ``MonoidalData.ofCategory #[some category, none, none])

/-- Reify a term for shape inspection; endpoint inference must determine both objects. -/
syntax "vicar_diagram%[" term "] " term : term

elab_rules : term
  | `(vicar_diagram%[$m] $e) => do
    let ctx ← Context.ofMonoidal (← Term.elabTerm m none)
    let arrow ← Term.elabTerm e none
    let hom ← mkAppOptM ``CategoryData.Hom #[some ctx.objects, some ctx.data]
    let (args, _, _) ← forallMetaTelescope (← inferType hom)
    unless ← withTransparency .default <| isDefEq (mkAppN hom args) (← inferType arrow) do
      throwError "vicar_diagram: the term is not an arrow of the selected raw category"
    let args ← args.mapM instantiateMVars
    if args.any (·.hasExprMVar) then
      throwError "vicar_diagram: annotate the arrow's endpoint objects explicitly"
    return (← reify ctx args[0]! args[1]! arrow).reflected

private def originalRelation (ctx : Context) (type A B f g f' g' : Expr) : MetaM Expr := do
  let args := type.getAppArgs
  if args.size ≥ 2 && args[args.size - 2]! == f && args[args.size - 1]! == g then
    return mkAppN type.getAppFn ((args.set! (args.size - 2) f').set! (args.size - 1) g')
  -- A definitional abbreviation may have one argument, reordered arguments, or
  -- extra indices. Canonical raw relation syntax preserves its actual meaning.
  mkAppOptM ``CategoryData.Rel
    #[some ctx.objects, some ctx.data, some A, some B, some f', some g']

private def reflexive (ctx : Context) (A B e : Expr) : MetaM Expr :=
  mkAppOptM ``CategoryData.rel_refl
    #[some ctx.objects, some ctx.data, none, some A, some B, some e]

/-- Transform only the selected sides, preserving the selected semantic relation. -/
def transformRelation (ctx : Context) (mode : Transformation) (type : Expr)
    (side? : Option Bool := none) : MetaM (Expr × Expr) := do
  let type := (← instantiateMVars type).consumeMData
  let some (_, A, B, f, g) ← ViCAR.Tactic.rawRelation? type (some ctx.data) |
    throwError "ViCAR foliation: the selected data does not define this equation"
  let (f', hf) ← if side? == some true then pure (f, ← reflexive ctx A B f) else do
    let nf ← normalize ctx mode A B f
    pure (nf.arrow, nf.proof)
  let (g', hg) ← if side? == some false then pure (g, ← reflexive ctx A B g) else do
    let ng ← normalize ctx mode A B g
    pure (ng.arrow, ng.proof)
  let hf ← mkAppM ``CategoryData.rel_symm #[ctx.data, hf]
  let hg ← mkAppM ``CategoryData.rel_symm #[ctx.data, hg]
  let iff ← mkAppM ``CategoryData.rel_congr #[ctx.data, hf, hg]
  let proof ← mkAppM ``propext #[iff]
  let newType ← originalRelation ctx type A B f g f' g'
  check newType
  let proof ← mkExpectedTypeHint proof (← mkEq type newType)
  return (newType, proof)

/-- Apply one transformation without changing another pending goal or local rule's identity. -/
def foliate (mode : Transformation) (monoidal? : Option (TSyntax `term))
    (hyp? : Option (TSyntax `ident)) (side? : Option Bool := none) : TacticM Unit :=
    focus <| withMainContext do
  let type ← match hyp? with
    | none => getMainTarget
    | some h => inferType (mkFVar (← getFVarId h))
  let ctx ← match monoidal? with
    | none => nativeContext type
    | some m => Context.ofMonoidal (← Term.withSynthesizeLight <| Term.elabTerm m none)
  let (newType, proof) ← transformRelation ctx mode type side?
  match hyp? with
  | none =>
    replaceMainGoal [← (← getMainGoal).replaceTargetEq newType proof]
  | some h =>
    let fvar ← getFVarId h
    let decl ← fvar.getDecl
    let hProof ← mkEqMP proof (mkFVar fvar)
    let (_, goal) ← (← getMainGoal).note decl.userName hProof (some newType)
    replaceMainGoal [← goal.tryClear fvar]

declare_syntax_cat vicarFoliationMode
syntax "weak" : vicarFoliationMode
syntax "strong" : vicarFoliationMode

private def transformation (mode : TSyntax `vicarFoliationMode) : Transformation :=
  if mode.raw[0].isAtom && mode.raw[0].getAtomVal == "strong" then .strong else .weak

/-- Align or serialize both sides of an equation, optionally in a local hypothesis. -/
syntax "vicar_foliate " vicarFoliationMode (" using " term)? (" at " ident)? : tactic
syntax "vicar_foliate " vicarFoliationMode (" using " term)? " at_lhs" : tactic
syntax "vicar_foliate " vicarFoliationMode (" using " term)? " at_rhs" : tactic
syntax "vicar_foliate " vicarFoliationMode (" using " term)? " at " ident " lhs" : tactic
syntax "vicar_foliate " vicarFoliationMode (" using " term)? " at " ident " rhs" : tactic

elab_rules : tactic
  | `(tactic| vicar_foliate $mode:vicarFoliationMode $[using $m]? $[at $h:ident]?) =>
    foliate (transformation mode) m h
  | `(tactic| vicar_foliate $mode:vicarFoliationMode $[using $m]? at_lhs) =>
    foliate (transformation mode) m none (some false)
  | `(tactic| vicar_foliate $mode:vicarFoliationMode $[using $m]? at_rhs) =>
    foliate (transformation mode) m none (some true)
  | `(tactic| vicar_foliate $mode:vicarFoliationMode $[using $m]? at $h:ident lhs) =>
    foliate (transformation mode) m (some h) (some false)
  | `(tactic| vicar_foliate $mode:vicarFoliationMode $[using $m]? at $h:ident rhs) =>
    foliate (transformation mode) m (some h) (some true)

/-- Remove syntactically empty parallel layers while retaining structural atoms. -/
syntax "vicar_trim" (" using " term)? (" at " ident)? : tactic
syntax "vicar_trim" (" using " term)? " at_lhs" : tactic
syntax "vicar_trim" (" using " term)? " at_rhs" : tactic
syntax "vicar_trim" (" using " term)? " at " ident " lhs" : tactic
syntax "vicar_trim" (" using " term)? " at " ident " rhs" : tactic

elab_rules : tactic
  | `(tactic| vicar_trim $[using $m]? $[at $h:ident]?) => foliate .trim m h
  | `(tactic| vicar_trim $[using $m]? at_lhs) => foliate .trim m none (some false)
  | `(tactic| vicar_trim $[using $m]? at_rhs) => foliate .trim m none (some true)
  | `(tactic| vicar_trim $[using $m]? at $h:ident lhs) => foliate .trim m (some h) (some false)
  | `(tactic| vicar_trim $[using $m]? at $h:ident rhs) => foliate .trim m (some h) (some true)

end ViCAR.Tactic.Diagram
