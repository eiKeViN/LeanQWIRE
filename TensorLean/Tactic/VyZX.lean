/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Adapter.VyZX
public import TensorLean.Tactic
public meta import TensorLean.Adapter.VyZX

/-!
# Checked TensorLean automation for native VyZX diagrams

`tensor_vyzx` quotes a native exact-equivalence goal and runs the complete structural graph
checker. `tensor_vyzx_rw h at lhs occurrence 1` uses a proved exact native rule after the
same semantic quotation; `← h`, `at rhs` and omitted-side fallback match `tensor_rw`.
`tensor_vyzx_clean` exposes the same quoted goal and performs verified syntax cleanup.

After quotation, a rewrite may leave its APROP semantic equation as the intermediate goal.
The original exact VyZX relation is recovered by the outer proof term. Phases and arbitrary
complex scalar labels remain mathematical expressions; no semantic equality is executed.
Specified proportional factors must first be made explicit using `ProportionalBy.to_scale`.
-/

public section

namespace TensorLean.VyZXAdapter

/-- The exact native relation supplies the semantic premise needed between two quotations.
This converse is proved for native matrix equality, not assumed for generic client relations. -/
theorem semanticEq_of_exact {n m : ℕ} {d e : _root_.VyZX.ZX n m}
    {t s : AProp Generator n m}
    (qd : adapter.Quote interpretation d t) (qe : adapter.Quote interpretation e s)
    (h : _root_.VyZX.ZX.Exact d e) : AProp.SemanticEq boolDomain interpretation t s := by
  intro v w hv hw
  have hd := qd.correct v w hv hw
  have he := qe.correct v w hv hw
  have hnative : semantics d v w = semantics e v w := congrFun (congrFun h w) v
  exact hd.symm.trans (hnative.trans he)

end TensorLean.VyZXAdapter

public meta section

namespace TensorLean.Tactic.VyZX

open Lean Meta Elab Lean.Elab.Tactic

/-- Quote derived scalar/transport expressions before unfolding their noncomputable graph
synthesis. All returned objects are ordinary semantic quotation proofs. -/
partial def quoteNative (term : Lean.Expr) : MetaM Lean.Expr := withIncRecDepth do
  let term := (← instantiateMVars term).consumeMData
  let args := term.getAppArgs
  match term.getAppFn.constName? with
  | some ``_root_.VyZX.ZX.ofConst =>
      mkAppM ``TensorLean.VyZXAdapter.quote_ofConst #[args.back!]
  | some ``_root_.VyZX.ZX.scale => do
      let inner ← quoteNative args.back!
      mkAppM ``TensorLean.VyZXAdapter.quote_scale #[args[args.size - 2]!, inner]
  | some ``_root_.VyZX.ZX.wires =>
      mkAppM ``TensorLean.VyZXAdapter.quote_wires #[args.back!]
  | some ``_root_.VyZX.ZX.cast => do
      let inner ← quoteNative args[args.size - 3]!
      mkAppM ``TensorLean.VyZXAdapter.quote_cast
        #[inner, args[args.size - 2]!, args.back!]
  | some ``_root_.VyZX.ZX.compose => do
      let left ← quoteNative args[args.size - 2]!
      let right ← quoteNative args.back!
      mkAppM ``DiagramAdapter.Quote.compose #[left, right]
  | some ``_root_.VyZX.ZX.stack => do
      let left ← quoteNative args[args.size - 2]!
      let right ← quoteNative args.back!
      mkAppM ``DiagramAdapter.Quote.stack #[left, right]
  | some ``_root_.VyZX.ZX.empty | some ``_root_.VyZX.ZX.wire |
      some ``_root_.VyZX.ZX.box | some ``_root_.VyZX.ZX.cup |
      some ``_root_.VyZX.ZX.cap | some ``_root_.VyZX.ZX.swap |
      some ``_root_.VyZX.ZX.zSpider | some ``_root_.VyZX.ZX.xSpider =>
      mkAppM ``TensorLean.VyZXAdapter.quote #[term]
  | _ => do
      if let .letE _ _ value body _ := term then
        return ← quoteNative (body.instantiate1 value)
      if let .fvar id := term.getAppFn then
        if let some value := (← id.getDecl).value? then
          return ← quoteNative (mkAppN value term.getAppArgs)
      if let some unfolded ← unfoldDefinition? term then
        if unfolded != term then return ← quoteNative unfolded
      mkAppM ``TensorLean.VyZXAdapter.quote #[term]

/-- Open an exact native goal through proved quotation/reflection. Already quoted semantic
goals are left alone, so several rewrite and cleanup commands may be chained. -/
def exposeGoal : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let type ← relationHead (← goal.getType) #[``_root_.VyZX.ZX.Exact]
  if type.isAppOf ``AProp.SemanticEq then return
  unless type.isAppOf ``_root_.VyZX.ZX.Exact do
    throwError "tensor_vyzx: expected native VyZX.ZX.Exact or an already quoted semantic goal"
  let args := type.getAppArgs
  let left ← quoteNative args[args.size - 2]!
  let right ← quoteNative args.back!
  let transfer ← mkAppM ``DiagramAdapter.equiv_of_quotes #[left, right]
  replaceMainGoal (← goal.apply transfer)

elab "tensor_vyzx" : tactic => do
  exposeGoal
  evalTactic (← `(tactic| tensor_smc))

syntax (name := vyzxRewrite) "tensor_vyzx_rw " ("← ")? term
  (" at " (ident <|> "lhs" <|> "rhs"))? (" occurrence " num)? : tactic

@[tactic vyzxRewrite]
def elabVyzxRewrite : Lean.Elab.Tactic.Tactic := fun stx => withMainContext do
  let rule ← Term.elabTerm stx[2] none
  let type ← relationHead (← inferType rule) #[``_root_.VyZX.ZX.Exact]
  unless type.isAppOf ``_root_.VyZX.ZX.Exact do
    throwError "tensor_vyzx_rw: expected a proved exact native rule; use to_scale for a factor"
  let args := type.getAppArgs
  let left ← quoteNative args[args.size - 2]!
  let right ← quoteNative args.back!
  let semantic ← mkAppM ``TensorLean.VyZXAdapter.semanticEq_of_exact #[left, right, rule]
  let syntaxRule ← Term.exprToSyntax semantic
  exposeGoal
  TensorLean.Tactic.elabTensorRewrite (stx.setArg 2 syntaxRule)

syntax (name := vyzxClean) "tensor_vyzx_clean" : tactic
syntax (name := vyzxCleanLeft) "tensor_vyzx_clean" " lhs" : tactic
syntax (name := vyzxCleanRight) "tensor_vyzx_clean" " rhs" : tactic

elab_rules : tactic
  | `(tactic| tensor_vyzx_clean) => do
    exposeGoal
    evalTactic (← `(tactic| tensor_clean))
  | `(tactic| tensor_vyzx_clean lhs) => do
    exposeGoal
    evalTactic (← `(tactic| tensor_clean lhs))
  | `(tactic| tensor_vyzx_clean rhs) => do
    exposeGoal
    evalTactic (← `(tactic| tensor_clean rhs))

end TensorLean.Tactic.VyZX
