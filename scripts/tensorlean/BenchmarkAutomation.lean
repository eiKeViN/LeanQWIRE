/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.RewriteData
public meta import TensorLean.Tactic.RewriteData
public meta import TensorLean.Tactic.Rewrite
public meta import Lean.Elab.Command

/-!
# Separately observed automation phases

Run `lake env lean scripts/tensorlean/BenchmarkAutomation.lean` from the repository root.
Every printed row has first asserted its independently expected result. Parallel opaque-box
families exercise one, two and four boxes; rewriting removes the selected first box using a
supplied local rule. Semantic proof goals quantify over an arbitrary generator carrier and
interpretation, so no generator or interpreted scalar value is executed.

`native_search` times the public candidate-producing API, including graph construction and
its native checks. `certificate_kernel` constructs an ordinary `mkDecideProof` outside the
timer and times actual `Kernel.Environment.addDeclCore` admission of the supplied-map Boolean
certificate. No auxiliary lemma is substituted for this certificate, and this phase does not
repeat candidate search. `tactic_elaboration` measures the whole proof elaboration, including
its repeated native search and the tactic's own synchronous certificate kernel checks.
`outer_kernel` separately admits the resulting closed theorem in a temporary kernel
environment, using the already checked auxiliary lemmas produced during elaboration. It is
additional kernel work, not the total kernel cost of the tactic. No time is inferred by
subtracting other phases. These repeated runs must not be summed as one end-to-end latency.
Default heartbeat and recursion settings are retained throughout.

Changed-label and closed-loop cases have native rejection rows and independently kernel-checked
supplied-map rejection certificates. These establish rejection of the supplied checks, not
semantic inequivalence or completeness of structural search. Negative cases have no successful
semantic-proof row. Zero milliseconds means below timer resolution. Imports and compiled
artifacts are reused; cold builds, peak memory and comparisons between concurrent hosts are
outside these measurements.
-/

meta section

namespace TensorLean.Benchmarks.Automation

open TensorLean

/-- Independent one-wire boxes in traversal order; no quotient construction is precomputed. -/
def parallel {G : Type*} (n : ℕ) (g : G) : AProp G n n :=
  match n with
  | 0 => .identity 0
  | n + 1 => .stack (parallel n g) (.generator g 1 1)

/-- Source text exposes constructors while the sole generator label is the bound variable `g`. -/
def parallelSource (n : ℕ) (replaceFirst := false) : String := Id.run do
  let mut term := "(TensorLean.AProp.identity 0)"
  for index in [:n] do
    let box := if replaceFirst && index == 0 then "(TensorLean.AProp.identity 1)"
      else "(TensorLean.AProp.generator g 1 1)"
    term := s!"(TensorLean.AProp.stack {term} {box})"
  return term

end TensorLean.Benchmarks.Automation

meta section

namespace TensorLean.Benchmarks.Automation

open Lean Meta Elab Command
open TensorLean TensorLean.Tactic

private def printRow (family : String) (size : ℕ) (phase : String)
    (expected observed : Bool) (elapsed : ℕ) : IO Unit := do
  unless expected == observed do
    throw (IO.userError s!"{family}/{size}/{phase}: expected {expected}, got {observed}")
  IO.println s!"{family},{size},{phase},{expected},{observed},{elapsed}"
  IO.FS.Stream.flush (← IO.getStdout)

private def parseTerm (source : String) : TermElabM Syntax := do
  ofExcept <| Parser.runParserCategory (← getEnv) `term source

private def elabDiagram (source : String) (atoms inputs outputs : ℕ) : TermElabM Expr := do
  let type := mkApp3 (mkConst ``AProp [.zero])
    (mkApp (mkConst ``Fin) (toExpr atoms)) (toExpr inputs) (toExpr outputs)
  let expression ← Term.elabTermEnsuringType (← parseTerm source) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars expression

/-- This calls the actual kernel declaration checker, independently of `Meta.check` and
independently of the elaborator's `debug.skipKernelTC` option. The returned environment is
not installed, so benchmark-only declarations are never added to the public source graph. -/
private def kernelAdmission (family : String) (size : ℕ) (phase : String)
    (type value : Expr) : TermElabM Unit := do
  unless !type.hasMVar && !value.hasMVar && !type.hasFVar && !value.hasFVar &&
      !type.hasSorry && !value.hasSorry do
    throwError "automation benchmark requires a closed, fully elaborated proof"
  let env ← getEnv
  let options ← getOptions
  let declaration := Declaration.thmDecl {
    name := `TensorLean.Benchmarks.Automation.checkedProbe
    levelParams := []
    type := type
    value := value }
  let started ← IO.monoMsNow
  let result := Kernel.Environment.addDeclCore env.toKernelEnv
    (Core.getMaxHeartbeats options).toUSize (maxRecDepth.get options).toUSize declaration none
  match result with
  | .error error =>
      throwError "automation benchmark kernel rejection: {error.toMessageData options}"
  | .ok _ =>
      let elapsed := (← IO.monoMsNow) - started
      printRow family size phase true true elapsed

/-- The raw `mkDecideProof` is intentionally not placed in an elaborator auxiliary lemma:
its complete checker computation is performed by the directly timed kernel admission. -/
private def kernelCertificate (family : String) (size : ℕ) (proposition : Expr) :
    TermElabM Unit := do
  let proof ← mkDecideProof proposition
  kernelAdmission family size "certificate_kernel" proposition proof

private def checkerProposition (left right : Expr) (vertices edges : List ℕ)
    (expected : Bool) : TermElabM Expr := do
  let check ← mkAppM ``checkIndices #[left, right, toExpr vertices, toExpr edges]
  let accepted ← mkAppM ``Option.isSome #[check]
  mkEq accepted (toExpr expected)

private def proofPhases (family : String) (size : ℕ) (goalSource proofSource : String) :
    TermElabM Unit := Term.withoutErrToSorry do
  let goal ← Term.elabType (← parseTerm goalSource)
  Term.synthesizeSyntheticMVarsNoPostponing
  let goal ← instantiateMVars goal
  let proofSyntax ← parseTerm proofSource
  let started ← IO.monoMsNow
  let proof ← Term.elabTermEnsuringType proofSyntax goal
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  let elapsed := (← IO.monoMsNow) - started
  printRow family size "tactic_elaboration" true true elapsed
  kernelAdmission family size "outer_kernel" goal proof

private def domainSource : String :=
  "(⟨[false, true]⟩ : TensorLean.Domain Bool)"

private def universalGoal (left right : String) : String :=
  s!"(∀ (G : Type) (I : G → List Bool → List Bool → Nat) (g : G), " ++
    s!"TensorLean.AProp.SemanticEq {domainSource} I {left} {right})"

/-- Search and supplied-map checking are timed and asserted separately from theorem proving. -/
def benchmarkSMC (size : ℕ) : CommandElabM Unit := do
  let right := parallel size (0 : Fin 1)
  let left := AProp.compose (.identity size) right
  let started ← IO.monoMsNow
  let candidate := candidateIndices left right
  let accepted := candidate.isSome
  unless accepted do throwError "SMC benchmark expected a graph-isomorphism candidate"
  let elapsed := (← IO.monoMsNow) - started
  printRow "parallel_units" size "native_search" true accepted elapsed
  let some (vertices, edges) := candidate | throwError "missing candidate"
  unless (checkIndices left right vertices edges).isSome do
    throwError "SMC benchmark's supplied maps failed the independent complete checker"
  liftTermElabM do
    let leftExpression ← elabDiagram (renderDiscrete left) 1 size size
    let rightExpression ← elabDiagram (renderDiscrete right) 1 size size
    kernelCertificate "parallel_units" size
      (← checkerProposition leftExpression rightExpression vertices edges true)
    let rightSource := parallelSource size
    let leftSource :=
      s!"(TensorLean.AProp.compose (TensorLean.AProp.identity {size}) {rightSource})"
    proofPhases "parallel_units" size (universalGoal leftSource rightSource)
      "(by intro G I g; tensor_smc)"

private def payloadExpression (candidate : RewriteCandidate) : MetaM Expr :=
  mkAppM ``RewriteCandidate.mk #[toExpr candidate.contextSource, toExpr candidate.resultSource,
    toExpr candidate.occurrenceVertices, toExpr candidate.occurrenceEdges,
    toExpr candidate.contextVertices, toExpr candidate.contextEdges,
    toExpr candidate.resultVertices, toExpr candidate.resultEdges]

/-- One selected independent box is replaced by a locally proved identity rule. -/
def benchmarkRewrite (size : ℕ) : CommandElabM Unit := do
  if size = 0 then throwError "rewrite benchmark requires a selected occurrence"
  let target := parallel size (0 : Fin 1)
  let pattern :=  AProp.generator (0 : Fin 1) 1 1
  let replacement :=  AProp.identity (G := Fin 1) 1
  let started ← IO.monoMsNow
  let candidate := rewriteCandidate target pattern replacement 0
  let accepted := candidate.isSome
  unless accepted do throwError "rewrite benchmark expected a checked reconstruction candidate"
  let elapsed := (← IO.monoMsNow) - started
  printRow "parallel_rewrite" size "native_search" true accepted elapsed
  let some candidate := candidate | throwError "missing rewrite candidate"
  liftTermElabM do
    let targetExpression ← elabDiagram (renderDiscrete target) 1 size size
    let lhsExpression ← elabDiagram (renderDiscrete pattern) 1 1 1
    let rhsExpression ← elabDiagram (renderDiscrete replacement) 1 1 1
    let contextExpression ← elabDiagram candidate.contextSource 1 (size + 1) (size + 1)
    let resultExpression ← elabDiagram candidate.resultSource 1 size size
    let check ← mkAppM ``checkRewriteCandidate #[targetExpression, lhsExpression, rhsExpression,
      contextExpression, resultExpression, ← payloadExpression candidate]
    let accepted ← mkAppM ``Option.isSome #[check]
    kernelCertificate "parallel_rewrite" size (← mkEq accepted (toExpr true))
    let targetSource := parallelSource size
    let resultSource := parallelSource size true
    let goal := s!"(∀ (G : Type) (I : G → List Bool → List Bool → Nat) (g : G) " ++
      s!"(rule : TensorLean.AProp.SemanticEq {domainSource} I " ++
      "(TensorLean.AProp.generator g 1 1) (TensorLean.AProp.identity 1)), " ++
      s!"TensorLean.AProp.SemanticEq {domainSource} I {targetSource} {resultSource})"
    proofPhases "parallel_rewrite" size goal
      "(by intro G I g rule; tensor_rw rule at lhs occurrence 0; tensor_smc)"

/-- The negative certificate states a complete supplied-map check rejects, rather than
claiming that partial search proves semantic or structural inequivalence. -/
def benchmarkNegative (closedLoop : Bool) : CommandElabM Unit := do
  let family := if closedLoop then "closed_loop_rejection" else "changed_label_rejection"
  if closedLoop then
    let left : AProp (Fin 1) 0 0 := .compose (.cup 1) (.cap 1)
    let right := AProp.identity (G := Fin 1) 0
    let started ← IO.monoMsNow
    let candidate := candidateIndices left right
    let accepted := candidate.isSome
    let elapsed := (← IO.monoMsNow) - started
    printRow family 1 "native_search" false accepted elapsed
    let some (vertices, edges) := candidateIndices left left |
      throwError "negative benchmark's reference identity candidate was missing"
    unless !(checkIndices left right vertices edges).isSome do
      throwError "closed component was incorrectly discarded"
    liftTermElabM do
      let leftExpression ← elabDiagram (renderDiscrete left) 1 0 0
      let rightExpression ← elabDiagram (renderDiscrete right) 1 0 0
      kernelCertificate family 1
        (← checkerProposition leftExpression rightExpression vertices edges false)
  else
    let left := AProp.generator (0 : Fin 2) 1 1
    let right := AProp.generator (1 : Fin 2) 1 1
    let started ← IO.monoMsNow
    let candidate := candidateIndices left right
    let accepted := candidate.isSome
    let elapsed := (← IO.monoMsNow) - started
    printRow family 1 "native_search" false accepted elapsed
    let some (vertices, edges) := candidateIndices left left |
      throwError "negative benchmark's reference identity candidate was missing"
    unless !(checkIndices left right vertices edges).isSome do
      throwError "a changed label was incorrectly accepted"
    liftTermElabM do
      let leftExpression ← elabDiagram (renderDiscrete left) 2 1 1
      let rightExpression ← elabDiagram (renderDiscrete right) 2 1 1
      kernelCertificate family 1
        (← checkerProposition leftExpression rightExpression vertices edges false)

end TensorLean.Benchmarks.Automation

run_cmd IO.println "family,size,phase,expected,observed,elapsed_ms"
run_cmd TensorLean.Benchmarks.Automation.benchmarkSMC 1
run_cmd TensorLean.Benchmarks.Automation.benchmarkSMC 2
run_cmd TensorLean.Benchmarks.Automation.benchmarkSMC 4
run_cmd TensorLean.Benchmarks.Automation.benchmarkRewrite 1
run_cmd TensorLean.Benchmarks.Automation.benchmarkRewrite 2
run_cmd TensorLean.Benchmarks.Automation.benchmarkNegative false
run_cmd TensorLean.Benchmarks.Automation.benchmarkNegative true
