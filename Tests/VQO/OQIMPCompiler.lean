/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Compiler
public import VQO.RZArith.Checked

/-! Executable regressions for literal arithmetic and statement branches. -/

@[expose] public section
namespace Tests.VQO.OQIMPCompiler
open VQO.OQIMP

private def x : CFac := .nor (.var (.g 0))
private def y : CFac := .nor (.var (.g 1))
private def z : CFac := .nor (.var (.g 2))
private def number (n : Nat) : CFac := .nor (.num .nat (natToBits n))
private def smap : QVar → Nat := fun _ => 1
private def vmap : (QVar × Nat) → Nat := fun (v, _) => match v with
  | .g n => n
  | .l n => n+8
private def cenv : BEnv := [(.g 0,.nor .c .nat),(.g 1,.nor .c .nat),(.g 2,.nor .c .nat)]
private def qenv : BEnv := [(.g 0,.nor .q .nat),(.g 1,.nor .q .nat),(.g 2,.nor .q .nat)]
private def mixed : BEnv := [(.g 0,.nor .q .nat),(.g 1,.nor .c .nat),(.g 2,.nor .c .nat)]
private def constants : CStore := [((.g 0,0),natToBits 3),((.g 1,0),natToBits 5),((.g 2,0),natToBits 2)]
private def histories : EStore := [((.g 0,0),[]),((.g 1,0),[]),((.g 2,0),[])]
private def compile (bv : BEnv) (f : Flag) (e : QExp) : CompileResult :=
  transQExp 4 smap vmap bv f constants 3 4 5 0 [] histories histories e
private def numberAt (key : QVar × Nat) (re : CompileResult) : Option Nat := do
  let .value (_, _, r, _) ← re | none
  let value ← FMap.find key r
  pure (bitsToNat value 4)
private def circuit (re : CompileResult) : Option RawExpr := do
  let .value (cir, _, _, _) ← re | none
  cir
private def historyLength (key : QVar × Nat) (re : CompileResult) : Option Nat := do
  let .value (_, _, _, es) ← re | none
  pure (← FMap.find key es).length

-- Classical arithmetic is evaluated and emits no gates.
example : numberAt (.g 0,0) (compile cenv .classic (.unary x .nadd y)) = some 8 := by simp only [compile, transQExp]; decide
example : numberAt (.g 0,0) (compile cenv .qfta (.unary x .nsub y)) = some 14 := by simp only [compile, transQExp]; decide
example : circuit (compile cenv .classic (.unary x .nadd y)) = none := by simp only [compile, transQExp]; decide
example : numberAt (.g 0,0) (compile cenv .qfta (.binary x .nadd y z)) = some 7 := by simp only [compile, transQExp]; decide
example : numberAt (.g 0,0) (compile cenv .classic (.binary x .ndiv y z)) = some 2 := by simp only [compile, transQExp]; decide
example : numberAt (.g 0,0) (compile cenv .qfta (.binary x .nmod y z)) = some 1 := by simp only [compile, transQExp]; decide
example : numberAt (.g 0,0) (compile cenv .classic (.unary x .nfac z)) = some 2 := by simp only [compile, transQExp]; decide

-- Actual backend selections and history pushes, for C/Q and Q/Q inputs.
example : circuit (compile mixed .classic (.unary x .nadd y)) =
    unaryCircuitLeft .nadd .nat 4 .classic vmap (.g 0,0) (natToBits 5) 5 3 0 := by simp only [compile, transQExp]; decide
example : circuit (compile mixed .qfta (.unary x .nsub y)) =
    unaryCircuitLeft .nsub .nat 4 .qfta vmap (.g 0,0) (natToBits 5) 5 3 0 := by simp only [compile, transQExp]; decide
example : circuit (compile qenv .classic (.unary x .nadd y)) =
    unaryCircuitTwo .nadd .nat 4 .classic vmap (.g 0,0) (.g 1,0) 5 0 := by simp only [compile, transQExp]; decide
example : circuit (compile qenv .qfta (.unary x .nsub y)) =
    unaryCircuitTwo .nsub .nat 4 .qfta vmap (.g 0,0) (.g 1,0) 5 0 := by simp only [compile, transQExp]; decide
example : historyLength (.g 0,0) (compile qenv .qfta (.unary x .nadd y)) = some 1 := by simp only [compile, transQExp]; decide
example : historyLength (.g 0,0) (compile qenv .qfta
    (.seq (.unary x .nadd y) (.inv x))) = some 0 := by simp only [compile, transQExp]; decide
example : circuit (compile qenv .qfta (.seq (.unary x .nadd y) (.inv x))) =
    (unaryCircuitTwo .nadd .nat 4 .qfta vmap (.g 0,0) (.g 1,0) 5 0).map
      (fun c => .seq c c.inverse) := by simp only [compile, transQExp]; decide

-- `none` and `.error` remain distinct, including source literal behavior.
example : compile qenv .qfta (.unary x .nadd x) = some .error := by simp only [compile, transQExp]; rfl
example : circuit (compile qenv .classic (.unary x .nfac y)) = none := by simp only [compile, transQExp]; decide
example : (compile mixed .classic (.init x (number 1))).isNone = true := by simp only [compile, transQExp]; decide
example : (compile qenv .classic (.inv x)).isNone = true := by simp only [compile, transQExp]; decide
example : (compile qenv .qfta (.binary x .qxor y z)).isNone = true := by simp only [compile, transQExp]; decide
example : (compile [(.g 0,.array .q .nat 1),(.g 1,.nor .q .nat)] .classic (.unary (.index (.g 0) (.num .nat (natToBits 1))) .nadd y)) =
    some .error := by simp only [compile, transQExp]; rfl

-- Literal quantum-target/classical-dividend division initializes with y unchanged.
example : circuit (compile mixed .qfta (.binary x .ndiv y z)) =
    some (initV 4 0 (natToBits 5)) := by simp only [compile, transQExp]; decide

-- Literal multiplication retains the source's all-quantum argument permutation.
example : circuit (compile qenv .qfta (.binary x .nmul y z)) =
    some (nmulCircuitTwo 4 .qfta vmap (.g 1,0) (.g 2,0) (.g 0,0) 5 0) := by simp only [compile, transQExp]; decide

-- Conservative rejection prevents consumers from treating source bugs as verified arithmetic.
example : sourceIssues qenv (.binary x .nmul y z) = [.allQuantumMultiplicationTarget] := by decide
example : sourceIssues mixed (.binary x .ndiv y z) = [.quantumDivisionClassicalDividend] := by decide
example : sourceIssues qenv (.ite (.lt x y) .skip .skip) = [.quantumConditionRegisterSwap] := by decide
example : sourceIssues qenv (.for 0 z .skip) = [.frozenLoopIndex] := by decide
example : sourceIssues qenv (.call x 0 [y]) = [.ignoredCallArgumentsAndClassicalReturn] := by decide
example : (transQExpGuarded 4 smap vmap qenv .qfta constants 3 4 5 0 [] histories histories
    (.binary x .nmul y z)).isNone = true := by decide

-- The source loop leaves its index at zero through both iterations.
example : numberAt (.l 0,0) (compile cenv .classic (.for 0 z .skip)) = some 0 := by
  simp only [compile, transQExp]
  change numberAt (.l 0,0)
    (transQExp.loop 4 smap vmap cenv .classic 3 4 5 [] histories histories .skip 2
      (FMap.add (.l 0,0) (natToBits 0) constants) 0) = some 0
  simp only [transQExp.loop, transQExp, withValue]
  decide

-- The source call ignores arguments and retains a classical caller result.
private def called : CompiledFunction :=
  ⟨y, .skip, smap, vmap, cenv, constants⟩
example : numberAt (.g 0,0)
    (transQExp 4 smap vmap cenv .classic constants 3 4 5 0 [(0,called)] histories histories
      (.call x 0 [number 15])) = some 3 := by simp only [transQExp]; decide

end Tests.VQO.OQIMPCompiler
