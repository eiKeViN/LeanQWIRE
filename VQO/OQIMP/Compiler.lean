/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Conditions

/-! # Literal OQIMP statement compilation

Source `OQIMP.v` 5545–5558 and 6857–6952, at e57d3fc. This API transports the
source program, including observable defects: loop indices remain zero, calls
ignore their argument list, classical calls retain the caller's previous value,
and quantum condition compilation swaps the scratch/result register arguments
before `combineIf` controls the source stack register. The literal compiler is
not a universal semantics preservation theorem. `sourceIssues` provides an
explicit conservative rejection layer for these source branches.
-/

@[expose] public section
namespace VQO.OQIMP

structure CompiledFunction where
  result : CFac
  circuit : RawExpr
  sizeMap : QVar → Nat
  wireMap : (QVar × Nat) → Nat
  env : BEnv
  store : CStore

abbrev FMapCompiled := FMap Nat CompiledFunction

def combineIf (sv sn : Nat) (condition : RawExpr) (left right : Option RawExpr) : Option RawExpr :=
  match left, right with
  | none, none => some condition
  | none, some b => some (VQO.RZArith.Raw.sequence [condition, .x (sv,sn), .cu (sv,sn) b])
  | some a, none => some (.seq condition (.cu (sv,sn) a))
  | some a, some b => some (VQO.RZArith.Raw.sequence
      [condition, .cu (sv,sn) a, .x (sv,sn), .cu (sv,sn) b])

/-- Source function-call compilation. The source argument list is intentionally absent. -/
def compileCall (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (r : CStore) (sn : Nat) (fv : FMapCompiled) (es : EStore)
    (x : CFac) (name : Nat) : CompileResult := do
  let f ← FMap.find name fv
  withValue (parFindVarCheck f.sizeMap f.env size f.store f.result) fun vu => do
    let t ← FMap.find vu.1 f.env
    withValue (parFindVarCheck smap bv size r x) fun vx => do
      let targetType ← FMap.find vx.1 bv
      if isQ targetType && isQ t then
        let cir := VQO.RZArith.Raw.sequence [f.circuit,
          VQO.RZArith.Raw.copyto (f.wireMap vu) (vmap vx) (getSize size (getCT t)),
          f.circuit.inverse]
        recordCircuit r sn es vx cir
      else if isQ targetType && isC t then do
        let _previous ← FMap.find vx es
        let uv ← FMap.find vu f.store
        recordCircuit r sn es vx (initV (getSize size (getCT t)) (vmap vx) uv)
      else do
        let _uv ← FMap.find vu f.store
        let xv ← FMap.find vx r
        pure (.value (none, sn, FMap.add vx xv r, es))

def transQExp (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (fl : Flag) (r : CStore) (temp temp1 stack sn : Nat)
    (fv : FMapCompiled) (es bases : EStore) (e : QExp) : CompileResult :=
  match e with
  | .skip => some (.value (none, sn, r, es))
  | .for x count body => withValue (parEvalCFacCheck smap bv size r count) fun countVal =>
      let rec loop : Nat → CStore → Nat → CompileResult
        | 0, current, next => some (.value (none, next, current, es))
        | n+1, current, next =>
            withValue (transQExp size smap vmap bv fl current temp temp1 stack next fv bases bases body)
              fun (cir, next', current', _) =>
                withValue (loop n current' next') fun (cir', next'', current'', _) =>
                  some (.value (combineC cir cir', next'', current'', bases))
      loop (bitsToNat countVal size) (FMap.add (.l x,0) (natToBits 0) r) sn
  | .inv x => withValue (parFindVarCheck smap bv size r x) fun vx => do
      let previous ← FMap.find vx es
      let cir ← previous.head?
      pure (.value (some cir.inverse, sn, r, FMap.add vx previous.tail es))
  | .call x f _args => compileCall size smap vmap bv r sn fv es x f
  | .ite condition left right =>
      withValue (compileCExp size smap vmap bv fl r temp stack sn condition) fun result =>
        match result with
        | (_, next, some true) =>
            transQExp size smap vmap bv fl r temp temp1 stack next fv bases bases left
        | (_, next, some false) =>
            transQExp size smap vmap bv fl r temp temp1 stack next fv bases bases right
        | (some cir, next, none) =>
            withValue (transQExp size smap vmap bv fl r temp temp1 stack next fv bases bases left)
              fun (leftCir, next₁, r₁, _) =>
                withValue (transQExp size smap vmap bv fl r₁ temp temp1 stack next₁ fv bases bases right)
                  fun (rightCir, next₂, r₂, _) =>
                    some (.value (combineIf stack sn cir leftCir rightCir, next₂, r₂, es))
        | _ => some .error
  | .init x y => withValue (qvarEq smap bv size r x y) fun same =>
      if same then some .error else initC size smap vmap bv r sn es x y
  | .rotate x => lrotC size smap vmap bv r sn es x
  | .unary x op y => comUnary op size smap vmap bv fl r temp stack sn es x y
  | .binary x op y z => comBin op size smap vmap bv fl r temp temp1 stack sn es x y z
  | .seq left right =>
      withValue (transQExp size smap vmap bv fl r temp temp1 stack sn fv es bases left)
        fun (leftCir, next, current, previous) =>
          withValue (transQExp size smap vmap bv fl current temp temp1 stack next fv previous bases right)
            fun (rightCir, next', current', previous') =>
              some (.value (combineSeq leftCir rightCir, next', current', previous'))

/-- Source defects that a consumer can reject before accepting an arithmetic claim.
These diagnostics are deliberately conservative, are not exhaustive, and are
independent of the OQASM bounds/mode checker, which cannot detect source-level
value mistakes. An empty diagnostic list makes no arithmetic correctness claim. -/
inductive SourceIssue where
  | frozenLoopIndex
  | ignoredCallArgumentsAndClassicalReturn
  | quantumConditionRegisterSwap
  | allQuantumMultiplicationTarget
  | quantumDivisionClassicalDividend
  deriving DecidableEq, Repr

def sourceIssues (bv : BEnv) : QExp → List SourceIssue
  | .for _ _ body => .frozenLoopIndex :: sourceIssues bv body
  | .call _ _ _ => [.ignoredCallArgumentsAndClassicalReturn]
  | .ite condition left right =>
      (match typeCExp bv condition with
       | some (.q, _) => [.quantumConditionRegisterSwap]
       | _ => []) ++ sourceIssues bv left ++ sourceIssues bv right
  | .binary x op y z =>
      if (op = .nmul ∨ op = .fmul) ∧ (typeFactor bv y).map Prod.fst = some .q ∧
          (typeFactor bv z).map Prod.fst = some .q then [.allQuantumMultiplicationTarget]
      else if (op = .ndiv ∨ op = .nmod) ∧ (typeFactor bv x).map Prod.fst = some .q ∧
          (typeFactor bv y).map Prod.fst = some .c then [.quantumDivisionClassicalDividend]
      else []
  | .seq left right => sourceIssues bv left ++ sourceIssues bv right
  | _ => []

/-- Conservative source-defect rejection followed by the literal compiler.
This adds no arithmetic or native correctness assertion. -/
def transQExpGuarded (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (fl : Flag) (r : CStore) (temp temp1 stack sn : Nat)
    (fv : FMapCompiled) (es bases : EStore) (e : QExp) : CompileResult :=
  if (sourceIssues bv e).isEmpty then
    transQExp size smap vmap bv fl r temp temp1 stack sn fv es bases e
  else none

end VQO.OQIMP
