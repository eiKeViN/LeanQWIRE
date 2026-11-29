import VyZX.CoreData.ZXCore
import VyZX.CoreData.Triangle
import VyZX.CoreData.StackSemantics
import VyZX.CoreData.Gadgets
import VyZX.CoreData.States
import VyZX.CoreRules.ChoiJamiolkowski
import VyZX.Permutations.CertifiedSynthesis
import VyZX.Permutations.Blocks
import VyZX.Permutations.Boundary
import VyZX.Gates.GateIdentities
import VyZX.Ingest.Operands
import VyZX.Examples.Bell
import VyZX.Examples.Teleportation
import VyZX.Examples.ThreeCNOTs
import VyZX.CoreRules.ControlizerRules
import VyZX.DiagramRules.Universality
import VyZX.DiagramRules.Euler
import VyZX.DiagramRules.CompletenessCComputations
import VyZX.DiagramRules.CompletenessNComputations
import Mathlib.Tactic
import Lean

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-!
Actual-output exporter for the finite independent ZX corpus.

The commands simplify entries of `ZX.denote` itself. They do not run a second
diagram interpreter. Residual exact real/complex arithmetic is serialized as a
small expression tree, which the independent Python checker evaluates numerically.
Unsupported expressions are errors rather than silently assumed zero entries.
-/

namespace VyZXExport
open Lean Elab Command Meta
open VyZX
open scoped BigOperators

/-- Binary labels are printed in big-endian order: coordinate zero is first. -/
def basis (n value : Nat) : SQIR.Register n :=
  fun q => value.testBit (n - 1 - q.val)

noncomputable def bialgebraZXFixture : ZX 2 2 :=
  (((ZX.zSpider 1 2 0).stack (ZX.zSpider 1 2 0)).compose
    ((ZX.wire.stack ZX.swap).stack ZX.wire)).compose
      ((ZX.xSpider 2 1 0).stack (ZX.xSpider 2 1 0))

def nonadjacentCircuitFixture : SQIR.Circuit 3 :=
  [.h 0, .phase (1 / 3) 2, .cx 0 2 (by decide), .cx 2 0 (by decide), .cx 0 2 (by decide)]

-- V6 fixtures use literal complex coefficients; no noncomputable choices are evaluated.
noncomputable def rectangularCoefficient (y : SQIR.Register 2) (x : SQIR.Register 1) : ℂ :=
  if y 0 then
    if y 1 then (if x 0 then 1 / 2 else 1 + Complex.I)
    else (if x 0 then 0 else 2)
  else if y 1 then (if x 0 then -1 else 0)
  else (if x 0 then Complex.I else 1)

def effectCoefficient (_ : SQIR.Register 0) (x : SQIR.Register 2) : ℂ :=
  if x 0 then (if x 1 then 2 else -Complex.I) else (if x 1 then 1 else 0)

def vectorCoefficient (y : SQIR.Register 2) : ℂ :=
  if y 0 then (if y 1 then -1 else Complex.I) else (if y 1 then 0 else 1)

noncomputable def prefixFixture (k : Nat) : ZX 1 1 :=
  if k = 0 then ZX.box else if k = 1 then ZX.zSpider 1 1 (Real.pi / 3)
  else ZX.xSpider 1 1 (-Real.pi / 5)

theorem controlizer_entry {n m : Nat} (d : ZX n m)
    (y : SQIR.Register (n+m)) (x : SQIR.Register 1) :
    (ZX.controlizer d).denote y x = if x 0 then
      (Real.sqrt 2 : ℂ)^(n+m) *
        d.denote (SQIR.Register.splitAdd n m y).2 (SQIR.Register.splitAdd n m y).1 else 1 := by
  have hx : x = constant 1 (x 0) := by
    funext q
    exact congrArg x (Subsingleton.elim q 0)
  simpa only [← hx] using
    (ZX.isControlized_iff_entries d _).mp (ZX.controlizer_correct d) y (x 0)

theorem controlledHalf_export_entry (y : SQIR.Register 0) (x : SQIR.Register 1) :
    ZX.controlledHalf.denote y x = if x 0 then 1 / 2 else 1 := by
  have hx : x = constant 1 (x 0) := by
    funext q
    exact congrArg x (Subsingleton.elim q 0)
  simpa only [← hx] using ZX.controlledHalf_entry y (x 0)

theorem twoControlizer_export_entry (y : SQIR.Register 0) (x : SQIR.Register 1) :
    ZX.twoControlizer.denote y x = if x 0 then 2 else 1 := by
  have hx : x = constant 1 (x 0) := by
    funext q
    exact congrArg x (Subsingleton.elim q 0)
  simpa only [← hx] using ZX.twoControlizer_entry y (x 0)

@[simp] theorem sum_register_zero (f : SQIR.Register 0 → ℂ) :
    (∑ x, f x) = f (Fin.elim0) := by
  exact Fintype.sum_unique f

@[simp] theorem sum_register_succ (n : Nat) (f : SQIR.Register (n + 1) → ℂ) :
    (∑ x, f x) = ∑ b : Bool, ∑ x : SQIR.Register n, f (Fin.cases b x) := by
  calc
    (∑ x, f x) = ∑ p : Bool × SQIR.Register n,
        f ((SQIR.Register.splitSucc n).symm p) :=
      Fintype.sum_equiv (SQIR.Register.splitSucc n) _ _ (fun x => by simp)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

@[simp] theorem cases_at_one {n : Nat} {α : Type} (a : α) (f : Fin (n + 1) → α) :
    Fin.cases a f (1 : Fin (n + 2)) = f 0 := rfl

/-- Build an extraction witness for the actual outer-block graph, without matrix enumeration. -/
def gapWitness (p m q : Nat) : PermutationWitness (ZX.gapSwap p m q) := by
  unfold ZX.gapSwap
  exact ((ZX.blockSwapWitness (p + m) q).compose
    ((ZX.wiresCertificate q).witness.stack (ZX.blockSwapWitness p m))).cast
      rfl (Nat.add_assoc q m p).symm

/-- The same public witness interface covers a middle exchange with empty blocks. -/
def middleWitness (a b c d : Nat) : PermutationWitness (ZX.middleSwap a b c d) := by
  unfold ZX.middleSwap
  exact (((ZX.wiresCertificate a).witness.stack (ZX.blockSwapWitness b c)).stack
    (ZX.wiresCertificate d).witness).cast (by omega) (by omega)

theorem denote_gap (p m q : Nat) :
    (ZX.gapSwap p m q).denote = wireEquivalenceMatrix
      ((gapWitness p m q).permutation.trans (finCongr (gapWitness p m q).boundary)) :=
  (gapWitness p m q).denote

theorem denote_middle (a b c d : Nat) :
    (ZX.middleSwap a b c d).denote = wireEquivalenceMatrix
      ((middleWitness a b c d).permutation.trans (finCongr (middleWitness a b c d).boundary)) :=
  (middleWitness a b c d).denote

theorem scalarSqrt2_entry (y x : SQIR.Register 0) :
    ZX.scalarSqrt2.denote y x = (Real.sqrt 2 : ℂ) := by
  rw [ZX.scalar_entry, ZX.constValue_scalarSqrt2]

theorem scalarHalf_entry (y x : SQIR.Register 0) :
    ZX.scalarHalf.denote y x = (2 : ℂ)⁻¹ := by
  rw [ZX.scalar_entry, ZX.constValue_scalarHalf]

theorem scalarTwo_entry (y x : SQIR.Register 0) : ZX.scalarTwo.denote y x = 2 := by
  rw [ZX.scalar_entry, ZX.constValue_scalarTwo]

theorem scalarPhase_entry (α : ℝ) (y x : SQIR.Register 0) :
    (ZX.scalarPhase α).denote y x = phase α := by
  rw [ZX.scalar_entry, ZX.constValue_scalarPhase]

theorem scalarSqrt2Pow_entry (n : Nat) (y x : SQIR.Register 0) :
    (ZX.scalarSqrt2Pow n).denote y x = (Real.sqrt 2 : ℂ) ^ n := by
  rw [ZX.scalar_entry, ZX.constValue_scalarSqrt2Pow]

meta def arithmeticTree (e : Expr) : (fuel : Nat) → MetaM Json
  | 0 => throwError "arithmetic expression exceeded recursion budget"
  | fuel + 1 => do
  let e ← instantiateMVars e
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  let recur e := arithmeticTree e fuel
  let unary (tag : String) := do
    return Json.arr #[toJson tag, ← recur args.back!]
  let binary (tag : String) := do
    return Json.arr #[toJson tag, ← recur args[args.size - 2]!, ← recur args.back!]
  match op with
  | some ``OfNat.ofNat =>
    if args.size == 3 then
     if let some arg := args[1]? then
      if let some n ← getNatValue? arg then return toJson n
  | some ``HAdd.hAdd | some ``Add.add => if args.size <= 6 then return ← binary "add"
  | some ``HSub.hSub | some ``Sub.sub => if args.size <= 6 then return ← binary "sub"
  | some ``HMul.hMul | some ``Mul.mul => if args.size <= 6 then return ← binary "mul"
  | some ``HDiv.hDiv | some ``Div.div => if args.size <= 6 then return ← binary "div"
  | some ``Neg.neg => if args.size == 3 then return ← unary "neg"
  | some ``Inv.inv => if args.size == 3 then return ← unary "inv"
  | some ``HPow.hPow | some ``Pow.pow => if args.size <= 6 then return ← binary "pow"
  | some ``Nat.cast | some ``NatCast.natCast => return ← recur args.back!
  | some ``Complex.ofReal => return ← recur args.back!
  | some ``Complex.I => return toJson "i"
  | some ``Complex.exp => return ← unary "exp"
  | some ``Complex.mk =>
    return Json.arr #[toJson "complex", ← recur args[0]!, ← recur args[1]!]
  | some ``Real.sqrt => return ← unary "sqrt"
  | some ``Real.sin => return ← unary "sin"
  | some ``Real.cos => return ← unary "cos"
  | some ``Real.exp => return ← unary "exp"
  | some ``Real.pi => return toJson "pi"
  | some ``Star.star => if args.size == 3 then return ← unary "conj"
  | some ``DFunLike.coe =>
    -- A bundled complex conjugation is the same scalar operation as `Star.star`.
    -- Check the exact endomorphism and its input type; other bundled maps stay unsupported.
    if args.size == 6 && args[4]!.getAppFn.constName? == some ``starRingEnd then
      if ← isDefEq (← inferType args.back!) (mkConst ``Complex) then
        let conjugation ← mkAppOptM ``starRingEnd #[some (mkConst ``Complex), none, none]
        if ← isDefEq args[4]! conjugation then return ← unary "conj"
  | _ => pure ()
  if let some n := e.rawNatLit? then return toJson n
  let reduced ← withTransparency .reducible (whnf e)
  if reduced != e then return ← recur reduced
  throwError "unsupported actual entry expression: {e} ({op})"

meta def expandMatrixEntries (e : Expr) : MetaM Expr :=
  transform e (pre := fun term => do
    let args := term.getAppArgs
    if term.getAppFn.constName? == some ``HMul.hMul && args.size == 8 then
      let a := args[4]!
      let b := args[5]!
      let row := args[6]!
      let col := args[7]!
      let l ← inferType row
      let n ← inferType col
      let (m, α) ← forallTelescopeReducing (← inferType a) fun xs ty => do
        unless xs.size == 2 do throwError "expected a matrix"
        return (← inferType xs[1]!, ty)
      let h ← mkAppOptM ``Matrix.mul_apply #[some l, some m, some n, some α,
        none, none, none, some a, some b, some row, some col]
      let some (_, _, rhs) ← matchEq? (← inferType h) | throwError "expected matrix-entry equation"
      return .visit rhs
    return .continue)

meta def reduceIndices (e : Expr) : MetaM Expr :=
  transform e (pre := fun term => do
    let ty ← inferType term
    if ty.isConstOf ``Bool || ty.isConstOf ``Nat || ty.getAppFn.constName? == some ``Fin then
      return .done (← withTransparency .all (reduce term))
    return .continue)

meta def exportEntry (e : Expr) : MetaM Json := do
  let mut thms ← getSimpTheorems
  for name in [``ZX.denote, ``tensor, ``xSpiderMatrix, ``zSpiderMatrix,
      ``hadamards, ``hadamard, ``Qubit.H, ``phase, ``cupMatrix, ``capMatrix,
      ``swapMatrix, ``swapWires, ``constant, ``basis, ``finTwoEquiv,
      ``ZX.transpose, ``ZX.conjugate, ``ZX.adjoint, ``ZX.colorSwap,
      ``Matrix.transpose, ``Matrix.submatrix, ``Matrix.map, ``SQIR.Register.splitAdd,
      ``SQIR.Register.relabel, ``Matrix.instHMulOfFintypeOfMulOfAddCommMonoid,
      ``Matrix.instMulOfFintypeOfAddCommMonoid, ``dotProduct,
      ``Nat.testBit, ``Matrix.kroneckerMap, ``finSumFinEquiv,
      ``wirePermutationMatrix, ``wireEquivalenceMatrix, ``wireRegister,
      ``blockPermutation, ``ZX.blockSwap, ``ZX.gapSwap, ``ZX.middleSwap,
      ``ZX.nStack, ``ZX.nStack1, ``ZX.cast, ``registerCast,
      ``ZX.nestedPairState, ``ZX.nestedPairEffect, ``ZX.stackedCups, ``ZX.stackedCaps,
      ``bialgebraZXFixture, ``nonadjacentCircuitFixture,
      ``ZX.zGate, ``ZX.xGate, ``ZX.rzGate, ``ZX.sourceHadamard,
      ``ZX.cnotRRaw, ``ZX.cnotReverseRRaw, ``ZX.cnotHadamardReverseRaw,
      ``ZX.threeCnotRaw, ``ZX.threeCnotNormalized,
      ``cnotMatrix, ``cnotReverseMatrix, ``cnotBits, ``cnotReverseBits,
      ``SQIR.Circuit.matrix, ``SQIR.Gate.matrix, ``SQIR.qubitUnitary,
      ``SQIR.Register.cnot, ``Qubit.X, ``Qubit.Z,
      ``ZX.bellStatePrep, ``ZX.bellMeasurement, ``ZX.teleportation, ``ZX.teleportation2,
      ``VyZX.cnotCount, ``VyZX.gateCnotCount,
      ``rectangularCoefficient, ``effectCoefficient, ``vectorCoefficient, ``prefixFixture,
      ``ZX.ofMatrixDirect, ``ZX.ofMatrix, ``ZX.stateOfVector, ``ZX.zxz, ``ZX.xzx,
      ``ZX.completenessSupLeft, ``ZX.completenessSupRight, ``ZX.completenessELeft,
      ``ZX.completenessCLeft, ``ZX.completenessCRight, ``ZX.completenessInject,
      ``ZX.completenessCDuplicateMerge, ``ZX.completenessBWLeft, ``ZX.completenessBWRight,
      ``ZX.completenessNLeft, ``ZX.completenessNRight, ``ZX.completenessCosState,
      ``ZX.completenessQuarterState, ``VyZX.Completeness.redCoefficient] do
    thms ← thms.addDeclToUnfold name
  for name in [``Matrix.unitaryPerm_apply, ``Matrix.mul_apply, ``Matrix.one_apply,
      ``funext_iff, ``Fin.forall_fin_succ, ``Fin.prod_univ_succ,
      ``Matrix.UnitaryGroup.mul_val, ``Matrix.unitaryAt_apply,
      ``Finset.sum_range_succ, ``Finset.sum_apply] do
    thms ← thms.addConst name
  for name in [``Matrix.add_apply, ``ZX.denote_ofPermutation,
      ``ZX.denote_transposition, ``ZX.denote_triangle, ``ZX.denote_triangleLeft,
      ``denote_gap, ``denote_middle, ``scalarSqrt2_entry, ``scalarHalf_entry,
      ``scalarTwo_entry, ``scalarPhase_entry, ``scalarSqrt2Pow_entry,
      ``ZX.denote_scalarInvSqrt2, ``ZX.denote_pairState_apply,
      ``ZX.denote_pairEffect_apply, ``ZX.denote_procToState_apply,
      ``ZX.denote_stateToProc_apply, ``ZX.denote_nestedPairState_apply,
      ``ZX.denote_nestedPairEffect_apply, ``ZX.denote_stackedCups_apply,
      ``ZX.denote_stackedCaps_apply, ``ZX.pair_loop_apply,
      ``ZX.denote_state0, ``ZX.denote_state1, ``ZX.denote_statePlus,
      ``ZX.denote_stateMinus, ``ZX.denote_basisState, ``ZX.denote_uniformState] do
    thms ← thms.addConst name (post := false)
  for name in [``ZX.denote_cnotRaw, ``ZX.denote_cnotReverseRaw,
      ``ZX.denote_cnotNormalized, ``ZX.denote_cnotReverseNormalized,
      ``ZX.denote_ingestGate, ``ZX.denote_ingestGateRaw,
      ``ZX.denote_ingestCircuit, ``ZX.denote_ingestCircuitRaw,
      ``ZX.denote_placeOne_apply, ``Matrix.unitaryPerm_mul_apply,
      ``controlizer_entry, ``controlledHalf_export_entry, ``twoControlizer_export_entry,
      ``ZX.denote_sumControlizer_apply, ``ZX.denote_add, ``ZX.denote_sum,
      ``ZX.denote_finiteSum, ``ZX.denote_scale, ``ZX.denote_basisRankOne,
      ``ZX.denote_transpose, ``ZX.denote_conjugate, ``ZX.denote_adjoint,
      ``VyZX.Completeness.xMerge_entry, ``VyZX.Completeness.cMerge_entry,
      ``VyZX.Completeness.cLeftFinish_entry, ``VyZX.Completeness.cRightFinish_entry,
      ``VyZX.Completeness.NBridge_entry] do
    thms ← thms.addConst name (post := false)
  let ctx ← Simp.mkContext { maxSteps := 1000000, unfoldPartialApp := true, decide := true }
    (simpTheorems := #[thms])
  let (first, _) ← simp e ctx #[← Simp.getSimprocs]
  let mut result := first
  for _ in [:10] do
    let before := result.expr
    let expanded ← expandMatrixEntries result.expr
    let expanded ← reduceIndices expanded
    let (r, _) ← simp expanded ctx #[← Simp.getSimprocs]
    result ← result.mkEqTrans r
    if result.expr == before then break
  let proof ← result.getProof' e
  let equality ← mkEq e result.expr
  let proof ← instantiateMVars proof
  let equality ← instantiateMVars equality
  if proof.hasMVar || equality.hasMVar then
    throwError "normalization equality contains unresolved metavariables"
  let declarationName ← mkFreshUserName `VyZXExport.checkedEntry
  addDecl <| .thmDecl {
    name := declarationName
    levelParams := []
    type := equality
    value := proof
  }
  arithmeticTree result.expr 1000

elab "#zx_export " label:str n:num m:num diagram:term : command => do
  liftTermElabM do
    let nVal := n.getNat
    let mVal := m.getNat
    let mut entries : Array Json := #[]
    for row in [:2 ^ mVal] do
      for col in [:2 ^ nVal] do
        let rowStx := quote row
        let colStx := quote col
        let expr ← Term.elabTerm (← `((show VyZX.Operator $n $m from
          VyZX.ZX.denote $diagram) (basis $m $rowStx) (basis $n $colStx))) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let expr ← instantiateMVars expr
        entries := entries.push (← exportEntry expr)
    let record := Json.mkObj [("name", toJson label.getString),
      ("inputs", toJson nVal), ("outputs", toJson mVal), ("entries", toJson entries)]
    liftM (m := IO) (n := TermElabM) do
      let output ← IO.getStdout
      output.putStrLn s!"ZXJSON {record.compress}"
      output.flush

end VyZXExport

open VyZX VyZXExport

#zx_export "empty" 0 0 ZX.empty
#zx_export "wire" 1 1 ZX.wire
#zx_export "cup" 0 2 ZX.cup
#zx_export "cap" 2 0 ZX.cap
#zx_export "swap" 2 2 ZX.swap
#zx_export "hadamard" 1 1 ZX.box
#zx_export "z00_zero" 0 0 (ZX.zSpider 0 0 0)
#zx_export "z00_pi" 0 0 (ZX.zSpider 0 0 Real.pi)
#zx_export "x00_quarter" 0 0 (ZX.xSpider 0 0 (Real.pi / 4))
#zx_export "z_state_negative" 0 1 (ZX.zSpider 0 1 (-Real.pi / 3))
#zx_export "z_effect_pi" 1 0 (ZX.zSpider 1 0 Real.pi)
#zx_export "z_rectangular" 2 1 (ZX.zSpider 2 1 (Real.pi / 3))
#zx_export "x_rectangular" 1 2 (ZX.xSpider 1 2 (-Real.pi / 2))
#zx_export "stack_asymmetric" 1 2
  (ZX.stack (ZX.zSpider 0 1 (Real.pi / 3)) ZX.box)
#zx_export "compose_asymmetric" 1 1
  (ZX.compose ZX.box (ZX.zSpider 1 1 (Real.pi / 3)))
#zx_export "transpose_asymmetric" 1 2
  (ZX.transpose (ZX.compose (ZX.zSpider 2 1 (Real.pi / 3)) ZX.box))
#zx_export "conjugate_asymmetric" 1 1
  (ZX.conjugate (ZX.compose ZX.box (ZX.zSpider 1 1 (Real.pi / 3))))
#zx_export "adjoint_asymmetric" 1 2
  (ZX.adjoint (ZX.compose (ZX.zSpider 2 1 (Real.pi / 3)) ZX.box))
#zx_export "colorswap_asymmetric" 1 1
  (ZX.colorSwap (ZX.compose ZX.box (ZX.zSpider 1 1 (Real.pi / 3))))

#zx_export "triangle" 1 1 ZX.triangle
#zx_export "triangle_left" 1 1 ZX.triangleLeft
#zx_export "repeat_empty" 0 0 ((ZX.zSpider 2 1 (Real.pi / 3)).nStack 0)
#zx_export "repeat_hadamard" 2 2 (ZX.box.nStack1 2)
#zx_export "cycle3" 3 3
  (ZX.ofPermutation (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2))
#zx_export "cycle3_inverse" 3 3
  (ZX.ofPermutation (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1))
#zx_export "cycle3_compose" 3 3
  ((ZX.ofPermutation (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)).compose
    (ZX.transposition 0 1))
#zx_export "nonadjacent_swap" 4 4 (ZX.transposition (0 : Fin 4) 3)
#zx_export "permutation_zero" 0 0 (ZX.ofPermutation (1 : Equiv.Perm (Fin 0)))
#zx_export "permutation_one" 1 1 (ZX.ofPermutation (1 : Equiv.Perm (Fin 1)))
#zx_export "block_unequal" 3 3 (ZX.blockSwap 1 2)
#zx_export "block_empty_left" 3 3 (ZX.blockSwap 0 3)
#zx_export "block_empty_right" 3 3 (ZX.blockSwap 3 0)
#zx_export "gap_unequal" 4 4 (ZX.gapSwap 1 1 2)
#zx_export "middle_empty" 4 4 (ZX.middleSwap 1 1 2 0)

-- These scalar fixtures use concrete primitive-generator paths. The general
-- polar `ofConst` construction is covered by universal kernel clients separately.
#zx_export "scalar_zero_primitive" 0 0 (ZX.zSpider 0 0 Real.pi)
#zx_export "scalar_one_primitive" 0 0 ZX.empty
#zx_export "scalar_minus_one_primitive" 0 0 (ZX.scalarPhase Real.pi)
#zx_export "scalar_i_primitive" 0 0 (ZX.scalarPhase (Real.pi / 2))
#zx_export "scalar_inverse_root" 0 0 ZX.scalarInvSqrt2
#zx_export "scalar_two" 0 0 ZX.scalarTwo
#zx_export "scalar_root" 0 0 ZX.scalarSqrt2
#zx_export "scalar_half" 0 0 ZX.scalarHalf
#zx_export "scalar_root_power_three" 0 0 (ZX.scalarSqrt2Pow 3)
#zx_export "scalar_general_primitive" 0 0
  ((ZX.xSpider 0 1 (Real.pi / 3)).compose (ZX.zSpider 1 0 (Real.pi / 5)))

#zx_export "pair_state_zero" 0 0 (ZX.pairState 0)
#zx_export "pair_effect_zero" 0 0 (ZX.pairEffect 0)
#zx_export "pair_state_two" 0 4 (ZX.pairState 2)
#zx_export "pair_effect_two" 4 0 (ZX.pairEffect 2)
#zx_export "nested_pair_state_two" 0 4 (ZX.nestedPairState 2)
#zx_export "nested_pair_effect_two" 4 0 (ZX.nestedPairEffect 2)
#zx_export "stacked_cups_two" 0 4 (ZX.stackedCups 2)
#zx_export "stacked_caps_two" 4 0 (ZX.stackedCaps 2)
#zx_export "stacked_cups_three" 0 6 (ZX.stackedCups 3)
#zx_export "pair_closure_two" 0 0 ((ZX.pairState 2).compose (ZX.pairEffect 2))
#zx_export "pair_yank_two" 2 2
  (((ZX.pairState 2).stack (ZX.wires 2)).compose ((ZX.wires 2).stack (ZX.pairEffect 2)))

#zx_export "choi_rectangular" 0 3
  (((ZX.zSpider 2 1 (Real.pi / 3)).compose ZX.box).procToState)
#zx_export "choi_rectangular_roundtrip" 2 1
  (((ZX.zSpider 2 1 (Real.pi / 3)).compose ZX.box).procToState.stateToProc)
#zx_export "state_process_rectangular" 1 2
  (ZX.stateToProc (n := 1) (m := 2)
    ((ZX.zSpider 0 1 (Real.pi / 7)).stack (ZX.xSpider 0 2 (Real.pi / 3))))
#zx_export "state_roundtrip_rectangular" 0 3
  ((ZX.stateToProc (n := 1) (m := 2)
    ((ZX.zSpider 0 1 (Real.pi / 7)).stack (ZX.xSpider 0 2 (Real.pi / 3)))).procToState)
#zx_export "choi_effect_transpose" 0 1 ((ZX.zSpider 1 0 (Real.pi / 2)).procToState)
#zx_export "choi_effect_conjugate" 0 1
  ((ZX.zSpider 1 0 (Real.pi / 2)).conjugate.procToState)
#zx_export "choi_zero_input" 0 2 ((ZX.zSpider 0 2 (Real.pi / 7)).procToState)
#zx_export "choi_zero_output" 0 2 ((ZX.zSpider 2 0 (Real.pi / 7)).procToState)
#zx_export "choi_vacuum" 0 0 ZX.empty.procToState

#zx_export "state_zero" 0 1 ZX.state0
#zx_export "state_one" 0 1 ZX.state1
#zx_export "state_plus" 0 1 ZX.statePlus
#zx_export "state_minus" 0 1 ZX.stateMinus
#zx_export "state_basis_010" 0 3 (ZX.basisState ![false, true, false])
#zx_export "state_basis_vacuum" 0 0 (ZX.basisState (fun q : Fin 0 => q.elim0))
#zx_export "state_uniform_vacuum" 0 0 (ZX.uniformState 0)
#zx_export "state_uniform_three" 0 3 (ZX.uniformState 3)

#zx_export "hopf_zx_phased" 1 1
  ((ZX.zSpider 1 2 (Real.pi / 3)).compose (ZX.xSpider 2 1 (-Real.pi / 5)))
#zx_export "hopf_xz_phased" 1 1
  ((ZX.xSpider 1 2 (Real.pi / 3)).compose (ZX.zSpider 2 1 (-Real.pi / 5)))
#zx_export "red_pair_pi" 0 2 (ZX.xSpider 0 2 Real.pi)
#zx_export "copy_green_state" 0 1
  ((ZX.zSpider 0 1 0).compose (ZX.xSpider 1 1 (Real.pi / 7)))
#zx_export "copy_red_state" 0 1
  ((ZX.xSpider 0 1 0).compose (ZX.zSpider 1 1 (Real.pi / 7)))

-- V4 finite source diagrams: zero connecting wires deliberately remain separate.
#zx_export "green_fusion_two_wires" 0 0
  ((ZX.zSpider 0 2 (Real.pi / 3)).compose (ZX.zSpider 2 0 (-Real.pi / 5)))
#zx_export "red_fusion_three_wires" 1 2
  ((ZX.xSpider 1 3 (Real.pi / 3)).compose (ZX.xSpider 3 2 (-Real.pi / 5)))
#zx_export "green_disconnected" 1 1
  ((ZX.zSpider 1 0 (Real.pi / 3)).compose (ZX.zSpider 0 1 (-Real.pi / 5)))
#zx_export "green_nullary_product" 0 0
  ((ZX.zSpider 0 0 0).compose (ZX.zSpider 0 0 0))
#zx_export "green_negative_period" 0 2 (ZX.zSpider 0 2 (Real.pi / 3 - 4 * Real.pi))
#zx_export "raw_copy_even_fanout" 0 3
  ((ZX.xSpider 0 1 0).compose (ZX.zSpider 1 3 (Real.pi / 3)))
#zx_export "raw_copy_odd_fanout" 0 3
  ((ZX.xSpider 0 1 Real.pi).compose (ZX.zSpider 1 3 (Real.pi / 3)))
#zx_export "raw_copy_odd_zero_outputs" 0 0
  ((ZX.xSpider 0 1 Real.pi).compose (ZX.zSpider 1 0 (Real.pi / 3)))
#zx_export "pi_copy_green_state" 0 3
  ((ZX.zSpider 0 3 (Real.pi / 3)).compose ((ZX.xSpider 1 1 Real.pi).nStack1 3))
#zx_export "pi_copy_green_nullary" 0 0
  ((ZX.zSpider 0 0 (Real.pi / 3)).compose ((ZX.xSpider 1 1 Real.pi).nStack1 0))

#zx_export "bialgebra_zx_expanded" 2 2 bialgebraZXFixture
#zx_export "bialgebra_phase_spectator" 3 3
  (bialgebraZXFixture.stack (ZX.zSpider 1 1 (Real.pi / 3)))
#zx_export "hopf_three_internal" 0 0
  ((ZX.zSpider 0 3 (Real.pi / 3)).compose (ZX.xSpider 3 0 (-Real.pi / 5)))
#zx_export "hopf_four_internal" 0 0
  ((ZX.zSpider 0 4 (Real.pi / 3)).compose (ZX.xSpider 4 0 (-Real.pi / 5)))
#zx_export "basis_one_green_fanout" 0 3
  (ZX.state1.compose (ZX.zSpider 1 3 (Real.pi / 3)))
#zx_export "triangle_spider_cancellation" 1 1
  (((ZX.zSpider 1 2 0).compose (ZX.triangleLeft.stack ZX.triangle)).compose (ZX.zSpider 2 1 0))

-- V5 actual gate graphs and the existing SQIR coordinate/circuit boundary.
#zx_export "gate_z" 1 1 ZX.zGate
#zx_export "gate_x" 1 1 ZX.xGate
#zx_export "gate_rz" 1 1 (ZX.rzGate (Real.pi / 3))
#zx_export "source_hadamard_phase" 1 1 ZX.sourceHadamard
#zx_export "cnot_raw" 2 2 ZX.cnotRaw
#zx_export "cnot_r_raw" 2 2 ZX.cnotRRaw
#zx_export "cnot_reverse_raw" 2 2 ZX.cnotReverseRaw
#zx_export "cnot_reverse_r_raw" 2 2 ZX.cnotReverseRRaw
#zx_export "cnot_hadamard_reverse_raw" 2 2 ZX.cnotHadamardReverseRaw
#zx_export "cnot_normalized" 2 2 ZX.cnotNormalized
#zx_export "cnot_reverse_normalized" 2 2 ZX.cnotReverseNormalized
#zx_export "cnot_raw_double" 2 2 (ZX.cnotRRaw.compose ZX.cnotRaw)
#zx_export "three_cnots_raw" 2 2 ZX.threeCnotRaw
#zx_export "three_cnots_normalized" 2 2 ZX.threeCnotNormalized

#zx_export "ingest_cnot_01" 3 3 (ZX.ingestGate (SQIR.Gate.cx (0 : Fin 3) 1 (by decide)))
#zx_export "ingest_cnot_02" 3 3 (ZX.ingestGate (SQIR.Gate.cx (0 : Fin 3) 2 (by decide)))
#zx_export "ingest_cnot_10" 3 3 (ZX.ingestGate (SQIR.Gate.cx (1 : Fin 3) 0 (by decide)))
#zx_export "ingest_cnot_12" 3 3 (ZX.ingestGate (SQIR.Gate.cx (1 : Fin 3) 2 (by decide)))
#zx_export "ingest_cnot_20" 3 3 (ZX.ingestGate (SQIR.Gate.cx (2 : Fin 3) 0 (by decide)))
#zx_export "ingest_cnot_21" 3 3 (ZX.ingestGate (SQIR.Gate.cx (2 : Fin 3) 1 (by decide)))
#zx_export "ingest_cnot_02_raw" 3 3 (ZX.ingestGateRaw (SQIR.Gate.cx (0 : Fin 3) 2 (by decide)))
#zx_export "ingest_cnot_20_raw" 3 3 (ZX.ingestGateRaw (SQIR.Gate.cx (2 : Fin 3) 0 (by decide)))
#zx_export "ingest_rational_pi" 3 3 (ZX.ingestGate (SQIR.Gate.phase (1 / 3) (2 : Fin 3)))
#zx_export "place_nonunitary_triangle" 3 3 (ZX.placeOne (1 : Fin 3) ZX.triangle)
#zx_export "ingest_multiple_cnots" 3 3 (ZX.ingestCircuit nonadjacentCircuitFixture)
#zx_export "ingest_multiple_cnots_raw" 3 3 (ZX.ingestCircuitRaw nonadjacentCircuitFixture)
#zx_export "ingest_empty_vacuum" 0 0 (ZX.ingestCircuit ([] : SQIR.Circuit 0))
#zx_export "ingest_empty_two" 2 2 (ZX.ingestCircuitRaw ([] : SQIR.Circuit 2))

#zx_export "bell_preparation" 0 2 ZX.bellStatePrep
#zx_export "bell_measurement_11" 2 0 (ZX.bellMeasurement 1 1)
#zx_export "teleportation_00" 1 1 (ZX.teleportation 0 0)
#zx_export "teleportation_01" 1 1 (ZX.teleportation 0 1)
#zx_export "teleportation_10" 1 1 (ZX.teleportation 1 0)
#zx_export "teleportation_11" 1 1 (ZX.teleportation 1 1)
#zx_export "teleportation_23" 1 1 (ZX.teleportation 2 3)
#zx_export "teleportation2_00" 1 1 (ZX.teleportation2 0 0)
#zx_export "teleportation2_01" 1 1 (ZX.teleportation2 0 1)
#zx_export "teleportation2_10" 1 1 (ZX.teleportation2 1 0)
#zx_export "teleportation2_11" 1 1 (ZX.teleportation2 1 1)
#zx_export "teleportation2_23" 1 1 (ZX.teleportation2 2 3)

-- V6: both control columns, exact sums and the two ordinary-graph matrix constructions.
#zx_export "control_empty" 1 0 (ZX.controlizer ZX.empty)
#zx_export "control_nullary_zero" 1 0 (ZX.controlizer (ZX.zSpider 0 0 Real.pi))
#zx_export "control_half" 1 0 ZX.controlledHalf
#zx_export "control_two" 1 0 ZX.twoControlizer
#zx_export "control_wire" 1 2 (ZX.controlizer ZX.wire)
#zx_export "control_hadamard" 1 2 (ZX.controlizer ZX.box)
#zx_export "control_cup" 1 2 (ZX.controlizer ZX.cup)
#zx_export "control_cap" 1 2 (ZX.controlizer ZX.cap)
#zx_export "control_swap" 1 4 (ZX.controlizer ZX.swap)
#zx_export "control_green_rectangular" 1 3 (ZX.controlizer (ZX.zSpider 1 2 (Real.pi / 3)))
#zx_export "control_compose_correction" 1 2
  (ZX.controlizer (ZX.box.compose (ZX.zSpider 1 1 (Real.pi / 3))))
#zx_export "control_stack_shuffle" 1 4
  (ZX.controlizer ((ZX.zSpider 1 1 (Real.pi / 3)).stack (ZX.xSpider 1 1 (-Real.pi / 5))))
#zx_export "controlled_sum_vacuum" 1 0 (ZX.sumControlizer ZX.controlledHalf ZX.twoControlizer)
#zx_export "controlled_sum_hadamard" 1 2
  (ZX.sumControlizer (ZX.controlizer ZX.box) (ZX.controlizer ZX.box))
#zx_export "add_vacuum" 0 0 (ZX.add ZX.empty ZX.empty)
#zx_export "add_hadamard_phase" 1 1 (ZX.add ZX.box (ZX.zSpider 1 1 (Real.pi / 3)))
#zx_export "add_rectangular_states" 0 2
  (ZX.add (ZX.zSpider 0 2 (Real.pi / 3)) (ZX.xSpider 0 2 (-Real.pi / 5)))
#zx_export "sum_empty" 1 1 (ZX.sum prefixFixture 0)
#zx_export "sum_singleton" 1 1 (ZX.sum prefixFixture 1)
#zx_export "sum_three" 1 1 (ZX.sum prefixFixture 3)
#zx_export "synthesize_rectangular_choi" 1 2 (ZX.ofMatrix rectangularCoefficient)
#zx_export "synthesize_rectangular_direct" 1 2 (ZX.ofMatrixDirect rectangularCoefficient)
#zx_export "synthesize_effect_direct" 2 0 (ZX.ofMatrixDirect effectCoefficient)
#zx_export "synthesize_vector" 0 2 (ZX.stateOfVector vectorCoefficient)
#zx_export "synthesize_vacuum" 0 0
  (ZX.ofMatrixDirect (fun _ _ : SQIR.Register 0 => (1 : ℂ) + Complex.I / 2))
#zx_export "synthesize_rectangular_zero" 1 2 (ZX.ofMatrixDirect (0 : Operator 1 2))

-- V7 Euler: explicit finite real-angle words; canonical arg/acos synthesis stays in kernel clients.
#zx_export "euler_word_identity" 1 1 (ZX.zxz 0 0 0)
#zx_export "euler_word_diagonal" 1 1 (ZX.zxz (Real.pi / 3) 0 (-Real.pi / 7))
#zx_export "euler_word_antidiagonal" 1 1 (ZX.zxz 0 Real.pi 0)
#zx_export "euler_word_general" 1 1 (ZX.zxz (Real.pi / 7) (-Real.pi / 3) (Real.pi / 5))
#zx_export "euler_word_global_phase" 1 1
  ((ZX.scalarPhase (Real.pi / 4)).stack
    (ZX.zxz (Real.pi / 7) (-Real.pi / 3) (Real.pi / 5)))
#zx_export "euler_balanced_x_primitive" 1 1
  ((ZX.scalarPhase (Real.pi / 7)).stack (ZX.xSpider 1 1 (-2 * (Real.pi / 7))))
#zx_export "euler_balanced_z_primitive" 1 1
  ((ZX.scalarPhase (-Real.pi / 5)).stack (ZX.zSpider 1 1 (-2 * (-Real.pi / 5))))

-- V7's five named rule families: actual primitive paths, including zero/cancelling cases.
#zx_export "completeness_sup_zero_left" 0 1 (ZX.completenessSupLeft 0)
#zx_export "completeness_sup_zero_right" 0 1 (ZX.completenessSupRight 0)
#zx_export "completeness_sup_phase_left" 0 1 (ZX.completenessSupLeft (Real.pi / 7))
#zx_export "completeness_sup_phase_right" 0 1 (ZX.completenessSupRight (Real.pi / 7))
#zx_export "completeness_e" 0 0 ZX.completenessELeft
#zx_export "completeness_bw_left" 1 1 ZX.completenessBWLeft
#zx_export "completeness_bw_right" 1 1 ZX.completenessBWRight
#zx_export "completeness_c_zero_left" 1 3 (ZX.completenessCLeft 0 0 0)
#zx_export "completeness_c_zero_right" 1 3 (ZX.completenessCRight 0 0 0)
#zx_export "completeness_c_phase_left" 1 3
  (ZX.completenessCLeft (Real.pi / 7) (-Real.pi / 3) (Real.pi / 5))
#zx_export "completeness_c_phase_right" 1 3
  (ZX.completenessCRight (Real.pi / 7) (-Real.pi / 3) (Real.pi / 5))
#zx_export "completeness_n_phase_left" 0 1
  (ZX.completenessNLeft (Real.pi / 3) (Real.pi / 3) (Real.pi / 7) (Real.pi / 7))
#zx_export "completeness_n_phase_right" 0 1
  (ZX.completenessNRight (Real.pi / 3) (Real.pi / 7))
#zx_export "completeness_n_cancellation_left" 0 1 (ZX.completenessNLeft 0 0 0 Real.pi)
#zx_export "completeness_n_cancellation_right" 0 1
  (ZX.completenessNRight (Real.pi / 2) (Real.pi / 5))
