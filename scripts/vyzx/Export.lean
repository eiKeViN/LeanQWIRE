import VyZX.CoreData.ZXCore
import VyZX.CoreData.Triangle
import VyZX.CoreData.StackSemantics
import VyZX.Permutations.CertifiedSynthesis
import VyZX.Permutations.Blocks
import VyZX.Permutations.Boundary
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
  | some ``HPow.hPow | some ``Pow.pow => return ← binary "pow"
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
  | some ``Star.star => return ← unary "conj"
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
      ``Matrix.transpose, ``Matrix.submatrix, ``SQIR.Register.splitAdd,
      ``SQIR.Register.relabel, ``Matrix.instHMulOfFintypeOfMulOfAddCommMonoid,
      ``Matrix.instMulOfFintypeOfAddCommMonoid, ``dotProduct,
      ``Nat.testBit, ``Matrix.kroneckerMap, ``finSumFinEquiv,
      ``wirePermutationMatrix, ``wireEquivalenceMatrix, ``wireRegister,
      ``blockPermutation, ``ZX.blockSwap, ``ZX.gapSwap, ``ZX.middleSwap,
      ``ZX.nStack, ``ZX.nStack1, ``ZX.cast, ``registerCast] do
    thms ← thms.addDeclToUnfold name
  for name in [``Matrix.unitaryPerm_apply, ``Matrix.mul_apply, ``Matrix.one_apply,
      ``funext_iff, ``Fin.forall_fin_succ] do
    thms ← thms.addConst name
  for name in [``ZX.denote_ofPermutation,
      ``ZX.denote_transposition, ``ZX.denote_triangle, ``ZX.denote_triangleLeft,
      ``denote_gap, ``denote_middle] do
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
    logInfo m!"ZXJSON {record.compress}"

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
