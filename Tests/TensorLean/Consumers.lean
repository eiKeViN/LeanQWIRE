/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean
public import Mathlib.Data.ZMod.Basic

/-!
# Independent semantic boundary consumers

These examples fix expected answers for partial support, multiplicities, empty boundaries,
tensor operations and expression binders. The concrete carriers and asymmetric coefficients
are chosen to distinguish changes in the intended semantics.
-/

open TensorLean

namespace Tests.TensorLean.Consumers

/-- The carrier is infinite; only two selected values participate in summation. -/
private def sparse : Domain ℕ := ⟨[2, 5]⟩

example : sparse.sum (fun n => n) = 7 := by decide

/-- Multiplicity belongs to raw enumeration semantics, before no-duplicates laws apply. -/
private def doubled : Domain ℕ := ⟨[0, 0]⟩

example : doubled.sum (fun _ => (1 : ℕ)) = 2 := by decide

example : ¬ doubled.WellFormed := by simp [doubled, Domain.WellFormed]

/-- A selected-domain delta cannot pick a value outside the selected domain. -/
example : sparse.sum (fun n => if n = 3 then (19 : ℕ) else 0) = 0 := by decide

example : sparse.sum (fun n => if n = 5 then n + 1 else 0) = 6 := by decide

/-- There is one empty assignment, even when the selected scalar domain is empty. -/
example : ((⟨[]⟩ : Domain ℕ).power 0).sum (fun _ => (1 : ℕ)) = 1 := by decide

example : ((⟨[]⟩ : Domain ℕ).power 1).sum (fun _ => (1 : ℕ)) = 0 := by decide

/-- Two duplicate choices in each of two coordinates give four assignments. -/
example : (doubled.power 2).sum (fun _ => (1 : ℕ)) = 4 := by decide

/-- Instantiating an outer binder must retain the binder introduced by the inner sum. -/
example :
    (Expr.sum (.atom () [.bound 1] [.bound 0, .free ()]) : Expr Unit Unit 1).instantiate
      (.free ()) =
    (.sum (.atom () [.free ()] [.bound 0, .free ()])) := by decide

/-- Moving a free variable to the ambient bound variable must cross both new binders. -/
example :
    (Expr.sum (.sum (.atom () [.free (), .bound 2] [.bound 1, .bound 0])) :
      Expr Unit Unit 1).rename (fun _ => (.bound 0 : Var Unit 1)) =
    (.sum (.sum (.atom () [.bound 2, .bound 2] [.bound 1, .bound 0]))) := by decide

/-- An asymmetric interpreter makes input/output order and repeated ports observable. -/
private def weights (_ : Unit) (lower upper : List ℕ) : ℕ := lower.sum + 10 * upper.sum

private def valuation : Var Bool 0 → ℕ
  | .free true => 2
  | .free false => 5
  | .bound i => Fin.elim0 i

example : Expr.eval sparse weights (.atom () [.free true] [.free false]) valuation = 52 := by
  decide

example : Expr.eval sparse weights (.atom () [.free false] [.free true]) valuation = 25 := by
  decide

example : Expr.eval sparse weights (.atom () [.free true, .free true] []) valuation = 4 := by
  decide

/-- A closed loop retains the size of the selected enumeration. -/
example : Expr.eval sparse weights (.sum (.delta (.bound 0) (.bound 0))) valuation = 2 := by
  decide

example : Expr.eval doubled weights (.sum (.delta (.bound 0) (.bound 0))) valuation = 2 := by
  decide

/-- Delta substitution would be false for this value outside the selected support. -/
example : Expr.eval sparse weights (.sum (.delta (.bound 0) (.free true)))
    (fun _ => 3 : Var Bool 0 → ℕ) = 0 := by decide

/-- Two independent summation binders must remain independent when products are flattened. -/
private def independentSums : Expr Unit Bool 0 :=
  .mul (.sum (.atom () [.bound 0] [])) (.sum (.atom () [] [.bound 0]))

example : Expr.eval sparse weights independentSums valuation = 490 := by decide

/-- The inner sum uses its own variable and the shared variable from the outer scope. -/
private def sharedOuter : Expr Unit Bool 0 :=
  .sum (.mul (.sum (.atom () [.bound 0] [.bound 1])) (.atom () [.bound 0] []))

example : Expr.eval sparse weights sharedOuter valuation = 629 := by decide

example : independentSums.normalize.eval sparse weights valuation = 490 := by decide

example : sharedOuter.normalize.eval sparse weights valuation = 629 := by decide

/-- The contracted variable occurs beneath another binder; substitution must cross it. -/
private def beneathBinder : Expr Unit Bool 1 :=
  .sum (.atom () [.bound 1] [.bound 0])

example : Expr.eval sparse weights
    (.sum (.mul (.delta (.bound 0) (.free true)) beneathBinder)) valuation = 74 := by
  decide

example : Expr.eval sparse weights (beneathBinder.contractBoundLeft (.free true))
    valuation = 74 := by decide

/-- Removing a reflexive delta keeps its summation binder and therefore the loop scalar. -/
example : Expr.eval sparse weights
    (.sum (.delta (.bound 0) (.bound 0)) : Expr Unit Bool 0).simplify valuation = 2 := by
  decide

/-- Tensor equivalence observes selected values; it does not assert global function equality. -/
private def everywhereOne : Tensor ℕ ℕ 1 1 := fun _ _ => 1

private def oneOnSparse : Tensor ℕ ℕ 1 1 :=
  fun v w => if (v 0 = 2 ∨ v 0 = 5) ∧ (w 0 = 2 ∨ w 0 = 5) then 1 else 0

example : Tensor.EqOn sparse everywhereOne oneOnSparse := by
  intro v w hv hw
  have hv0 := (Domain.supported_power sparse 1 v).mp hv 0
  have hw0 := (Domain.supported_power sparse 1 w).mp hw 0
  simp only [Domain.Supported, sparse, List.mem_cons, List.not_mem_nil, or_false] at hv0 hw0
  simp [everywhereOne, oneOnSparse, hv0, hw0]

example : everywhereOne ≠ oneOnSparse := by
  intro h
  have h0 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp [everywhereOne, oneOnSparse] at h0

/-- Repeated scalar-domain values remain repeated in tensor composition. -/
example : Tensor.compose doubled (Tensor.identity 1 : Tensor ℕ ℕ 1 1)
    (Tensor.identity 1) (fun _ => 0) (fun _ => 0) = 2 := by decide

/-- Composition along a zero-width boundary uses one empty assignment. -/
example : Tensor.compose (⟨[]⟩ : Domain ℕ) (fun _ _ => (3 : ℕ) : Tensor ℕ ℕ 0 0)
    (fun _ _ => 7) Fin.elim0 Fin.elim0 = 21 := by decide

/-- Closing one identity wire retains the selected-domain dimension scalar. -/
example : Tensor.contract (n := 0) (m := 0) (k := 1) sparse
    (Tensor.identity 1 : Tensor ℕ ℕ (0 + 1) (0 + 1))
    Fin.elim0 Fin.elim0 = 2 := by decide

/-- Native quotient scalars are accepted: a two-value loop vanishes in characteristic two. -/
example : Expr.eval sparse (fun (_ : Unit) _ _ => (0 : ZMod 2))
    (.sum (.delta (.bound 0) (.bound 0))) valuation = 0 := by decide

/-- A symbolic sum binds an internal wire while free names identify distinct boundary sides. -/
private def boundaryExpr : Expr Unit (Fin 1 ⊕ Fin 1) 0 :=
  .sum (.mul (.atom () [.free (.inl 0)] [.bound 0])
    (.delta (.bound 0) (.free (.inr 0))))

example : Expr.toTensor sparse weights boundaryExpr (fun _ => 2) (fun _ => 5) = 52 := by
  decide

/-- The universal symbolic normalization theorem transports to exact tensor equality. -/
example : Expr.toTensor sparse weights boundaryExpr.normalize.toExpr =
    Expr.toTensor sparse weights boundaryExpr :=
  Expr.toTensor_congr sparse weights (Expr.normalize_correct sparse weights boundaryExpr)

end Tests.TensorLean.Consumers
