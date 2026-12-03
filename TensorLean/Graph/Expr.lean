/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Basic
public import TensorLean.Graph.RawSum
public import TensorLean.Graph.Semantics
public import TensorLean.Expr.Tensor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Boundary hypergraphs as scoped tensor expressions

A finite indexed graph contributes one summation binder for every vertex, one atom for
every edge identity and one delta for every boundary occurrence. In particular, an isolated
vertex is a binder even when it occurs in no atom or boundary delta.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Expr

variable {G F A R : Type*} [DecidableEq A] [CommSemiring R]

/-- Multiply an ordered list of expressions. -/
def product {n : ℕ} (es : List (Expr G F n)) : Expr G F n := es.foldr Expr.mul Expr.one

@[simp] theorem eval_product {n : ℕ} (d : Domain A)
    (I : G → List A → List A → R) (es : List (Expr G F n)) (ρ : Var F n → A) :
    (product es).eval d I ρ = (es.map (fun e => e.eval d I ρ)).prod := by
  induction es with
  | nil => rfl
  | cons e es h =>
      change e.eval d I ρ * (product es).eval d I ρ = _
      rw [h]
      rfl

/-- Combine free values with an assignment to all currently bound indices. -/
def valuation {n : ℕ} (σ : F → A) (ρ : Fin n → A) : Var F n → A
  | .free x => σ x
  | .bound i => ρ i

omit [DecidableEq A] in
@[simp] theorem extend_valuation {n : ℕ} (a : A) (σ : F → A) (ρ : Fin n → A) :
    Var.extend a (valuation σ ρ) = valuation σ (Fin.cons a ρ) := by
  funext x
  cases x with
  | free x => rfl
  | bound i => exact Fin.cases rfl (fun _ => rfl) i

/-- Close all bound indices. Each index is retained once, including unused vertices. -/
def close : {n : ℕ} → Expr G F n → Expr G F 0
  | 0, e => e
  | _ + 1, e => close (.sum e)

omit [DecidableEq A] in
private theorem power_sum_succ (d : Domain A) (n : ℕ) (f : (Fin (n + 1) → A) → R) :
    (d.power (n + 1)).sum f = d.sum (fun a => (d.power n).sum (fun ρ => f (Fin.cons a ρ))) := by
  simp [Domain.power, Domain.sum, List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def]

/-- Closing binders sums over every selected assignment, with raw multiplicities. -/
theorem eval_close (d : Domain A) (I : G → List A → List A → R)
    {n : ℕ} (e : Expr G F n) (σ : F → A) :
    e.close.eval d I (valuation σ Fin.elim0) =
      (d.power n).sum (fun ρ => e.eval d I (valuation σ ρ)) := by
  induction n with
  | zero => simp [close, Domain.power, Domain.sum]
  | succ n ih =>
      change (Expr.sum e).close.eval d I (valuation σ Fin.elim0) = _
      rw [ih, power_sum_succ]
      simp only [eval, extend_valuation]
      exact Domain.sum_comm (d.power n) d (fun ρ a => e.eval d I (valuation σ (Fin.cons a ρ)))

end TensorLean.Expr

namespace TensorLean.Hypergraph

variable {G A R : Type*} {v e n m : ℕ}

/-- The summand of a finite indexed graph: all edges and ordered boundary deltas. -/
def exprBody (g : Hypergraph G (Fin v) (Fin e) n m) : Expr G (Fin n ⊕ Fin m) v :=
  .mul
    (Expr.product (List.ofFn fun i =>
      Expr.atom (g.edge i).label ((g.edge i).inputs.map Var.bound)
        ((g.edge i).outputs.map Var.bound)))
    (.mul
      (Expr.product (List.ofFn fun i => Expr.delta (.free (.inl i)) (.bound (g.inputs i))))
      (Expr.product (List.ofFn fun i => Expr.delta (.free (.inr i)) (.bound (g.outputs i)))))

/-- Turn a finite indexed graph into a closed-in-bound-variables expression. -/
def toExpr (g : Hypergraph G (Fin v) (Fin e) n m) : Expr G (Fin n ⊕ Fin m) 0 :=
  g.exprBody.close

/-- The graph summand is exactly the product of edge values constrained by boundary deltas. -/
theorem eval_exprBody [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (g : Hypergraph G (Fin v) (Fin e) n m) (ρ : Fin v → A)
    (a : Boundary A n) (b : Boundary A m) :
    g.exprBody.eval d I (Expr.valuation (Sum.elim a b) ρ) =
      if g.BoundaryMatches ρ a b then g.value I ρ else 0 := by
  simp only [exprBody, Expr.eval_mul, Expr.eval_product, List.map_ofFn, Fin.prod_ofFn]
  have hatom (l : G) (xs ys : List (Fin v)) :
      (Expr.atom l (xs.map Var.bound) (ys.map Var.bound)).eval d I
        (Expr.valuation (Sum.elim a b) ρ) = I l (xs.map ρ) (ys.map ρ) := by
    simp [Expr.eval, List.map_map, Expr.valuation, Function.comp_def]
  have hin (i : Fin n) :
      (Expr.delta (.free (.inl i)) (.bound (g.inputs i))).eval d I
        (Expr.valuation (Sum.elim a b) ρ) = (if a i = ρ (g.inputs i) then (1 : R) else 0) := rfl
  have hout (i : Fin m) :
      (Expr.delta (.free (.inr i)) (.bound (g.outputs i))).eval d I
        (Expr.valuation (Sum.elim a b) ρ) = (if b i = ρ (g.outputs i) then (1 : R) else 0) := rfl
  simp only [Function.comp_apply, hatom, hin, hout]
  rw [Fintype.prod_boole, Fintype.prod_boole]
  by_cases hi : ∀ i, a i = ρ (g.inputs i)
  · by_cases ho : ∀ i, b i = ρ (g.outputs i)
    · simp [hi, ho, BoundaryMatches, funext_iff, Function.comp_def, eq_comm, value, edgeValue]
    · simp [hi, ho, BoundaryMatches, funext_iff, Function.comp_def, eq_comm]
  · simp [hi, BoundaryMatches, funext_iff, Function.comp_def, eq_comm]

/-- Translating a graph into the scoped language preserves its interpreted tensor. -/
theorem toTensor_toExpr [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (g : Hypergraph G (Fin v) (Fin e) n m) :
    Expr.toTensor d I g.toExpr = g.toTensor d I := by
  funext a b
  have hρ : Expr.boundaryValuation a b = Expr.valuation (Sum.elim a b) Fin.elim0 := by
    funext x
    cases x with
    | free x => cases x <;> rfl
    | bound i => exact Fin.elim0 i
  change g.exprBody.close.eval d I (Expr.boundaryValuation a b) = _
  rw [hρ, Expr.eval_close]
  simp_rw [eval_exprBody]
  exact d.power_sum_eq_assignmentSum_raw v _

/-- Translate any finite presentation using explicit vertex and edge enumerations.
The enumerations are data so this interface does not choose names noncomputably. -/
def toExprVia {V E : Type*} (g : Hypergraph G V E n m)
    (vertices : V ≃ Fin v) (edges : E ≃ Fin e) : Expr G (Fin n ⊕ Fin m) 0 :=
  ((g.mapVertices vertices).reindexEdges edges.symm).toExpr

/-- The explicit enumerations used for expression translation only rename the graph. -/
theorem toTensor_toExprVia {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] (d : Domain A) (I : G → List A → List A → R)
    (g : Hypergraph G V E n m) (vertices : V ≃ Fin v) (edges : E ≃ Fin e) :
    Expr.toTensor d I (g.toExprVia vertices edges) = g.toTensor d I := by
  let h := (g.mapVertices vertices).reindexEdges edges.symm
  have iso : Iso g h :=
    { vertices := vertices
      edges := edges
      edge_eq := fun i => by simp [h, reindexEdges, mapVertices]
      inputs_eq := fun _ => rfl
      outputs_eq := fun _ => rfl }
  exact (toTensor_toExpr d I h).trans (iso.toTensor_eq d I)

end TensorLean.Hypergraph
