/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.ZX.Signature
public import VyZX.CoreRules.SpiderRules
import Mathlib.Tactic.NormNum

/-!
# Abstract ZX fusion and the concrete complex model boundary

The source abstract presentation allows zero connecting wires. Together with its one-wire
identity rule this forces every scalar model to satisfy `1 = 0` whenever the selected domain
contains two distinct values. Its own generated quotient model is well-defined but trivial
on the source Boolean domain. Even for an empty domain, nullary fusion is incompatible with
the standard complex nullary Z spider, whose value is two. The concrete adapter uses the
separately proved positive-connection rules rather than an instance of this presentation.
-/

public section

namespace TensorLean.Examples.AbstractZX

/-- Zero-connector fusion and the one-wire identity force an outer product to be the
identity matrix on selected values. No finiteness or duplicate-freedom is used here. -/
private theorem model_rank_one_entry {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (model : Theory.Model d signature R) (a b : A)
    (ha : d.Supported a) (hb : d.Supported b) :
    model.interpretation (0, 0) [a] [] * model.interpretation (0, 0) [] [b] =
      if a = b then 1 else 0 := by
  have fusion : AProp.SemanticEq d model.interpretation
      (AProp.compose (z 1 0 0) (z 0 1 0)) (z 1 1 0) := by
    simpa only [zero_add] using model.sound (fuseZ d 1 0 1 0 0)
  have identity := model.sound (Z_id d)
  have equation := AProp.SemanticEq.trans fusion identity
  have sa : (d.power 1).Supported (fun _ => a) :=
    (d.supported_power 1 _).mpr (fun _ => ha)
  have sb : (d.power 1).Supported (fun _ => b) :=
    (d.supported_power 1 _).mpr (fun _ => hb)
  have entry := equation (fun _ => a) (fun _ => b) sa sb
  simpa [AProp.eval, z, Tensor.compose, Tensor.identity, Domain.power, Domain.sum,
    funext_iff] using entry

/-- With two distinct selected values, the source abstract presentation forces every
scalar model to be trivial. Its unrestricted zero-middle fusion is a stronger defect than
merely failing for the usual complex spiders: a rank-one outer product cannot be a two-point
identity over a nontrivial commutative semiring. -/
theorem model_scalar_collapse {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (model : Theory.Model d signature R) (a b : A)
    (ha : d.Supported a) (hb : d.Supported b) (different : a ≠ b) : (1 : R) = 0 := by
  have aa := model_rank_one_entry d model a a ha ha
  have bb := model_rank_one_entry d model b b hb hb
  have ab := model_rank_one_entry d model a b ha hb
  have ba := model_rank_one_entry d model b a hb ha
  simp only [ite_true] at aa bb
  simp only [different, Ne.symm different, ite_false] at ab ba
  calc
    (1 : R) = (model.interpretation (0, 0) [a] [] *
        model.interpretation (0, 0) [] [a]) *
        (model.interpretation (0, 0) [b] [] * model.interpretation (0, 0) [] [b]) := by
      rw [aa, bb, one_mul]
    _ = (model.interpretation (0, 0) [a] [] *
        model.interpretation (0, 0) [] [b]) *
        (model.interpretation (0, 0) [b] [] * model.interpretation (0, 0) [] [a]) := by
      ac_rfl
    _ = 0 := by rw [ab, ba, zero_mul]

/-- Consequently the source Boolean presentation identifies every pair of typed diagrams.
This is a statement about its actual generated scalar congruence, not an extra equation
inserted into the rule list or a claim about the concrete quantum semantics. -/
theorem equivalent_of_two_supported {A : Type*} [DecidableEq A] (d : Domain A)
    (a b : A) (ha : d.Supported a) (hb : d.Supported b) (different : a ≠ b)
    {n m : ℕ} (t s : Diagram n m) : Theory.Equivalent d signature t s := by
  apply (Theory.equivalent_iff_semanticEq d signature t s).mpr
  have collapse := model_scalar_collapse d (Theory.initialModel d signature) a b ha hb different
  have all_zero (x : Theory.Scalar d signature) : x = 0 := by
    calc x = x * 1 := (mul_one x).symm
         _ = 0 := by rw [collapse, mul_zero]
  intro v w _ _
  exact (all_zero _).trans (all_zero _).symm

/-- Even an empty selected carrier retains the unique zero-wire boundary assignment. -/
private theorem empty_boundary_supported {A : Type*} (d : Domain A) :
    (d.power 0).Supported (Fin.elim0 : Boundary A 0) :=
  (d.supported_power 0 _).mpr (fun i => Fin.elim0 i)

/-- Unrestricted abstract fusion forces every nullary zero-phase Z value to be idempotent.
It cannot equal the standard complex spider value two. No choice of the other generators
or of a non-full selected domain can repair this contradiction. -/
theorem no_complex_model_nullary_two {A : Type*} [DecidableEq A] (d : Domain A)
    (model : Theory.Model d signature ℂ)
    (nullary : model.interpretation (0, 0) [] [] = 2) : False := by
  have rule := model.sound (fuseZ d 0 0 0 0 0)
  have entry := rule Fin.elim0 Fin.elim0 (empty_boundary_supported d)
    (empty_boundary_supported d)
  norm_num [AProp.SemanticEq, AProp.eval, z, Tensor.compose, Domain.power, Domain.sum,
    nullary] at entry

/-- The actual native nullary Z spider has both coincident basis contributions. -/
theorem standard_nullary_z_two (v w : SQIR.Register 0) :
    (_root_.VyZX.ZX.zSpider 0 0 0).denote w v = 2 := by
  norm_num [_root_.VyZX.ZX.denote, _root_.VyZX.zSpiderMatrix_zero_zero]

/-- In particular, a model agreeing with the native complex nullary Z interpretation
cannot instantiate the source's unrestricted abstract presentation. -/
theorem no_standard_complex_model {A : Type*} [DecidableEq A] (d : Domain A)
    (model : Theory.Model d signature ℂ)
    (agrees : model.interpretation (0, 0) [] [] =
      (_root_.VyZX.ZX.zSpider 0 0 0).denote Fin.elim0 Fin.elim0) : False :=
  no_complex_model_nullary_two d model (agrees.trans (standard_nullary_z_two _ _))

/-- The existing concrete calculus independently rejects the zero-connection fusion. -/
theorem concrete_zero_connection_rejected :
    ¬ _root_.VyZX.ZX.Exact
      ((_root_.VyZX.ZX.zSpider 0 0 0).compose (_root_.VyZX.ZX.zSpider 0 0 0))
      (_root_.VyZX.ZX.zSpider 0 0 0) :=
  _root_.VyZX.ZX.z_zero_connection_not_fusion

end TensorLean.Examples.AbstractZX
