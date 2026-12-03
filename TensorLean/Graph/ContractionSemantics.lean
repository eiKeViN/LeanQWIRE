/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.OperationsSemantics

/-!
# Interpretation of closed boundary wires

Contracting final boundary blocks identifies their vertices. The assignment correspondence
counts each resulting vertex class once, including a class that becomes an isolated loop.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Hypergraph


variable {G A R V E : Type*} {n m k : ℕ}

/-- Closing ordered graph boundaries interprets as tensor contraction. The no-duplicates
premise is necessary: identification sums each vertex class only once. -/
theorem toTensor_contract [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (g : Hypergraph G V E (n + k) (m + k)) :
    (contract g).toTensor d I = Tensor.contract d (g.toTensor d I) := by
  funext v w
  let h : Hypergraph G V E n m := {
    edge := g.edge
    inputs := fun i => g.inputs (Fin.castAdd k i)
    outputs := fun i => g.outputs (Fin.castAdd k i) }
  change (identify (contractPairs g) h).toTensor d I v w = _
  rw [toTensor_identify d hd]
  unfold Tensor.contract
  rw [d.power_sum_eq_assignmentSum hd, d.assignmentSum_eq_sum hd]
  simp only [toTensor_eq_sum d hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  let vals : V → A := fun x => (ρ x).val
  let uρ : Fin k → {a // d.Supported a} := fun i => ρ (g.inputs (Fin.natAdd n i))
  have pairs_iff : (∀ pair ∈ contractPairs g, (ρ pair.1).val = (ρ pair.2).val) ↔
      ∀ i : Fin k, vals (g.inputs (Fin.natAdd n i)) =
        vals (g.outputs (Fin.natAdd m i)) := by
    simp [contractPairs, vals]
  have unique (u : Fin k → {a // d.Supported a})
      (hb : g.BoundaryMatches vals (Tensor.append v (fun i => (u i).val))
        (Tensor.append w (fun i => (u i).val))) : u = uρ := by
    funext i
    apply Subtype.ext
    have hi := congrFun hb.1 (Fin.natAdd n i)
    simpa [Function.comp_def, Tensor.append, uρ] using hi.symm
  have at_chosen :
      g.BoundaryMatches vals (Tensor.append v (fun i => (uρ i).val))
        (Tensor.append w (fun i => (uρ i).val)) ↔
      (∀ pair ∈ contractPairs g, (ρ pair.1).val = (ρ pair.2).val) ∧
        h.BoundaryMatches vals v w := by
    rw [pairs_iff]
    constructor
    · intro hb
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · intro i
        have hi := congrFun hb.2 (Fin.natAdd m i)
        simpa [Function.comp_def, Tensor.append, uρ] using hi.symm
      · funext i
        have hi := congrFun hb.1 (Fin.castAdd k i)
        simpa [h, Function.comp_def, Tensor.append] using hi
      · funext i
        have hi := congrFun hb.2 (Fin.castAdd k i)
        simpa [h, Function.comp_def, Tensor.append] using hi
    · rintro ⟨hp, hi, ho⟩
      constructor
      · funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [h, Function.comp_def, Tensor.append] using congrFun hi j
        · simp [vals, Tensor.append, uρ]
      · funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [h, Function.comp_def, Tensor.append] using congrFun ho j
        · simpa [Function.comp_def, Tensor.append, uρ] using (hp j).symm
  symm
  calc
    (∑ u : Fin k → {a // d.Supported a},
        if g.BoundaryMatches vals (Tensor.append v (fun i => (u i).val))
            (Tensor.append w (fun i => (u i).val)) then g.value I vals else 0) =
        if g.BoundaryMatches vals (Tensor.append v (fun i => (uρ i).val))
            (Tensor.append w (fun i => (uρ i).val)) then g.value I vals else 0 := by
      apply Finset.sum_eq_single uρ
      · intro u _ hne
        have hn : ¬ g.BoundaryMatches vals (Tensor.append v (fun i => (u i).val))
            (Tensor.append w (fun i => (u i).val)) := fun hb => hne (unique u hb)
        simp only [ite_eq_right hn]
      · simp
    _ = _ := by
      simp only [at_chosen]
      rfl

end TensorLean.Hypergraph
