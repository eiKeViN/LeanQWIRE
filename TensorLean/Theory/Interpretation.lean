/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Theory.Signature
public import TensorLean.AProp.Rewriting

/-!
# Concrete models and sound instantiation of generated theories

A model proves the chosen rules and generator equivalences in supported tensor semantics.
Evaluation then descends through the generated scalar quotient. This validates every
abstract consequence, without asserting that the symbolic relation is concrete equality.
-/

@[expose] public section

noncomputable section

namespace TensorLean.Theory

universe u v w

variable {G : Type u} {A : Type v} {R : Type w} [DecidableEq A] [CommSemiring R]

/-- A concrete tensor interpretation satisfying the presentation's supported equations. -/
structure Model (d : Domain A) (sig : Signature G) (R : Type w) [CommSemiring R] where
  interpretation : G → List A → List A → R
  labels_valid : ∀ g h, sig.labels.r g h → ∀ xs ys,
    (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) →
      interpretation g xs ys = interpretation h xs ys
  rules_valid : ∀ {n m : ℕ} (lhs rhs : AProp G n m), sig.rules lhs rhs →
    AProp.SemanticEq d interpretation lhs rhs

/-- Checking each member suffices to instantiate a finite list presentation. -/
def Model.ofList (d : Domain A) (labels : Setoid G) (rules : List (Rule G))
    (I : G → List A → List A → R)
    (labels_valid : ∀ g h, labels.r g h → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I g xs ys = I h xs ys)
    (rules_valid : ∀ rule ∈ rules, AProp.SemanticEq d I rule.lhs rule.rhs) :
    Model d (.ofList labels rules) R where
  interpretation := I
  labels_valid := labels_valid
  rules_valid lhs rhs h := rules_valid ⟨_, _, lhs, rhs⟩ h

/-- A source scalar relation can remain a supplied native semiring congruence. Its quotient
turns related scalar entries into equality without requiring equality of representatives. -/
def Model.ofCongruence (d : Domain A) (sig : Signature G) (c : RingCon R)
    (I : G → List A → List A → R)
    (labels_valid : ∀ g h, sig.labels.r g h → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → c (I g xs ys) (I h xs ys))
    (rules_valid : ∀ {n m : ℕ} (lhs rhs : AProp G n m), sig.rules lhs rhs →
      ∀ v w, (d.power n).Supported v → (d.power m).Supported w →
        c (AProp.eval d I lhs v w) (AProp.eval d I rhs v w)) :
    Model d sig c.Quotient where
  interpretation g xs ys := c.mk' (I g xs ys)
  labels_valid g h related xs ys hx hy := c.eq.mpr (labels_valid g h related xs ys hx hy)
  rules_valid lhs rhs h := by
    intro v w hv hw
    rw [← map_eval c.mk' d I lhs, ← map_eval c.mk' d I rhs]
    exact c.eq.mpr (rules_valid lhs rhs h v w hv hw)

namespace Model

variable {d : Domain A} {sig : Signature G}

/-- Evaluate symbolic generator entries in a concrete model. -/
def evaluate (model : Model d sig R) : Polynomial G A →+* R :=
  ScalarTheory.evaluator (Nat.castRingHom R)
    (fun entry => model.interpretation entry.label entry.inputs entry.outputs)

@[simp] theorem evaluate_symbolicInterpretation (model : Model d sig R)
    (g : G) (xs ys : List A) :
    model.evaluate (symbolicInterpretation g xs ys) = model.interpretation g xs ys := by
  simp [evaluate, symbolicInterpretation]

/-- Evaluating the symbolic scalar polynomial recovers the concrete direct tensor entry. -/
theorem evaluate_eval (model : Model d sig R) {n m : ℕ} (t : AProp G n m)
    (v : Boundary A n) (w : Boundary A m) :
    model.evaluate (AProp.eval d symbolicInterpretation t v w) =
      AProp.eval d model.interpretation t v w := by
  rw [map_eval]
  simp only [evaluate_symbolicInterpretation]

/-- Concrete validity kills each elementary scalar equation. -/
theorem entry_sound (model : Model d sig R) {p q : Polynomial G A}
    (h : EntryRelation d sig p q) : model.evaluate p = model.evaluate q := by
  cases h with
  | rule lhs rhs rule v w hv hw =>
      simpa only [evaluate_eval] using model.rules_valid lhs rhs rule v w hv hw
  | label g h related xs ys hx hy =>
      simpa only [evaluate_symbolicInterpretation] using
        model.labels_valid g h related xs ys hx hy

/-- Every generated scalar consequence is sound in the concrete model. -/
theorem scalar_sound (model : Model d sig R) {p q : Polynomial G A}
    (h : scalarCongruence d sig p q) : model.evaluate p = model.evaluate q :=
  ScalarTheory.generated_sound model.evaluate (fun _ _ h => model.entry_sound h) h

/-- The concrete interpretation factors through the constructed scalar quotient. -/
def lift (model : Model d sig R) : Scalar d sig →+* R :=
  ScalarTheory.lift (EntryRelation d sig) model.evaluate (fun _ _ h => model.entry_sound h)

@[simp] theorem lift_mk (model : Model d sig R) (p : Polynomial G A) :
    model.lift ((scalarCongruence d sig).mk' p) = model.evaluate p := rfl

/-- Abstract diagram equality instantiates to supported concrete tensor equality. -/
theorem sound (model : Model d sig R) {n m : ℕ} {t s : AProp G n m}
    (h : Equivalent d sig t s) : AProp.SemanticEq d model.interpretation t s := by
  intro v w hv hw
  simpa only [evaluate_eval] using model.scalar_sound (h v w hv hw)

end Model

/-- The presentation's own quotient tensor interpretation is a model of every chosen rule. -/
def initialModel (d : Domain A) (sig : Signature G) : Model d sig (Scalar d sig) where
  interpretation := interpretation d sig
  labels_valid g h related xs ys hx hy := by
    apply (scalarCongruence d sig).eq.mpr
    exact RingCon.le_ringConGen _ _ (.label g h related xs ys hx hy)
  rules_valid lhs rhs h :=
    (equivalent_iff_semanticEq d sig lhs rhs).mp (rules_hold d sig h)

namespace Equivalent

variable {d : Domain A} {sig : Signature G} {n m i j : ℕ}

/-- The supplied generator setoid acts on identically shaped diagrams. -/
theorem of_related {t s : AProp G n m} (h : AProp.Related sig.labels.r t s) :
    Equivalent d sig t s := by
  apply (equivalent_iff_semanticEq d sig _ _).mpr
  exact h.eval_eqOn d (interpretation d sig) (interpretation d sig)
    (initialModel d sig).labels_valid

/-- Generator-equivalent graph renamings induce equality in the generated theory. -/
theorem of_relIsomorphic (hd : d.WellFormed) {t s : AProp G n m}
    (iso : Hypergraph.RelIsomorphic sig.labels.r t.toGraph.graph s.toGraph.graph) :
    Equivalent d sig t s := by
  apply (equivalent_iff_semanticEq d sig _ _).mpr
  have graphEq : Tensor.EqOn d (t.toGraph.toTensor d (interpretation d sig))
      (s.toGraph.toTensor d (interpretation d sig)) := by
    unfold FiniteGraph.toTensor
    rw [iso.toTensor_eq d (interpretation d sig) (interpretation d sig)
      (initialModel d sig).labels_valid]
    exact Tensor.EqOn.refl d _
  exact (AProp.toGraph_toTensor d hd (interpretation d sig) t).symm.trans
    (graphEq.trans (AProp.toGraph_toTensor d hd (interpretation d sig) s))

/-- Exact supported symbolic tensor equality embeds into the generated relation. -/
theorem of_symbolic {t s : AProp G n m}
    (h : AProp.SemanticEq d symbolicInterpretation t s) : Equivalent d sig t s := by
  intro v w hv hw
  exact (h v w hv hw) ▸ (scalarCongruence d sig).refl _

/-- A complete graph isomorphism proves an equation in every well-formed selected theory. -/
theorem of_iso (hd : d.WellFormed) {t s : AProp G n m}
    (iso : Hypergraph.Iso t.toGraph.graph s.toGraph.graph) : Equivalent d sig t s := by
  apply of_symbolic
  have graphEq : Tensor.EqOn d (t.toGraph.toTensor d symbolicInterpretation)
      (s.toGraph.toTensor d symbolicInterpretation) := by
    unfold FiniteGraph.toTensor
    rw [iso.toTensor_eq d symbolicInterpretation]
    exact Tensor.EqOn.refl d _
  exact (AProp.toGraph_toTensor d hd symbolicInterpretation t).symm.trans
    (graphEq.trans (AProp.toGraph_toTensor d hd symbolicInterpretation s))

/-- T6's certified context replacement is valid in the constructed theory itself.
The rule is an abstract scalar-theory equation, not an assumed concrete equality. -/
theorem rewrite (hd : d.WellFormed) {target : AProp G n m} {lhs rhs : AProp G i j}
    (result : AProp.RewriteResult target lhs rhs) (rule : Equivalent d sig lhs rhs) :
    Equivalent d sig target result.term := by
  rw [equivalent_iff_semanticEq] at rule ⊢
  exact result.semanticEq d hd (interpretation d sig) rule

/-- A finite reification alphabet may be checked independently of mathematical generator
parameters. Decoding the certificate preserves rewriting in the original generated theory. -/
theorem rewrite_mapLabels {H : Type*} (hd : d.WellFormed) (decode : H → G)
    {target : AProp H n m} {lhs rhs : AProp H i j}
    (result : AProp.RewriteResult target lhs rhs)
    (rule : Equivalent d sig (lhs.mapLabels decode) (rhs.mapLabels decode)) :
    Equivalent d sig (target.mapLabels decode) (result.term.mapLabels decode) := by
  have rule' : AProp.SemanticEq d (fun h => interpretation d sig (decode h)) lhs rhs := by
    simpa only [AProp.SemanticEq, AProp.eval_mapLabels] using
      (equivalent_iff_semanticEq d sig _ _).mp rule
  apply (equivalent_iff_semanticEq d sig _ _).mpr
  simpa only [AProp.SemanticEq, AProp.eval_mapLabels] using
    result.semanticEq d hd (fun h => interpretation d sig (decode h)) rule'

end Equivalent

end TensorLean.Theory
