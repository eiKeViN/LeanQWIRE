/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.SourceMatching
public import VOQC.GateCancellation.Basic
public import VOQC.UnitaryListRepresentation.Rewrite
public import ForPhyslib.QuantumInfo.States.Pure.RationalPhase

/-! # Complete source-family single- and two-qubit gate cancellation

Source propagation is deterministic and bounded by the length of the unprocessed suffix. Every
successful source move consumes a nonempty pre; only successful final cancellation/fusion
is committed. This matches every named rule family in the pinned GateCancellation module.
-/

@[expose] public section
namespace VOQC
open SQIR

/-- A directed connectivity predicate constrains only CNOTs, as in the source module. -/
def GateAllowed {n} (edge : Fin n → Fin n → Prop) : Gate n → Prop
  | .cx c t _ => edge c t
  | _ => True

def Respects {n} (edge : Fin n → Fin n → Prop) (c : Circuit n) : Prop :=
  ∀ g ∈ c, GateAllowed edge g

/-- A certified rewrite that also preserves every directed connectivity specification. -/
structure FullResult {n} (input : Circuit n) extends Rewrite.Certified input where
  respects : ∀ edge, Respects edge input → Respects edge output

def FullResult.refl {n} (input : Circuit n) : FullResult input :=
  ⟨Rewrite.Certified.refl input, fun _ h => h⟩

def FullResult.trans {n} {input : Circuit n} (r : FullResult input)
    (s : FullResult r.output) : FullResult input :=
  ⟨r.toCertified.trans s.toCertified, fun edge h => s.respects edge (r.respects edge h)⟩

/-- Return a canonical rational phase, dropping exactly those angles congruent to zero. -/
def phaseList {n} (a : ℚ) (q : Fin n) : Circuit n :=
  let b := Qubit.normalizePhase a
  if b = 0 then [] else [.phase b q]

theorem phaseList_matrix {n} (a : ℚ) (q : Fin n) :
    (phaseList a q).matrix = (Gate.phase a q).matrix := by
  dsimp only [phaseList]
  split
  next h =>
    rw [← Gate.matrix_phase_normalize, h, Circuit.matrix_nil, Gate.matrix_phase_zero]
  next => simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Gate.matrix_phase_normalize]

theorem phaseList_length_le {n} (a : ℚ) (q : Fin n) : (phaseList a q).length ≤ 1 := by
  simp only [phaseList]
  split <;> simp

theorem phaseList_allowed {n} (edge : Fin n → Fin n → Prop) (a : ℚ) (q : Fin n) :
    Respects edge (phaseList a q) := by
  dsimp only [phaseList]
  split <;> simp [Respects, GateAllowed]

def normalizeOne {n} (g : Gate n) : FullResult [g] :=
  match g with
  | .phase a q =>
    ⟨⟨phaseList a q, by simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
        using phaseList_matrix a q, by simpa using phaseList_length_le a q⟩,
      fun edge _ => phaseList_allowed edge a q⟩
  | .z q =>
    ⟨⟨[.phase 1 q], by simp only [Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul, Gate.matrix_phase_one], by rfl⟩, by simp [Respects, GateAllowed]⟩
  | g => FullResult.refl [g]

def normalizeProgram {n} : (c : Circuit n) → FullResult c
  | [] => FullResult.refl []
  | g :: tail =>
    let left := normalizeOne g
    let right := normalizeProgram tail
    ⟨⟨left.output ++ right.output, by
        rw [Circuit.matrix_append, left.correct, right.correct]
        simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul], by
        have h₁ := left.length_le
        have h₂ := right.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega⟩, by
      intro edge h g' hg'
      rcases List.mem_append.mp hg' with hl | hr
      · exact left.respects edge (fun z hz => by
            have he := List.mem_singleton.mp hz
            subst z
            exact h g (List.mem_cons_self)) g' hl
      · exact right.respects edge (fun z hz => h z (List.mem_cons_of_mem g hz)) g' hr⟩

theorem sourceMove_respects {n} {g : Gate n} {input pre rest : Circuit n}
    (h : SourceMove g input pre rest) (edge : Fin n → Fin n → Prop) :
    Respects edge (g :: input) → Respects edge (pre ++ g :: rest) := by
  have hs : ∀ z ∈ pre ++ g :: rest, z ∈ g :: input := by
    cases h <;> intro z hz <;>
      simp only [List.mem_append, List.mem_cons] at hz ⊢ <;> tauto
  exact fun hi z hz => hi z (hs z hz)

theorem inverseProduct_eq_matrix {n} (c : Circuit n) :
    InverseCancellation.product Gate.matrix c = c.matrix := by
  induction c with
  | nil => rfl
  | cons g tail ih => simp only [InverseCancellation.product_cons, Circuit.matrix_cons, ih]

/-- Inverse matching retains the exact surviving instruction sequence. -/
def inverseFinish {n} (g : Gate n) (input : Circuit n) :
    Option (FullResult (g :: input)) :=
  match h : InverseCancellation.removeMatch Gate.dagger disjoint g input with
  | none => none
  | some rest => some ⟨⟨rest, by
      have hs := InverseCancellation.removeMatch_product Gate.matrix Gate.dagger
        (fun g => by rw [Gate.matrix_dagger]; exact inv_mul_cancel _) disjoint
        (fun g h hd => Gate.matrix_commute g h (of_decide_eq_true hd)) g input rest h
      simpa only [inverseProduct_eq_matrix, Circuit.matrix_cons] using hs,
      by have hs := InverseCancellation.removeMatch_length Gate.dagger disjoint g input rest h
         simp only [List.length_cons]; omega⟩, by
      intro edge hh z hz
      exact hh z (List.mem_cons_of_mem g
        ((InverseCancellation.removeMatch_sublist Gate.dagger disjoint g input rest h).subset hz))⟩

/-- Phase fusion uses the same first-reference discipline as the source rotation cancellation. -/
def phaseFinish {n} (a : ℚ) (q : Fin n) (input : Circuit n) :
    Option (FullResult (.phase a q :: input)) := do
  let m ← nextOn q input
  match hg : m.gate with
  | .phase b r =>
    if hr : r = q then
      some ⟨⟨m.before ++ phaseList (a+b) q ++ m.rest, by
        have hc : Commute (Gate.phase a q).matrix m.before.matrix := by
          apply Rewrite.gate_commute_matrix
          intro g hg'
          apply Gate.matrix_commute
          simpa only [Gate.support, Finset.disjoint_singleton_left] using m.skipped g hg'
        simp only [m.reconstruct, hg, hr, Circuit.matrix_append, Circuit.matrix_cons,
          phaseList_matrix, Gate.matrix_phase_add]
        have hp : (Gate.phase a q).matrix * (Gate.phase b q).matrix =
            (Gate.phase b q).matrix * (Gate.phase a q).matrix := by
          rw [← Gate.matrix_phase_add, ← Gate.matrix_phase_add, add_comm a b]
        rw [hp]
        simp only [mul_assoc]
        rw [hc.eq], by
          have hl := phaseList_length_le (a+b) q
          simp only [m.reconstruct, List.length_append, List.length_cons]
          omega⟩, by
        intro edge h z hz
        rcases List.mem_append.mp hz with hp | hr'
        · rcases List.mem_append.mp hp with hp' | hm
          · apply h z
            rw [m.reconstruct]
            simp only [List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl hp')
          · exact phaseList_allowed edge (a+b) q z hm
        · apply h z
          rw [m.reconstruct]
          simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inr hr'))⟩
    else none
  | _ => none

def finish {n} : (g : Gate n) → (input : Circuit n) → Option (FullResult (g :: input))
  | .phase a q, input => (phaseFinish a q input).orElse fun _ => inverseFinish (.phase a q) input
  | g, input => inverseFinish g input

end VOQC
