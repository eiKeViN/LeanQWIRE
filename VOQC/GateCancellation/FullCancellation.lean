/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.PhaseCancellation
public import VOQC.GateCancellation.SourceMoveSemantics

/-! # The complete source single- and two-qubit cancellation passes -/

@[expose] public section
namespace VOQC
open SQIR

/-- Source propagation commits intermediate moves only if cancellation or fusion succeeds. -/
def propagate {n} : Nat → (g : Gate n) → (input : Circuit n) → Option (FullResult (g :: input))
  | fuel, g, input =>
    match finish g input with
    | some r => some r
    | none =>
      match fuel with
      | 0 => none
      | fuel+1 =>
        match sourceMove g input with
        | none => none
        | some m =>
          match propagate fuel g m.rest with
          | none => none
          | some r => some ⟨⟨m.before ++ r.output, by
              rw [Circuit.matrix_append, r.correct, ← Circuit.matrix_append]
              exact m.certificate.correct,
              by have hm := m.certificate.length
                 have hr := r.length_le
                 simp only [List.length_append, List.length_cons] at *
                 omega⟩, by
              intro edge hh z hz
              have hm := sourceMove_respects m.certificate edge hh
              rcases List.mem_append.mp hz with hp | hr
              · exact hm z (by simp only [List.mem_append]; exact Or.inl hp)
              · exact r.respects edge (fun z hz => hm z (by simp only [List.mem_append]; exact Or.inr hz)) z hr⟩

def runPass {n} (eligible : Gate n → Bool) : (input : Circuit n) → FullResult input
  | [] => FullResult.refl []
  | g :: tail =>
    let r := runPass eligible tail
    let before : FullResult (g :: tail) :=
      ⟨⟨g :: r.output, by simp only [Circuit.matrix_cons, r.correct],
        by simpa using Nat.succ_le_succ r.length_le⟩, by
        intro edge h z hz
        rcases List.mem_cons.mp hz with he | ht
        · exact he ▸ h g (List.mem_cons_self)
        · exact r.respects edge (fun z hz => h z (List.mem_cons_of_mem g hz)) z ht⟩
    if eligible g then
      match propagate r.output.length g r.output with
      | none => before
      | some s => before.trans s
    else before

def unary {n} : Gate n → Bool
  | .cx .. => false
  | _ => true

/-- The source single-qubit cancellation/combination pass, including all three Rz rules. -/
def singleResult {n} (c : Circuit n) : FullResult c :=
  let norm := normalizeProgram c
  norm.trans (runPass unary norm.output)

def cancelSingleQubitGates {n} (c : Circuit n) : Circuit n := (singleResult c).output

theorem cancelSingleQubitGates_matrix {n} (c : Circuit n) :
    (cancelSingleQubitGates c).matrix = c.matrix := (singleResult c).correct

theorem cancelSingleQubitGates_length_le {n} (c : Circuit n) :
    (cancelSingleQubitGates c).length ≤ c.length := (singleResult c).length_le

theorem cancelSingleQubitGates_respects {n} (c : Circuit n) (edge : Fin n → Fin n → Prop)
    (h : Respects edge c) : Respects edge (cancelSingleQubitGates c) := (singleResult c).respects edge h

/-- The source CNOT cancellation pass, including all five CNOT propagation rules. -/
def twoResult {n} (c : Circuit n) : FullResult c :=
  let norm := normalizeProgram c
  norm.trans (runPass (fun g => !unary g) norm.output)

def cancelTwoQubitGates {n} (c : Circuit n) : Circuit n := (twoResult c).output

theorem cancelTwoQubitGates_matrix {n} (c : Circuit n) :
    (cancelTwoQubitGates c).matrix = c.matrix := (twoResult c).correct

theorem cancelTwoQubitGates_length_le {n} (c : Circuit n) :
    (cancelTwoQubitGates c).length ≤ c.length := (twoResult c).length_le

theorem cancelTwoQubitGates_respects {n} (c : Circuit n) (edge : Fin n → Fin n → Prop)
    (h : Respects edge c) : Respects edge (cancelTwoQubitGates c) := (twoResult c).respects edge h

def fullResult {n} (c : Circuit n) : FullResult c :=
  let norm := normalizeProgram c
  let single := runPass unary norm.output
  let two := runPass (fun g => !unary g) single.output
  let again := runPass unary two.output
  ((norm.trans single).trans two).trans again

/-- Full module cancellation, with a final unary cleanup after CNOT cancellation. -/
def cancelGates {n} (c : Circuit n) : Circuit n := (fullResult c).output

theorem cancelGates_matrix {n} (c : Circuit n) : (cancelGates c).matrix = c.matrix :=
  (fullResult c).correct

theorem cancelGates_channel {n} (c : Circuit n) : (cancelGates c).channel = c.channel := by
  unfold Circuit.channel
  rw [cancelGates_matrix]

theorem cancelGates_length_le {n} (c : Circuit n) : (cancelGates c).length ≤ c.length :=
  (fullResult c).length_le

theorem cancelGates_respects {n} (c : Circuit n) (edge : Fin n → Fin n → Prop)
    (h : Respects edge c) : Respects edge (cancelGates c) := (fullResult c).respects edge h

end VOQC
