/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RotationMerging.Matching
public import SQIR.Syntax.Frontend

/-! # Executable phase-polynomial rotation merging

Forward earliest-location merging is followed by latest-location merging of the inverse and a
true inverse back to the original direction. Adaptive cone extraction and affine parity matching
support repeated multiwire parities, selective H barriers and exact X offsets. No phase quotient
is used by this pass: the whole complex matrix, including global phase, is preserved.
-/

@[expose] public section
namespace VOQC.RotationMerging
open SQIR
set_option backward.isDefEq.respectTransparency false

def prepend {n : Nat} (g : Gate n) {tail : Circuit n} (r : FullResult tail) :
    FullResult (g :: tail) where
  output := g :: r.output
  correct := by simp only [Circuit.matrix_cons,r.correct]
  length_le := Nat.succ_le_succ r.length_le
  respects := by
    intro edge h z hz
    rcases List.mem_cons.mp hz with he | ht
    · subst z; exact h g List.mem_cons_self
    · exact r.respects edge (fun z hz => h z (List.mem_cons_of_mem g hz)) z ht

/-- At most the original number of instructions are processed, as in the source driver. -/
def passFuel {n : Nat} (atEnd : Bool) : Nat → (input : Circuit n) → FullResult input
  | 0,input => FullResult.refl input
  | _+1,[] => FullResult.refl []
  | fuel+1,.phase a q :: tail =>
      let result := if atEnd then mergeAtEnd a q tail else mergeAtBeginning a q tail
      match result with
      | none => prepend (.phase a q) (passFuel atEnd fuel tail)
      | some r => r.trans (passFuel atEnd fuel r.output)
  | fuel+1,g :: tail => prepend g (passFuel atEnd fuel tail)

def beginningResult {n : Nat} (c : Circuit n) : FullResult c :=
  let norm := normalizeProgram c
  norm.trans (passFuel false norm.output.length norm.output)

def endResult {n : Nat} (c : Circuit n) : FullResult c :=
  let norm := normalizeProgram c
  norm.trans (passFuel true norm.output.length norm.output)

@[simp] theorem gateAllowed_dagger {n : Nat} (edge : Fin n → Fin n → Prop) (g : Gate n) :
    GateAllowed edge g.dagger ↔ GateAllowed edge g := by cases g <;> rfl

@[simp] theorem respects_dagger {n : Nat} (edge : Fin n → Fin n → Prop) (c : Circuit n) :
    Respects edge c.dagger ↔ Respects edge c := by
  simp [Respects,Circuit.dagger]

/-- The backward pass uses genuine adjoints of phase gates, never an involution assumption. -/
def backwardResult {n : Nat} (c : Circuit n) : FullResult c :=
  let inv := c.dagger
  let r := endResult inv
  { output := r.output.dagger
    correct := by rw [Circuit.matrix_dagger,r.correct,Circuit.matrix_dagger,inv_inv]
    length_le := by simpa only [inv,Circuit.dagger,List.length_map,List.length_reverse] using r.length_le
    respects := by
      intro edge h
      exact (respects_dagger edge r.output).mpr
        (r.respects edge ((respects_dagger edge c).mpr h)) }

def result {n : Nat} (c : Circuit n) : FullResult c :=
  let first := beginningResult c
  let second := backwardResult first.output
  let combined := first.trans second
  combined.trans (normalizeProgram combined.output)

end VOQC.RotationMerging

namespace VOQC
open SQIR

/-- Forward phase-polynomial merging, retaining combined rotations at their earlier endpoints. -/
def mergeRotationsAtBeginning {n : Nat} (c : Circuit n) : Circuit n :=
  (RotationMerging.beginningResult c).output

/-- Latest-endpoint phase-polynomial merging in the supplied execution direction. -/
def mergeRotationsAtEnd {n : Nat} (c : Circuit n) : Circuit n :=
  (RotationMerging.endResult c).output

/-- Full forward/backward phase-polynomial optimization with exact rational-angle normalization. -/
def mergeRotations {n : Nat} (c : Circuit n) : Circuit n := (RotationMerging.result c).output

theorem mergeRotations_matrix {n : Nat} (c : Circuit n) :
    (mergeRotations c).matrix = c.matrix := (RotationMerging.result c).correct

theorem mergeRotations_channel {n : Nat} (c : Circuit n) :
    (mergeRotations c).channel = c.channel := by unfold Circuit.channel; rw [mergeRotations_matrix]

theorem mergeRotations_length_le {n : Nat} (c : Circuit n) :
    (mergeRotations c).length ≤ c.length := (RotationMerging.result c).length_le

theorem mergeRotations_respects {n : Nat} (c : Circuit n) (edge : Fin n → Fin n → Prop)
    (h : Respects edge c) : Respects edge (mergeRotations c) := (RotationMerging.result c).respects edge h

theorem mergeRotationsAtBeginning_matrix {n : Nat} (c : Circuit n) :
    (mergeRotationsAtBeginning c).matrix = c.matrix := (RotationMerging.beginningResult c).correct

theorem mergeRotationsAtEnd_matrix {n : Nat} (c : Circuit n) :
    (mergeRotationsAtEnd c).matrix = c.matrix := (RotationMerging.endResult c).correct

/-- Raw inputs are checked completely before normalization or phase-polynomial analysis. -/
def mergeRotationsRaw (n : Nat) (c : RawCircuit) : Option RawCircuit :=
  (RawCircuit.check n c).map (fun checked => (mergeRotations checked).erase)

@[simp] theorem mergeRotationsRaw_isSome_iff (n : Nat) (c : RawCircuit) :
    (mergeRotationsRaw n c).isSome = true ↔ c.WellFormed n := by simp [mergeRotationsRaw]

theorem mergeRotationsRaw_of_check {n : Nat} {c : RawCircuit} {checked : Circuit n}
    (h : RawCircuit.check n c = some checked) :
    mergeRotationsRaw n c = some (mergeRotations checked).erase := by simp [mergeRotationsRaw,h]

theorem mergeRotationsRaw_wellFormed {n : Nat} {c out : RawCircuit}
    (h : mergeRotationsRaw n c = some out) : out.WellFormed n := by
  cases hc : RawCircuit.check n c with
  | none => simp [mergeRotationsRaw,hc] at h
  | some checked =>
    have ho : (mergeRotations checked).erase = out := by simpa [mergeRotationsRaw,hc] using h
    apply (RawCircuit.check_isSome_iff n out).mp
    rw [←ho,Circuit.check_erase]
    rfl

end VOQC
