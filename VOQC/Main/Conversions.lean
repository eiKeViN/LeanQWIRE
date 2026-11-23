/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Nam
public import VOQC.FullGateSet.RotationBasis
public import VOQC.Main.Statistics

/-! # Verified Full-basis wrappers and explicit rational conversion domains

Full circuits retain all twenty-one named constructors. Real-angle conversion into the rational
phase alphabet is partial exactly on the proved rational domain; it never rounds an angle.
-/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

abbrev Circ := Full.Circuit

/-- Exact embedding of a rational gate list back into the named Full alphabet. -/
def liftRzQ {n : Nat} (c : Circuit n) : Full.Circuit n := RzQ.toFull (RzQ.ofSQIR c)

@[simp] theorem liftRzQ_matrix {n : Nat} (c : Circuit n) :
    Full.matrix (liftRzQ c) = c.matrix := by
  simp only [liftRzQ,RzQ.toFull_matrix,RzQ.lower_ofSQIR_matrix]

theorem liftRzQ_phaseEquivalent {n : Nat} {a b : Circuit n} (h : a.PhaseEquivalent b) :
    (Full.toProgram (liftRzQ a)).PhaseEquivalent b.toProgram := by
  rcases h with ⟨z,hz,he⟩
  refine ⟨z,hz,?_⟩
  simpa only [Full.toProgram_matrix,liftRzQ_matrix,Circuit.toProgram_matrix] using he

noncomputable def onRzQ {n : Nat} (pass : Circuit n → Circuit n) (c : Full.Circuit n) :
    Option (Full.Circuit n) := (Full.toRzQ c).map (fun r => liftRzQ (pass r))

theorem onRzQ_isSome {n : Nat} (pass : Circuit n → Circuit n) (c : Full.Circuit n) :
    (onRzQ pass c).isSome = true ↔ Full.RationalDomain c := by
  simp only [onRzQ,Option.isSome_map,Full.toRzQ_isSome]

theorem onRzQ_correct {n : Nat} (pass : Circuit n → Circuit n)
    (hp : ∀ r,(pass r).PhaseEquivalent r) (c out : Full.Circuit n)
    (h : onRzQ pass c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) := by
  cases hc : Full.toRzQ c with
  | none => simp [onRzQ,hc] at h
  | some r =>
    have he : liftRzQ (pass r) = out := by simpa [onRzQ,hc] using h
    rw [←he]
    exact (liftRzQ_phaseEquivalent (hp r)).trans (Full.toRzQ_correct c hc).symm

noncomputable def convertToRzQ {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ id c

theorem convertToRzQ_correct {n : Nat} (c out : Full.Circuit n)
    (h : convertToRzQ c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct id Circuit.PhaseEquivalent.refl c out h

noncomputable def convertToIbm {n : Nat} (c : Full.Circuit n) : Full.Circuit n :=
  Full.ofIBM (Full.toIBM c)

theorem convertToIbm_matrix {n : Nat} (c : Full.Circuit n) :
    Full.matrix (convertToIbm c) = Full.matrix c := Full.ofIBM_toIBM_matrix c

noncomputable def replaceRzQApp {n : Nat} : Full.App n → Full.App n
  | .app (.rzq a) qs => .app (.u1 ((a : ℝ)*Real.pi)) qs
  | a => a

noncomputable def replaceRzQ {n : Nat} (c : Full.Circuit n) : Full.Circuit n := c.map replaceRzQApp

theorem replaceRzQApp_lower {n : Nat} (a : Full.App n) :
    Full.gateSet.lowerApp (replaceRzQApp a) = Full.gateSet.lowerApp a := by
  cases a with | app g qs => cases g <;> rfl

theorem replaceRzQ_lower {n : Nat} (c : Full.Circuit n) :
    Full.lower (replaceRzQ c) = Full.lower c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    change Full.gateSet.lowerApp (replaceRzQApp a) ++ Full.lower (replaceRzQ tail) =
      Full.gateSet.lowerApp a ++ Full.lower tail
    rw [replaceRzQApp_lower,ih]

theorem replaceRzQ_matrix {n : Nat} (c : Full.Circuit n) :
    Full.matrix (replaceRzQ c) = Full.matrix c := by simp only [Full.matrix,replaceRzQ_lower]

noncomputable def decomposeToCnot {n : Nat} (c : Full.Circuit n) : Full.Circuit n := convertToIbm c

theorem decomposeToCnot_matrix {n : Nat} (c : Full.Circuit n) :
    Full.matrix (decomposeToCnot c) = Full.matrix c := convertToIbm_matrix c

def OnlyIbm {n : Nat} : Full.App n → Prop
  | .app (.u1 _) _ | .app (.u2 _ _) _ | .app (.u3 _ _ _) _ | .app .cx _ => True
  | _ => False

def NoRzQ {n : Nat} : Full.App n → Prop
  | .app (.rzq _) _ => False
  | _ => True

theorem ofIBM_onlyIbm {n : Nat} (c : IBM.Circuit n) : ∀ a ∈ Full.ofIBM c,OnlyIbm a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  cases b with | app g qs => cases g <;> trivial

theorem convertToIbm_onlyIbm {n : Nat} (c : Full.Circuit n) :
    ∀ a ∈ convertToIbm c,OnlyIbm a := ofIBM_onlyIbm _

theorem replaceRzQ_noRzQ {n : Nat} (c : Full.Circuit n) : ∀ a ∈ replaceRzQ c,NoRzQ a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  cases b with | app g qs => cases g <;> trivial

noncomputable def notPropagation {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.notPropagation c
noncomputable def hadamardReduction {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.hadamardReduction c
noncomputable def cancelSingleQubitGates {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.cancelSingleQubitGates c
noncomputable def cancelTwoQubitGates {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.cancelTwoQubitGates c
noncomputable def mergeRotations {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.mergeRotations c
noncomputable def optimizeNam {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.optimizeNam c
noncomputable def optimizeNamLight {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  onRzQ VOQC.optimizeNamLight c

theorem notPropagation_correct {n : Nat} (c out : Full.Circuit n)
    (h : notPropagation c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ VOQC.notPropagation_phaseEquivalent c out h

theorem hadamardReduction_correct {n : Nat} (c out : Full.Circuit n)
    (h : hadamardReduction c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ VOQC.hadamardReduction_phaseEquivalent c out h

theorem cancelSingleQubitGates_correct {n : Nat} (c out : Full.Circuit n)
    (h : cancelSingleQubitGates c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ (fun r => Circuit.PhaseEquivalent.of_matrix_eq (VOQC.cancelSingleQubitGates_matrix r)) c out h

theorem cancelTwoQubitGates_correct {n : Nat} (c out : Full.Circuit n)
    (h : cancelTwoQubitGates c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ (fun r => Circuit.PhaseEquivalent.of_matrix_eq (VOQC.cancelTwoQubitGates_matrix r)) c out h

theorem mergeRotations_correct {n : Nat} (c out : Full.Circuit n)
    (h : mergeRotations c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ (fun r => Circuit.PhaseEquivalent.of_matrix_eq (VOQC.mergeRotations_matrix r)) c out h

theorem optimizeNam_correct {n : Nat} (c out : Full.Circuit n)
    (h : optimizeNam c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ VOQC.optimizeNam_phaseEquivalent c out h

theorem optimizeNamLight_correct {n : Nat} (c out : Full.Circuit n)
    (h : optimizeNamLight c = some out) : (Full.toProgram out).PhaseEquivalent (Full.toProgram c) :=
  onRzQ_correct _ VOQC.optimizeNamLight_phaseEquivalent c out h

def OnlyRzQ {n : Nat} : Full.App n → Prop
  | .app .h _ | .app .x _ | .app (.rzq _) _ | .app .cx _ => True
  | _ => False

theorem liftRzQ_onlyRzQ {n : Nat} (c : Circuit n) : ∀ a ∈ liftRzQ c,OnlyRzQ a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  cases b with | app g qs => cases g <;> trivial

theorem onRzQ_onlyRzQ {n : Nat} (pass : Circuit n → Circuit n) (c out : Full.Circuit n)
    (h : onRzQ pass c = some out) : ∀ a ∈ out,OnlyRzQ a := by
  cases hr : Full.toRzQ c with
  | none => simp [onRzQ,hr] at h
  | some r =>
    have he : liftRzQ (pass r) = out := by simpa [onRzQ,hr] using h
    rw [←he]
    exact liftRzQ_onlyRzQ _

@[simp] theorem replaceRzQ_length {n : Nat} (c : Full.Circuit n) :
    (replaceRzQ c).length = c.length := List.length_map ..

end VOQC.Main
