/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingConstraints.Main
public import VOQC.Main.Lcr
public import VOQC.Optimize1qGates.Basic

/-! # Verified optimization entry points

The source composition runs Nam optimization and then IBM one-qubit optimization. Exact
rational conversion has an explicit domain, so the combined source pipeline returns Option.
The separately available IBM pipeline covers every real-angle Full circuit.
-/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

noncomputable def optimizeIbm {n : Nat} (c : Full.Circuit n) : Full.Circuit n :=
  Full.ofIBM (IBM.optimize1q (Full.toIBM c))

theorem optimizeIbm_correct {n : Nat} (c : Full.Circuit n) :
    (Full.toProgram (optimizeIbm c)).PhaseEquivalent (Full.toProgram c) := by
  rcases IBM.optimize1q_phaseEquivalent (Full.toIBM c) with ⟨z,hz,he⟩
  refine ⟨z,hz,?_⟩
  simp only [Full.toProgram_matrix]
  rw [optimizeIbm,Full.ofIBM_matrix]
  simp only [NativeCircuit.toProgram_matrix] at he
  change (IBM.matrix (IBM.optimize1q (Full.toIBM c))).val =
    z • (IBM.matrix (Full.toIBM c)).val at he
  rw [Full.toIBM_matrix] at he
  exact he

theorem optimizeIbm_channel {n : Nat} (c : Full.Circuit n) :
    (Full.toProgram (optimizeIbm c)).channel = (Full.toProgram c).channel :=
  (optimizeIbm_correct c).channel_eq

theorem optimizeIbm_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Full.Circuit n)
    (hc : FullRespects edge c) : FullRespects edge (optimizeIbm c) := by
  apply nativeRespects_of_edges edge _ hc
  simp only [optimizeIbm,Full.ofIBM_lower,IBM.optimize1q_edges,Full.toIBM_lower]

/-- Native gate count compares like alphabets, before and after optimization. -/
theorem optimizeIbm_native_length_le {n : Nat} (c : Full.Circuit n) :
    (Full.lower (optimizeIbm c)).length ≤ (Full.lower c).length := by
  simpa only [optimizeIbm,Full.ofIBM_lower,Full.toIBM_lower] using
    IBM.optimize1q_length_le (Full.toIBM c)

theorem optimizeIbm_onlyIbm {n : Nat} (c : Full.Circuit n) :
    ∀ a ∈ optimizeIbm c,OnlyIbm a := ofIBM_onlyIbm _

/-- The source's actual final pipeline: Nam first, then IBM one-qubit optimization. -/
noncomputable def optimize {n : Nat} (c : Full.Circuit n) : Option (Full.Circuit n) :=
  (optimizeNam c).map optimizeIbm

theorem optimize_isSome {n : Nat} (c : Full.Circuit n) :
    (optimize c).isSome = true ↔ Full.RationalDomain c := by
  simp only [optimize,Option.isSome_map,optimizeNam,onRzQ_isSome]

theorem optimize_correct {n : Nat} (c out : Full.Circuit n) (h : optimize c = some out) :
    (Full.toProgram out).PhaseEquivalent (Full.toProgram c) := by
  cases hn : optimizeNam c with
  | none => simp [optimize,hn] at h
  | some r =>
    have he : optimizeIbm r = out := by simpa [optimize,hn] using h
    rw [←he]
    exact (optimizeIbm_correct r).trans (optimizeNam_correct c r hn)

theorem optimize_channel {n : Nat} (c out : Full.Circuit n) (h : optimize c = some out) :
    (Full.toProgram out).channel = (Full.toProgram c).channel := (optimize_correct c out h).channel_eq

theorem optimize_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : optimize c = some out) : FullRespects edge out := by
  cases hn : optimizeNam c with
  | none => simp [optimize,hn] at h
  | some r =>
    have he : optimizeIbm r = out := by simpa [optimize,hn] using h
    rw [←he]
    exact optimizeIbm_respects edge r (optimizeNam_respects edge c r hc hn)

theorem optimize_onlyIbm {n : Nat} (c out : Full.Circuit n) (h : optimize c = some out) :
    ∀ a ∈ out,OnlyIbm a := by
  cases hn : optimizeNam c with
  | none => simp [optimize,hn] at h
  | some r =>
    have he : optimizeIbm r = out := by simpa [optimize,hn] using h
    rw [←he]
    exact optimizeIbm_onlyIbm r

/-- Total real-angle entry point: apply IBM optimization when rationalization is unavailable. -/
noncomputable def optimizeAvailable {n : Nat} (c : Full.Circuit n) : Full.Circuit n :=
  match optimize c with | some out => out | none => optimizeIbm c

theorem optimizeAvailable_correct {n : Nat} (c : Full.Circuit n) :
    (Full.toProgram (optimizeAvailable c)).PhaseEquivalent (Full.toProgram c) := by
  cases h : optimize c with
  | none => simpa only [optimizeAvailable,h] using optimizeIbm_correct c
  | some out => simpa only [optimizeAvailable,h] using optimize_correct c out h

theorem optimizeAvailable_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Full.Circuit n)
    (hc : FullRespects edge c) : FullRespects edge (optimizeAvailable c) := by
  cases h : optimize c with
  | none => simpa only [optimizeAvailable,h] using optimizeIbm_respects edge c hc
  | some out => simpa only [optimizeAvailable,h] using optimize_respects edge c out hc h

/-- Full raw arity, bounds and alias checks run before mathematical angle conversion. -/
noncomputable def optimizeRaw (n : Nat) (c : List (RawApplication Full.Gate)) :
    Option (List (RawApplication Full.Gate)) :=
  (VOQC.checkList n c).bind (fun checked => (optimize checked).map eraseList)

noncomputable def optimizeIbmRaw (n : Nat) (c : List (RawApplication Full.Gate)) :
    Option (List (RawApplication Full.Gate)) :=
  (VOQC.checkList n c).map (fun checked => eraseList (optimizeIbm checked))

theorem optimizeIbmRaw_isSome (n : Nat) (c : List (RawApplication Full.Gate)) :
    (optimizeIbmRaw n c).isSome = true ↔ ∀ a ∈ c,a.WellTyped n := by
  simp only [optimizeIbmRaw,Option.isSome_map,checkList_isSome]

@[simp] theorem optimizeRaw_erase {n : Nat} (c : Full.Circuit n) :
    optimizeRaw n (eraseList c) = (optimize c).map eraseList := by
  simp [optimizeRaw]

theorem optimizeRaw_of_check {n : Nat} {c : List (RawApplication Full.Gate)} {checked : Full.Circuit n}
    (h : VOQC.checkList n c = some checked) : optimizeRaw n c = (optimize checked).map eraseList := by
  simp [optimizeRaw,h]

theorem optimizeAvailable_channel {n : Nat} (c : Full.Circuit n) :
    (Full.toProgram (optimizeAvailable c)).channel = (Full.toProgram c).channel :=
  (optimizeAvailable_correct c).channel_eq

theorem optimizeRaw_isSome {n : Nat} (c : List (RawApplication Full.Gate)) :
    (optimizeRaw n c).isSome = true ↔
      ∃ checked : Full.Circuit n,VOQC.checkList n c = some checked ∧ Full.RationalDomain checked := by
  cases hc : VOQC.checkList n c with
  | none => simp [optimizeRaw,hc]
  | some checked => simp [optimizeRaw,hc,optimize_isSome]

theorem optimizeRaw_output_wellTyped {n : Nat} {c out : List (RawApplication Full.Gate)}
    (h : optimizeRaw n c = some out) : ∀ a ∈ out,a.WellTyped n := by
  cases hc : VOQC.checkList n c with
  | none => simp [optimizeRaw,hc] at h
  | some checked =>
    cases ho : optimize checked with
    | none => simp [optimizeRaw,hc,ho] at h
    | some typed =>
      have he : eraseList typed = out := by simpa [optimizeRaw,hc,ho] using h
      rw [←he]
      exact (checkList_isSome n (eraseList typed)).mp (by simp)

end VOQC.Main
