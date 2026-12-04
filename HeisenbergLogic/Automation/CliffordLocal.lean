/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.CliffordLocal.Pair
public import HeisenbergLogic.Pauli.Trace

/-!
# Local Clifford updates of phased Pauli rows

A Clifford primitive changes at most two Pauli positions and one finite phase. The data
lemmas identify these local updates with the reference ordered generator multiplication;
the existing exact operator soundness theorem is therefore reused without a new semantic
assumption.
-/

@[expose] public section

namespace HeisenbergLogic.Automation.CliffordLocal

open Stabilizer

variable {n : Nat}

private theorem row_ext {r s : PhasedPauli n} (hp : r.phase = s.phase)
    (hw : r.word = s.word) : r = s := by
  cases r
  cases s
  cases hp
  cases hw
  rfl

/-- A phase-bearing atom, with all spectator labels equal to identity. -/
private def weightedAtom (phase : Fin 4) (q : Fin n) (p : Pauli) : PhasedPauli n :=
  ⟨phase, PauliString.single q p⟩

private theorem weightedAtom_mul (phase : Fin 4) (q : Fin n) (p : Pauli)
    (r : PhasedPauli n) (hr : r.word q = .i) :
    (weightedAtom phase q p).mul r =
      ⟨phase + r.phase, Function.update r.word q p⟩ := by
  apply row_ext
  · apply Fin.ext
    simp [PhasedPauli.mul, weightedAtom, PauliString.productPhase_single_left, hr, Fin.val_add]
  · funext j
    by_cases hj : j = q
    · subst j
      simp [PhasedPauli.mul, weightedAtom, PauliString.product, PauliString.single, hr]
    · simp [PhasedPauli.mul, weightedAtom, PauliString.product, PauliString.single,
        PauliString.identity, hj]

private def placedAtom (phase : Pauli → Fin 4) (label : Pauli → Pauli)
    (t q : Fin n) (p : Pauli) : PhasedPauli n :=
  weightedAtom (if q = t then phase p else 0) q (if q = t then label p else p)

private def unaryPartial (phase : Pauli → Fin 4) (label : Pauli → Pauli)
    (t : Fin n) (w : PauliString n) (qs : List (Fin n)) : PhasedPauli n :=
  ⟨if t ∈ qs then phase (w t) else 0,
    fun j => if j ∈ qs then if j = t then label (w t) else w j else .i⟩

private def placedFactors (phase : Pauli → Fin 4) (label : Pauli → Pauli)
    (t : Fin n) (w : PauliString n) : List (Fin n) → PhasedPauli n
  | [] => .identity
  | q :: qs => (placedAtom phase label t q (w q)).mul
      (placedFactors phase label t w qs)

private theorem placedFactors_eq (phase : Pauli → Fin 4) (label : Pauli → Pauli)
    (t : Fin n) (w : PauliString n) (qs : List (Fin n)) (hqs : qs.Nodup) :
    placedFactors phase label t w qs = unaryPartial phase label t w qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq, htail⟩ := List.nodup_cons.mp hqs
    rw [placedFactors, ih htail]
    unfold placedAtom
    rw [weightedAtom_mul _ _ _ _ (by simp [unaryPartial, hq])]
    unfold unaryPartial
    congr 1
    · by_cases hqt : q = t
      · subst q
        simp [hq]
      · simp [hqt, Ne.symm hqt]
    · funext j
      by_cases hj : j = q
      · subst j
        simp [hq]
        split_ifs <;> simp_all
      · simp [hj, List.mem_cons]

private theorem placedFactors_all (phase : Pauli → Fin 4) (label : Pauli → Pauli)
    (t : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (placedFactors phase label t r.word (List.ofFn (fun q => q))) =
      unary phase label t r := by
  apply (congrArg (Clifford.shift r.phase)
    (placedFactors_eq phase label t r.word (List.ofFn (fun q : Fin n => q))
      (List.nodup_ofFn.mpr Function.injective_id))).trans
  apply row_ext
  · simp [unaryPartial, Clifford.shift, unary, List.mem_ofFn]
  · funext j
    simp [unaryPartial, Clifford.shift, unary, List.mem_ofFn, Function.update_apply]

private theorem imageAtom_h (t q : Fin n) (p : Pauli) :
    Clifford.imageAtom (.h t) q p = placedAtom hPhase hLabel t q p := by
  by_cases h : q = t
  · subst q
    cases p <;> simp [Clifford.imageAtom, Clifford.placedImage, Clifford.hImage,
      Clifford.shift, placedAtom, weightedAtom, hPhase, hLabel, PhasedPauli.atom,
      PhasedPauli.identity, PauliString.single, PauliString.identity]
  · simp [Clifford.imageAtom, Clifford.placedImage, h, placedAtom, weightedAtom,
      PhasedPauli.atom]

private theorem imageAtom_x (t q : Fin n) (p : Pauli) :
    Clifford.imageAtom (.x t) q p = placedAtom xPhase id t q p := by
  by_cases h : q = t
  · subst q
    cases p <;> simp [Clifford.imageAtom, Clifford.placedImage, Clifford.xImage,
      Clifford.shift, placedAtom, weightedAtom, xPhase, PhasedPauli.atom,
      PhasedPauli.identity, PauliString.single, PauliString.identity]
  · simp [Clifford.imageAtom, Clifford.placedImage, h, placedAtom, weightedAtom,
      PhasedPauli.atom]

private theorem imageAtom_z (t q : Fin n) (p : Pauli) :
    Clifford.imageAtom (.z t) q p = placedAtom zPhase id t q p := by
  by_cases h : q = t
  · subst q
    cases p <;> simp [Clifford.imageAtom, Clifford.placedImage, Clifford.zImage,
      Clifford.shift, placedAtom, weightedAtom, zPhase, PhasedPauli.atom,
      PhasedPauli.identity, PauliString.single, PauliString.identity]
  · simp [Clifford.imageAtom, Clifford.placedImage, h, placedAtom, weightedAtom,
      PhasedPauli.atom]

private theorem imageFactors_unary (g : SQIR.Gate n) (phase : Pauli → Fin 4)
    (label : Pauli → Pauli) (t : Fin n)
    (hg : ∀ q p, Clifford.imageAtom g q p = placedAtom phase label t q p)
    (w : PauliString n) (qs : List (Fin n)) :
    Clifford.imageFactorsReference g w qs = placedFactors phase label t w qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [Clifford.imageFactorsReference, placedFactors, hg, ih]

/-- The local Hadamard row is precisely the reference one-gate computation. -/
theorem hadamard_eq (q : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.h q) r.word (List.ofFn (fun q => q))) =
      hadamard q r := by
  rw [imageFactors_unary _ hPhase hLabel q (imageAtom_h q)]
  exact placedFactors_all hPhase hLabel q r

/-- The local X row is precisely the reference one-gate computation. -/
theorem pauliX_eq (q : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.x q) r.word (List.ofFn (fun q => q))) =
      pauliX q r := by
  rw [imageFactors_unary _ xPhase id q (imageAtom_x q)]
  exact placedFactors_all xPhase id q r

/-- The local Z row is precisely the reference one-gate computation. -/
theorem pauliZ_eq (q : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.z q) r.word (List.ofFn (fun q => q))) =
      pauliZ q r := by
  rw [imageFactors_unary _ zPhase id q (imageAtom_z q)]
  exact placedFactors_all zPhase id q r

private theorem imageAtom_s (t q : Fin n) (p : Pauli) :
    Clifford.imageAtom (.phase (1 / 2) t) q p = placedAtom sPhase sLabel t q p := by
  by_cases h : q = t
  · subst q
    cases p <;> norm_num [Clifford.imageAtom, Clifford.placedImage, Clifford.sImage,
      Clifford.shift, placedAtom, weightedAtom, sPhase, sLabel, PhasedPauli.atom,
      PhasedPauli.identity, PauliString.single, PauliString.identity]
  · norm_num [Clifford.imageAtom, Clifford.placedImage, h, placedAtom, weightedAtom,
      PhasedPauli.atom]

private theorem imageAtom_phase_zero (t q : Fin n) (p : Pauli) :
    Clifford.imageAtom (.phase 0 t) q p = placedAtom (fun _ => 0) id t q p := by
  simp [Clifford.imageAtom, placedAtom, weightedAtom, PhasedPauli.atom]

private theorem imageAtom_phase_one (t q : Fin n) (p : Pauli) :
    Clifford.imageAtom (.phase 1 t) q p = placedAtom zPhase id t q p := by
  simpa only [Clifford.imageAtom, zero_ne_one, one_ne_zero, ite_false, ite_true] using
    imageAtom_z t q p

private theorem phaseS_eq (q : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.phase (1 / 2) q) r.word
        (List.ofFn (fun q => q))) = phaseS q r := by
  rw [imageFactors_unary _ sPhase sLabel q (imageAtom_s q)]
  exact placedFactors_all sPhase sLabel q r

private theorem phaseZero_eq (q : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.phase 0 q) r.word (List.ofFn (fun q => q))) = r := by
  rw [imageFactors_unary _ (fun _ => 0) id q (imageAtom_phase_zero q)]
  apply (placedFactors_all (fun _ => 0) id q r).trans
  apply row_ext
  · simp [unary]
  · simp [unary]

private theorem phaseOne_eq (q : Fin n) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.phase 1 q) r.word (List.ofFn (fun q => q))) =
      pauliZ q r := by
  rw [imageFactors_unary _ zPhase id q (imageAtom_phase_one q)]
  exact placedFactors_all zPhase id q r

private theorem update_eq (g : SQIR.Gate n) (r : PhasedPauli n)
    (hg : Clifford.supported g = true) :
    update g r = Clifford.shift r.phase
      (Clifford.imageFactorsReference g r.word (List.ofFn (fun q => q))) := by
  cases g with
  | h q => exact (hadamard_eq q r).symm
  | x q => exact (pauliX_eq q r).symm
  | z q => exact (pauliZ_eq q r).symm
  | cx c t hct => exact (cnot_eq c t hct r).symm
  | phase a q =>
    have ha : a = 0 ∨ a = 1 ∨ a = 1 / 2 := by simpa [Clifford.supported] using hg
    rcases ha with rfl | rfl | rfl
    · simpa [update] using (phaseZero_eq q r).symm
    · simpa [update] using (phaseOne_eq q r).symm
    · simpa [update] using (phaseS_eq q r).symm

/-- Every local gate result equals the original phased-row result, including failures. -/
theorem forwardGate_eq (g : SQIR.Gate n) (r : PhasedPauli n) :
    forwardGate g r = Clifford.forwardGate g r := by
  rw [Clifford.forwardGate_eq_reference]
  unfold forwardGate Clifford.forwardGateReference
  split_ifs with hg
  · rw [update_eq g r hg]
  · rfl

/-- Local updates preserve exact circuit execution for every row and register width. -/
theorem forward_eq (c : SQIR.Circuit n) (r : PhasedPauli n) :
    forward c r = Clifford.forward c r := by
  induction c generalizing r with
  | nil => rfl
  | cons g gs ih =>
    simp only [forward, Clifford.forward, forwardGate_eq]
    cases h : Clifford.forwardGate g r with
    | none => rfl
    | some s => exact ih s

/-- Local execution supplies the same actual SQIR operator intertwiner. -/
theorem forward_sound {c : SQIR.Circuit n} {r s : PhasedPauli n}
    (h : forward c r = some s) : Intertwines c r.matrix s.matrix :=
  Clifford.forward_sound ((forward_eq c r).symm.trans h)

/-- Transport a row list with the same empty-family gate-domain check. -/
def forwardRows (c : SQIR.Circuit n) : List (PhasedPauli n) → Option (List (PhasedPauli n))
  | [] => if c.all Clifford.supported then some [] else none
  | r :: rs => do
    let s ← forward c r
    let ss ← forwardRows c rs
    pure (s :: ss)

/-- Complete row-family results, including failure, agree with the reference executor. -/
theorem forwardRows_eq (c : SQIR.Circuit n) (rs : List (PhasedPauli n)) :
    forwardRows c rs = Clifford.forwardRows c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [forwardRows, Clifford.forwardRows, forward_eq, ih]

/-- Local row-family execution retains the original whole-conjunction soundness theorem. -/
theorem forwardRows_sound {c : SQIR.Circuit n} {rs ss : List (PhasedPauli n)}
    (h : forwardRows c rs = some ss) :
    TripleAll c (rs.map PhasedPauli.matrix) (ss.map PhasedPauli.matrix) :=
  Clifford.forwardRows_sound ((forwardRows_eq c rs).symm.trans h)

end HeisenbergLogic.Automation.CliffordLocal
