/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.CliffordLocal.Data
public import HeisenbergLogic.Pauli.Trace

/-! # Exact two-position CNOT factorization -/

@[expose] public section

namespace HeisenbergLogic.Automation.CliffordLocal

open Stabilizer

variable {n : Nat}

private theorem pair_ext {r s : PhasedPauli n} (hp : r.phase = s.phase)
    (hw : r.word = s.word) : r = s := by
  cases r; cases s; cases hp; cases hw; rfl

private def pairWord (c t : Fin n) (a b : Pauli) : PauliString n :=
  fun j => if j = c then a else if j = t then b else .i

private def pairRow (c t : Fin n) (a b : Pauli) : PhasedPauli n := ⟨0, pairWord c t a b⟩

private theorem phase_pair (c t : Fin n) (hct : c ≠ t) (a b : Pauli)
    (w : PauliString n) :
    PauliString.productPhase (pairWord c t a b) w =
      Pauli.productPhase a (w c) + Pauli.productPhase b (w t) := by
  unfold PauliString.productPhase
  have hf : (fun j => Pauli.productPhase (pairWord c t a b j) (w j)) =
      (fun j => (if j = c then Pauli.productPhase a (w c) else 0) +
        (if j = t then Pauli.productPhase b (w t) else 0)) := by
    funext j
    by_cases hc : j = c
    · subst j; simp [pairWord, hct]
    · by_cases ht : j = t
      · subst j; simp [pairWord, Ne.symm hct]
      · simp [pairWord, hc, ht]
  rw [hf, Finset.sum_add_distrib]
  simp

private theorem cnot_control_image (c t : Fin n) (hct : c ≠ t) (a : Pauli) :
    Clifford.cnotImage c t c a = pairRow c t (cnotControl a .i) (cnotTarget a .i) := by
  apply pair_ext
  · apply Fin.ext
    cases a <;> simp only [Clifford.cnotImage]
    all_goals simp only [Clifford.shift, PhasedPauli.mul, PhasedPauli.atom,
      PhasedPauli.identity, pairRow]
    all_goals try simp only [PauliString.productPhase_single_left,
      PauliString.productPhase_single_right]
    all_goals simp [PauliString.product, PauliString.single, PauliString.identity,
      Pauli.product, Pauli.productPhase,
      hct, Ne.symm hct]
  · funext j
    by_cases hc : j = c
    · subst j
      cases a <;> simp [Clifford.cnotImage, Clifford.shift, PhasedPauli.mul,
        PhasedPauli.atom, PhasedPauli.identity, PauliString.product, PauliString.single,
        PauliString.identity, pairRow, pairWord, cnotControl, cnotTarget, Pauli.product,
        hct]
    · by_cases ht : j = t
      · subst j
        cases a <;> simp [Clifford.cnotImage, Clifford.shift, PhasedPauli.mul,
          PhasedPauli.atom, PhasedPauli.identity, PauliString.product, PauliString.single,
          PauliString.identity, pairRow, pairWord, cnotControl, cnotTarget, Pauli.product,
          Ne.symm hct]
      · cases a <;> simp [Clifford.cnotImage, Clifford.shift, PhasedPauli.mul,
          PhasedPauli.atom, PhasedPauli.identity, PauliString.product, PauliString.single,
          PauliString.identity, pairRow, pairWord, cnotControl, cnotTarget, Pauli.product,
          hc, ht]

private theorem cnot_target_image (c t : Fin n) (hct : c ≠ t) (b : Pauli) :
    Clifford.cnotImage c t t b = pairRow c t (cnotControl .i b) (cnotTarget .i b) := by
  apply pair_ext
  · apply Fin.ext
    cases b <;> simp only [Clifford.cnotImage, ite_eq_right (Ne.symm hct)]
    all_goals simp only [Clifford.shift, PhasedPauli.mul, PhasedPauli.atom,
      PhasedPauli.identity, pairRow]
    all_goals try simp only [PauliString.productPhase_single_left,
      PauliString.productPhase_single_right]
    all_goals simp [PauliString.product, PauliString.single, PauliString.identity,
      Pauli.product, Pauli.productPhase,
      Ne.symm hct]
  · funext j
    by_cases hc : j = c
    · subst j
      cases b <;> simp [Clifford.cnotImage, Clifford.shift, PhasedPauli.mul,
        PhasedPauli.atom, PhasedPauli.identity, PauliString.product, PauliString.single,
        PauliString.identity, pairRow, pairWord, cnotControl, cnotTarget, Pauli.product,
        hct, Ne.symm hct]
    · by_cases ht : j = t
      · subst j
        cases b <;> simp [Clifford.cnotImage, Clifford.shift, PhasedPauli.mul,
          PhasedPauli.atom, PhasedPauli.identity, PauliString.product, PauliString.single,
          PauliString.identity, pairRow, pairWord, cnotControl, cnotTarget, Pauli.product,
          Ne.symm hct]
      · cases b <;> simp [Clifford.cnotImage, Clifford.shift, PhasedPauli.mul,
          PhasedPauli.atom, PhasedPauli.identity, PauliString.product, PauliString.single,
          PauliString.identity, pairRow, pairWord, cnotControl, cnotTarget, Pauli.product,
          Ne.symm hct, hc, ht]

private theorem control_step (c t : Fin n) (hct : c ≠ t) (a b : Pauli)
    (r : PhasedPauli n) (hp : r.phase = 0)
    (hc : r.word c = cnotControl .i b) (ht : r.word t = cnotTarget .i b) :
    (Clifford.cnotImage c t c a).mul r =
      ⟨cnotPhase a b, fun j => if j = c then cnotControl a b
        else if j = t then cnotTarget a b else r.word j⟩ := by
  rw [cnot_control_image c t hct a]
  apply pair_ext
  · apply Fin.ext
    change (0 + r.phase.val + PauliString.productPhase (pairWord c t _ _) r.word) % 4 = _
    rw [phase_pair c t hct, hp, hc, ht]
    cases a <;> cases b <;>
      simp [cnotPhase, cnotControl, cnotTarget, Pauli.product, Pauli.productPhase]
  · funext j
    by_cases hjc : j = c
    · subst j
      simp only [PhasedPauli.word_mul, pairRow, pairWord, PauliString.product,
        ↓reduceIte, hc]
      cases a <;> cases b <;> rfl
    · by_cases hjt : j = t
      · subst j
        simp only [PhasedPauli.word_mul, pairRow, pairWord, PauliString.product,
          ite_eq_right (Ne.symm hct), ↓reduceIte, ht]
        cases a <;> cases b <;> rfl
      · simp [PhasedPauli.word_mul, pairRow, pairWord, PauliString.product, hjc, hjt]

private theorem target_step (c t : Fin n) (hct : c ≠ t) (a b : Pauli)
    (r : PhasedPauli n) (hp : r.phase = 0)
    (hc : r.word c = cnotControl a .i) (ht : r.word t = cnotTarget a .i) :
    (Clifford.cnotImage c t t b).mul r =
      ⟨cnotPhase a b, fun j => if j = c then cnotControl a b
        else if j = t then cnotTarget a b else r.word j⟩ := by
  rw [cnot_target_image c t hct b]
  apply pair_ext
  · apply Fin.ext
    change (0 + r.phase.val + PauliString.productPhase (pairWord c t _ _) r.word) % 4 = _
    rw [phase_pair c t hct, hp, hc, ht]
    cases a <;> cases b <;>
      simp [cnotPhase, cnotControl, cnotTarget, Pauli.product, Pauli.productPhase]
  · funext j
    by_cases hjc : j = c
    · subst j
      simp only [PhasedPauli.word_mul, pairRow, pairWord, PauliString.product,
        ↓reduceIte, hc]
      cases a <;> cases b <;> rfl
    · by_cases hjt : j = t
      · subst j
        simp only [PhasedPauli.word_mul, pairRow, pairWord, PauliString.product,
          ite_eq_right (Ne.symm hct), ↓reduceIte, ht]
        cases a <;> cases b <;> rfl
      · simp [PhasedPauli.word_mul, pairRow, pairWord, PauliString.product, hjc, hjt]

private def partialRow (c t : Fin n) (w : PauliString n) (qs : List (Fin n)) : PhasedPauli n :=
  let a := if c ∈ qs then w c else .i
  let b := if t ∈ qs then w t else .i
  ⟨cnotPhase a b, fun j => if j = c then cnotControl a b
    else if j = t then cnotTarget a b else if j ∈ qs then w j else .i⟩

private theorem phase_right_i (a : Pauli) : cnotPhase a .i = 0 := by cases a <;> rfl

private theorem plain_atom_mul (q : Fin n) (p : Pauli) (r : PhasedPauli n)
    (hr : r.word q = .i) :
    (PhasedPauli.atom q p).mul r = ⟨r.phase, Function.update r.word q p⟩ := by
  apply pair_ext
  · apply Fin.ext
    simp [PhasedPauli.mul, PhasedPauli.atom, PauliString.productPhase_single_left,
      hr, Nat.mod_eq_of_lt r.phase.isLt]
  · funext j
    by_cases hj : j = q
    · subst j
      simp [PhasedPauli.mul, PhasedPauli.atom, PauliString.product, PauliString.single, hr]
    · simp [PhasedPauli.mul, PhasedPauli.atom, PauliString.product, PauliString.single,
        PauliString.identity, hj]

private theorem factors_partialRow (c t : Fin n) (hct : c ≠ t) (w : PauliString n)
    (qs : List (Fin n)) (hqs : qs.Nodup) :
    Clifford.imageFactorsReference (.cx c t hct) w qs = partialRow c t w qs := by
  induction qs with
  | nil =>
    apply pair_ext
    · simp [Clifford.imageFactorsReference, PhasedPauli.identity, partialRow, cnotPhase]
    · funext j
      simp [Clifford.imageFactorsReference, partialRow, PhasedPauli.identity, PauliString.identity, cnotControl, cnotTarget, Pauli.product]
  | cons q qs ih =>
    obtain ⟨hq, htail⟩ := List.nodup_cons.mp hqs
    simp only [Clifford.imageFactorsReference, Clifford.imageAtom]
    rw [ih htail]
    by_cases hqc : q = c
    · subst q
      rw [control_step c t hct (w c) (if t ∈ qs then w t else .i) _
        (by simp [partialRow, hq, cnotPhase])
        (by simp [partialRow, hq])
        (by simp [partialRow, hq, Ne.symm hct])]
      apply pair_ext
      · simp [partialRow, Ne.symm hct]
      · funext j
        by_cases hjc : j = c
        · subst j; simp [partialRow, Ne.symm hct]
        · by_cases hjt : j = t
          · subst j; simp [partialRow, Ne.symm hct]
          · simp [partialRow, hjc, hjt, Ne.symm hct]
    · by_cases hqt : q = t
      · subst q
        rw [target_step c t hct (if c ∈ qs then w c else .i) (w t) _
          (by simp [partialRow, hq, phase_right_i])
          (by simp [partialRow, hq])
          (by simp [partialRow, hq, Ne.symm hct])]
        apply pair_ext
        · simp [partialRow, hct]
        · funext j
          by_cases hjc : j = c
          · subst j; simp [partialRow, hct]
          · by_cases hjt : j = t
            · subst j; simp [partialRow, hct, Ne.symm hct]
            · simp [partialRow, hjc, hjt, hct]
      · have hzero : (partialRow c t w qs).word q = .i := by
          simp [partialRow, hqc, hqt, hq]
        rw [show Clifford.cnotImage c t q (w q) = PhasedPauli.atom q (w q) by
          simp [Clifford.cnotImage, hqc, hqt], plain_atom_mul q (w q) _ hzero]
        apply pair_ext
        · simp [partialRow, Ne.symm hqc, Ne.symm hqt]
        · funext j
          by_cases hjq : j = q
          · subst j
            simp [partialRow, hqc, hqt, hq]
          · simp [partialRow, hjq, Ne.symm hqc, Ne.symm hqt]

/-- Exact arbitrary-width CNOT row calculation with complete phase and all spectators. -/
theorem cnot_eq (c t : Fin n) (hct : c ≠ t) (r : PhasedPauli n) :
    Clifford.shift r.phase
      (Clifford.imageFactorsReference (.cx c t hct) r.word (List.ofFn (fun q => q))) =
      cnot c t r := by
  apply (congrArg (Clifford.shift r.phase)
    (factors_partialRow c t hct r.word (List.ofFn (fun q : Fin n => q))
      (List.nodup_ofFn.mpr Function.injective_id))).trans
  apply pair_ext
  · simp [partialRow, Clifford.shift, cnot, List.mem_ofFn]
  · funext j
    by_cases hc : j = c
    · subst j; simp [partialRow, Clifford.shift, cnot, List.mem_ofFn, hct]
    · by_cases ht : j = t
      · subst j; simp [partialRow, Clifford.shift, cnot, List.mem_ofFn, Ne.symm hct]
      · simp [partialRow, Clifford.shift, cnot, List.mem_ofFn, hc, ht]

end HeisenbergLogic.Automation.CliffordLocal
