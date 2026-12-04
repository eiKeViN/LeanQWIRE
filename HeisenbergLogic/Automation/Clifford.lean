/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Propagation
public import HeisenbergLogic.Stabilizer.Tableau

/-! # Direct Clifford transport of phased Pauli rows

This executable path uses only finite phases and Pauli labels. It retains all scalar signs
while avoiding the rational coefficient representation needed by additive T propagation.
Unsupported gates return failure; clients may then use the general additive transformer.
-/

@[expose] public section

namespace HeisenbergLogic.Automation.Clifford

open Stabilizer

variable {n : Nat}

/-- Add an exact quarter-turn scalar to a phased row. -/
def shift (phase : Fin 4) (r : PhasedPauli n) : PhasedPauli n :=
  ⟨phase + r.phase, r.word⟩

theorem matrix_shift (phase : Fin 4) (r : PhasedPauli n) :
    (shift phase r).matrix = (Complex.I ^ phase.val) • r.matrix := by
  simp only [shift, PhasedPauli.matrix, Fin.val_add, PhasedPauli.i_pow_mod, pow_add,
    smul_smul]

/-- Primitive Clifford domain, checked even when there are no rows to transport. -/
def supported : SQIR.Gate n → Bool
  | .h _ | .x _ | .z _ | .cx _ _ _ => true
  | .phase a _ => decide (a = 0 ∨ a = 1 ∨ a = 1 / 2)

/-- Hadamard's one-coordinate images retain the negative Y sign. -/
def hImage (q : Fin n) : Pauli → PhasedPauli n
  | .i => .identity
  | .x => .atom q .z
  | .y => shift 2 (.atom q .y)
  | .z => .atom q .x

/-- S maps X to Y and Y to negative X. -/
def sImage (q : Fin n) : Pauli → PhasedPauli n
  | .i => .identity
  | .x => .atom q .y
  | .y => shift 2 (.atom q .x)
  | .z => .atom q .z

/-- X conjugation flips the Y and Z signs. -/
def xImage (q : Fin n) : Pauli → PhasedPauli n
  | .i => .identity
  | .x => .atom q .x
  | .y => shift 2 (.atom q .y)
  | .z => shift 2 (.atom q .z)

/-- Z conjugation flips the X and Y signs. -/
def zImage (q : Fin n) : Pauli → PhasedPauli n
  | .i => .identity
  | .x => shift 2 (.atom q .x)
  | .y => shift 2 (.atom q .y)
  | .z => .atom q .z

/-- Apply a local image at its gate coordinate and preserve each spectator atom. -/
def placedImage (r q : Fin n) (f : Pauli → PhasedPauli n) (p : Pauli) : PhasedPauli n :=
  if q = r then f p else .atom q p

/-- CNOT generator images, with Y expanded as the exact phased product iXZ. -/
def cnotImage (c t q : Fin n) (p : Pauli) : PhasedPauli n :=
  if q = c then
    match p with
    | .i => .identity
    | .x => (PhasedPauli.atom c .x).mul (.atom t .x)
    | .y => shift 1 (((PhasedPauli.atom c .x).mul (.atom t .x)).mul (.atom c .z))
    | .z => .atom c .z
  else if q = t then
    match p with
    | .i => .identity
    | .x => .atom t .x
    | .y => shift 1 ((PhasedPauli.atom t .x).mul ((PhasedPauli.atom c .z).mul (.atom t .z)))
    | .z => (PhasedPauli.atom c .z).mul (.atom t .z)
  else .atom q p

/-- Local generator image; `forwardGate` checks its Clifford premise before using it. -/
def imageAtom : SQIR.Gate n → Fin n → Pauli → PhasedPauli n
  | .h r, q, p => placedImage r q (hImage r) p
  | .x r, q, p => placedImage r q (xImage r) p
  | .z r, q, p => placedImage r q (zImage r) p
  | .cx c t _, q, p => cnotImage c t q p
  | .phase a r, q, p =>
    if a = 0 then .atom q p
    else if a = 1 then placedImage r q (zImage r) p
    else placedImage r q (sImage r) p

private theorem hImage_matrix (q : Fin n) (p : Pauli) :
    (hImage q p).matrix = (Symbolic.hImage q p).denote := by
  cases p <;> simp [hImage, Symbolic.hImage, matrix_shift, pow_succ]

private theorem sImage_matrix (q : Fin n) (p : Pauli) :
    (sImage q p).matrix = (Symbolic.sImage q p).denote := by
  cases p <;> simp [sImage, Symbolic.sImage, matrix_shift, pow_succ]

private theorem xImage_matrix (q : Fin n) (p : Pauli) :
    (xImage q p).matrix = (Symbolic.xImage q p).denote := by
  cases p <;> simp [xImage, Symbolic.xImage, matrix_shift, pow_succ]

private theorem zImage_matrix (q : Fin n) (p : Pauli) :
    (zImage q p).matrix = (Symbolic.zImage q p).denote := by
  cases p <;> simp [zImage, Symbolic.zImage, matrix_shift, pow_succ]

private theorem placedImage_matrix (r q : Fin n) (f : Pauli → PhasedPauli n)
    (a : Pauli → Symbolic.Assertion n) (p : Pauli)
    (h : ∀ p, (f p).matrix = (a p).denote) :
    (placedImage r q f p).matrix = (Symbolic.placedImage r q a p).denote := by
  by_cases hqr : q = r <;> simp [placedImage, Symbolic.placedImage, hqr, h]

private theorem cnotImage_matrix (c t q : Fin n) (p : Pauli) :
    (cnotImage c t q p).matrix = (Symbolic.cnotImage c t q p).denote := by
  by_cases hqc : q = c
  · subst q
    cases p <;> simp [cnotImage, Symbolic.cnotImage, PhasedPauli.matrix_mul,
      matrix_shift, pow_succ]
  · by_cases hqt : q = t
    · subst q
      cases p <;> simp [cnotImage, Symbolic.cnotImage, hqc, PhasedPauli.matrix_mul,
        matrix_shift, pow_succ]
    · simp [cnotImage, Symbolic.cnotImage, hqc, hqt]

/-- Finite-phase images agree with the existing proved additive generator semantics. -/
theorem imageAtom_sound (g : SQIR.Gate n) (q : Fin n) (p : Pauli)
    (hg : supported g = true) :
    Intertwines [g] (Pauli.at q p).val (imageAtom g q p).matrix := by
  have hs : Symbolic.supported g = true := by
    cases g <;> simp_all [supported, Symbolic.supported]
    tauto
  have h := Symbolic.image_sound g q p hs
  suffices he : (imageAtom g q p).matrix = (Symbolic.image g q p).denote by
    simpa only [he] using h
  cases g with
  | h r => exact placedImage_matrix r q _ _ p (hImage_matrix r)
  | x r => exact placedImage_matrix r q _ _ p (xImage_matrix r)
  | z r => exact placedImage_matrix r q _ _ p (zImage_matrix r)
  | cx c t hct => exact cnotImage_matrix c t q p
  | phase a r =>
    have ha : a = 0 ∨ a = 1 ∨ a = 1 / 2 := by simpa [supported] using hg
    rcases ha with rfl | rfl | rfl
    · simp [imageAtom, Symbolic.image]
    · simpa [imageAtom, Symbolic.image] using
        placedImage_matrix r q _ _ p (zImage_matrix r)
    · simpa [imageAtom, Symbolic.image] using
        placedImage_matrix r q _ _ p (sImage_matrix r)

/-- Original ordered product retained as an exact specification for optimized execution. -/
def imageFactorsReference (g : SQIR.Gate n) (w : PauliString n) : List (Fin n) → PhasedPauli n
  | [] => .identity
  | q :: qs => (imageAtom g q (w q)).mul (imageFactorsReference g w qs)

private theorem imageFactorsReference_sound (g : SQIR.Gate n) (w : PauliString n)
    (qs : List (Fin n)) (hg : supported g = true) :
    Intertwines [g] ((qs.map (fun q => (Pauli.at q (w q)).val)).prod)
      (imageFactorsReference g w qs).matrix := by
  induction qs with
  | nil => simp [imageFactorsReference]
  | cons q qs ih =>
    simpa only [imageFactorsReference, PhasedPauli.matrix_mul, List.map_cons, List.prod_cons] using
      (imageAtom_sound g q (w q) hg).mul ih

private theorem atom_identity (q : Fin n) :
    PhasedPauli.atom q .i = PhasedPauli.identity := by
  unfold PhasedPauli.atom PhasedPauli.identity
  congr 1
  funext r
  simp [PauliString.single, PauliString.identity, Function.update_apply]

private theorem identity_mul (r : PhasedPauli n) : PhasedPauli.identity.mul r = r := by
  cases r with
  | mk phase word =>
    simp [PhasedPauli.identity, PhasedPauli.mul, Nat.mod_eq_of_lt phase.isLt]

/-- Every primitive gate maps an identity atom to the exact identity row. -/
theorem imageAtom_identity (g : SQIR.Gate n) (q : Fin n) :
    imageAtom g q .i = PhasedPauli.identity := by
  cases g <;> simp [imageAtom, placedImage, cnotImage, hImage, xImage, zImage, sImage,
    atom_identity]

/-- Omit identity factors without changing the order of nonidentity factors. -/
def imageFactors (g : SQIR.Gate n) (w : PauliString n) : List (Fin n) → PhasedPauli n
  | [] => .identity
  | q :: qs => if w q = .i then imageFactors g w qs
      else (imageAtom g q (w q)).mul (imageFactors g w qs)

/-- Sparse execution preserves the complete phase and word, including repeated indices. -/
theorem imageFactors_eq_reference (g : SQIR.Gate n) (w : PauliString n)
    (qs : List (Fin n)) : imageFactors g w qs = imageFactorsReference g w qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [imageFactors, imageFactorsReference]
    split_ifs with h
    · rw [h, imageAtom_identity, identity_mul, ih]
    · rw [ih]

private theorem imageFactors_sound (g : SQIR.Gate n) (w : PauliString n)
    (qs : List (Fin n)) (hg : supported g = true) :
    Intertwines [g] ((qs.map (fun q => (Pauli.at q (w q)).val)).prod)
      (imageFactors g w qs).matrix := by
  rw [imageFactors_eq_reference]
  exact imageFactorsReference_sound g w qs hg

private theorem word_matrix (w : PauliString n) :
    w.matrix = (List.ofFn (fun q => (Pauli.at q (w q)).val)).prod := by
  change (Matrix.unitaryGroup (SQIR.Register n) ℂ).subtype
    (List.ofFn (fun q => Pauli.at q (w q))).prod = _
  rw [map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, Submonoid.subtype_apply]

/-- Transport one row, materializing its word labels before the next gate reads them. -/
def forwardGate (g : SQIR.Gate n) (r : PhasedPauli n) : Option (PhasedPauli n) :=
  if supported g then some (Tableau.rowSnapshot
    (shift r.phase (imageFactors g r.word (List.ofFn (fun q => q))))) else none

/-- The original dense-factor step, for exact compatibility and resource comparisons. -/
def forwardGateReference (g : SQIR.Gate n) (r : PhasedPauli n) : Option (PhasedPauli n) :=
  if supported g then some (Tableau.rowSnapshot
    (shift r.phase (imageFactorsReference g r.word (List.ofFn (fun q => q))))) else none

/-- Optimizing the product does not change successful rows or unsupported-gate failure. -/
theorem forwardGate_eq_reference (g : SQIR.Gate n) (r : PhasedPauli n) :
    forwardGate g r = forwardGateReference g r := by
  simp only [forwardGate, forwardGateReference, imageFactors_eq_reference]

/-- Every successful row step certifies exact intertwining through the actual SQIR gate. -/
theorem forwardGate_sound {g : SQIR.Gate n} {r s : PhasedPauli n}
    (h : forwardGate g r = some s) : Intertwines [g] r.matrix s.matrix := by
  unfold forwardGate at h
  split_ifs at h with hg
  · cases h
    rw [Tableau.rowSnapshot_eq, matrix_shift]
    have hi := (imageFactors_sound g r.word (List.ofFn (fun q => q)) hg).smul
      (Complex.I ^ r.phase.val)
    change Intertwines [g] ((Complex.I ^ r.phase.val) • r.word.matrix) _
    simpa only [List.map_ofFn, Function.comp_def, ← word_matrix] using hi

/-- Execute the Clifford fragment in circuit order, failing at the first unsupported gate. -/
def forward : SQIR.Circuit n → PhasedPauli n → Option (PhasedPauli n)
  | [], r => some r
  | g :: gs, r => (forwardGate g r).bind (forward gs)

/-- Original circuit execution through dense factor steps. -/
def forwardReference : SQIR.Circuit n → PhasedPauli n → Option (PhasedPauli n)
  | [], r => some r
  | g :: gs, r => (forwardGateReference g r).bind (forwardReference gs)

/-- Exact compatibility for every circuit and every phase-aware input row. -/
theorem forward_eq_reference (c : SQIR.Circuit n) (r : PhasedPauli n) :
    forward c r = forwardReference c r := by
  induction c generalizing r with
  | nil => rfl
  | cons g gs ih =>
    simp only [forward, forwardReference, forwardGate_eq_reference]
    cases forwardGateReference g r with
    | none => rfl
    | some t => exact ih t

/-- Successful finite-phase circuit execution has a universal operator transport theorem. -/
theorem forward_sound {c : SQIR.Circuit n} {r s : PhasedPauli n}
    (h : forward c r = some s) : Intertwines c r.matrix s.matrix := by
  induction c generalizing r with
  | nil =>
    cases h
    exact Intertwines.skip _
  | cons g gs ih =>
    cases hf : forwardGate g r with
    | none => simp [forward, hf] at h
    | some t =>
      have ht : forward gs t = some s := by simpa [forward, hf] using h
      simpa only [List.singleton_append] using (forwardGate_sound hf).seq (ih ht)

/-- Transport a complete row family, checking the gate domain even for an empty family. -/
def forwardRows (c : SQIR.Circuit n) : List (PhasedPauli n) → Option (List (PhasedPauli n))
  | [] => if c.all supported then some [] else none
  | r :: rs => do
    let s ← forward c r
    let ss ← forwardRows c rs
    pure (s :: ss)

/-- The complete computed row family is a sound postcondition for the same actual circuit. -/
theorem forwardRows_sound {c : SQIR.Circuit n} {rs ss : List (PhasedPauli n)}
    (h : forwardRows c rs = some ss) :
    TripleAll c (rs.map PhasedPauli.matrix) (ss.map PhasedPauli.matrix) := by
  induction rs generalizing ss with
  | nil =>
    have he : ss = [] := by
      unfold forwardRows at h
      split_ifs at h
      cases h
      rfl
    subst ss
    exact TripleAll.nil c
  | cons r rs ih =>
    cases hf : forward c r with
    | none => simp [forwardRows, hf] at h
    | some s =>
      cases hrs : forwardRows c rs with
      | none => simp [forwardRows, hf, hrs] at h
      | some ts =>
        simp [forwardRows, hf, hrs] at h
        cases h
        exact TripleAll.cons (forward_sound hf).sound (ih hrs)

end HeisenbergLogic.Automation.Clifford
