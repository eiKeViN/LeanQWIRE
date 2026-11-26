/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Assertion
public import HeisenbergLogic.Logic
public import HeisenbergLogic.Conjugation

/-! # Verified executable forward Heisenberg propagation

The propagator consumes actual SQIR gates and circuits. It multiplies the images of the
coordinate-ordered Pauli factors and distributes through exact symbolic linear combinations.
Every accepted result transports the complete operator and therefore gives a sound Hoare rule.
Unsupported phase gates are rejected before examining an assertion, including a zero assertion.
The structural comparison checker is sound; it does not assert completeness of term ordering.
-/

@[expose] public section

namespace HeisenbergLogic.Symbolic

open SQIR

/-- Exact local Hadamard images, with the Y sign retained. -/
def hImage {n : Nat} (q : Fin n) : Pauli → Assertion n
  | .i => Assertion.one
  | .x => Assertion.atom q .z
  | .y => Assertion.scale (-1) (Assertion.atom q .y)
  | .z => Assertion.atom q .x

/-- Exact local S images in the forward conjugation direction. -/
def sImage {n : Nat} (q : Fin n) : Pauli → Assertion n
  | .i => Assertion.one
  | .x => Assertion.atom q .y
  | .y => Assertion.scale (-1) (Assertion.atom q .x)
  | .z => Assertion.atom q .z

/-- Local T images as exact additive assertions, including both non-Pauli outputs. -/
def tImage {n : Nat} (q : Fin n) : Pauli → Assertion n
  | .i => Assertion.one
  | .x => Assertion.scale Coeff.invSqrt2
      (Assertion.add (Assertion.atom q .x) (Assertion.atom q .y))
  | .y => Assertion.scale Coeff.invSqrt2
      (Assertion.add (Assertion.atom q .y) (Assertion.scale (-1) (Assertion.atom q .x)))
  | .z => Assertion.atom q .z

/-- Local Pauli-X images, retaining anticommutation signs. -/
def xImage {n : Nat} (q : Fin n) : Pauli → Assertion n
  | .i => Assertion.one
  | .x => Assertion.atom q .x
  | .y => Assertion.scale (-1) (Assertion.atom q .y)
  | .z => Assertion.scale (-1) (Assertion.atom q .z)

/-- Local Pauli-Z images, retaining anticommutation signs. -/
def zImage {n : Nat} (q : Fin n) : Pauli → Assertion n
  | .i => Assertion.one
  | .x => Assertion.scale (-1) (Assertion.atom q .x)
  | .y => Assertion.scale (-1) (Assertion.atom q .y)
  | .z => Assertion.atom q .z

/-- Apply a local generator image only at the selected coordinate; retain all spectators. -/
def placedImage {n : Nat} (r q : Fin n) (localImage : Pauli → Assertion n)
    (p : Pauli) : Assertion n :=
  if q = r then localImage p else Assertion.atom q p

/-- Generator images for the actual control/target labels; Y uses its exact `i X Z` factorization. -/
def cnotImage {n : Nat} (c t q : Fin n) (p : Pauli) : Assertion n :=
  if q = c then
    match p with
    | .i => Assertion.one
    | .x => Assertion.mul (Assertion.atom c .x) (Assertion.atom t .x)
    | .y => Assertion.scale Coeff.i (Assertion.mul
        (Assertion.mul (Assertion.atom c .x) (Assertion.atom t .x)) (Assertion.atom c .z))
    | .z => Assertion.atom c .z
  else if q = t then
    match p with
    | .i => Assertion.one
    | .x => Assertion.atom t .x
    | .y => Assertion.scale Coeff.i (Assertion.mul (Assertion.atom t .x)
        (Assertion.mul (Assertion.atom c .z) (Assertion.atom t .z)))
    | .z => Assertion.mul (Assertion.atom c .z) (Assertion.atom t .z)
  else Assertion.atom q p

/-- The exact supported domain is checked before traversing assertion terms. -/
def supported {n : Nat} : Gate n → Bool
  | .h _ | .x _ | .z _ | .cx _ _ _ => true
  | .phase a _ => decide (a = 0 ∨ a = 1 ∨ a = 1 / 2 ∨ a = 1 / 4)

/-- Internal generator-image kernel. Its semantic theorem requires `supported g = true`;
use `forwardGate` to enforce this domain at the executable boundary. -/
def image {n : Nat} : Gate n → Fin n → Pauli → Assertion n
  | .h r, q, p => placedImage r q (hImage r) p
  | .x r, q, p => placedImage r q (xImage r) p
  | .z r, q, p => placedImage r q (zImage r) p
  | .cx c t _, q, p => cnotImage c t q p
  | .phase a r, q, p =>
    if a = 0 then Assertion.atom q p
    else if a = 1 then placedImage r q (zImage r) p
    else if a = 1 / 2 then placedImage r q (sImage r) p
    else placedImage r q (tImage r) p

private theorem hImage_sound {n : Nat} (q : Fin n) (p : Pauli) :
    Intertwines [Gate.h q] (Pauli.at q p).val (hImage q p).denote := by
  rw [intertwines_singleton]
  cases p with
  | i => simp [hImage]
  | x => simpa [hImage] using Conjugation.h_x q
  | y => simpa [hImage] using Conjugation.h_y q
  | z => simpa [hImage] using Conjugation.h_z q

private theorem sImage_sound {n : Nat} (q : Fin n) (p : Pauli) :
    Intertwines [Gate.S q] (Pauli.at q p).val (sImage q p).denote := by
  rw [intertwines_singleton]
  cases p with
  | i => simp [sImage]
  | x => simpa [sImage] using Conjugation.s_x q
  | y => simpa [sImage] using Conjugation.s_y q
  | z => simpa [sImage] using Conjugation.s_z q

private theorem tImage_sound {n : Nat} (q : Fin n) (p : Pauli) :
    Intertwines [Gate.T q] (Pauli.at q p).val (tImage q p).denote := by
  rw [intertwines_singleton]
  cases p with
  | i => simp [tImage]
  | x => simpa [tImage] using Conjugation.t_x q
  | y => simpa [tImage, sub_eq_add_neg] using Conjugation.t_y q
  | z => simpa [tImage] using Conjugation.t_z q

private theorem local_anticommute {n : Nat} (q : Fin n) (p r : Pauli)
    (h : (p = .x ∧ r = .y) ∨ (p = .x ∧ r = .z) ∨ (p = .z ∧ r = .x) ∨
      (p = .z ∧ r = .y)) :
    (Pauli.at q p).val * (Pauli.at q r).val =
      -(Pauli.at q r).val * (Pauli.at q p).val := by
  rw [neg_mul, Pauli.at_product_val, Pauli.at_product_val]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Pauli.product, Pauli.productPhase, pow_succ]

private theorem xImage_sound {n : Nat} (q : Fin n) (p : Pauli) :
    Intertwines [Gate.x q] (Pauli.at q p).val (xImage q p).denote := by
  rw [intertwines_singleton]
  cases p with
  | i => simp [xImage]
  | x => simp [xImage, Pauli.at_x]
  | y =>
    simpa [xImage, Pauli.at_x] using
      local_anticommute q .x .y (Or.inl ⟨rfl, rfl⟩)
  | z =>
    simpa [xImage, Pauli.at_x] using
      local_anticommute q .x .z (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem zImage_sound {n : Nat} (q : Fin n) (p : Pauli) :
    Intertwines [Gate.z q] (Pauli.at q p).val (zImage q p).denote := by
  rw [intertwines_singleton]
  cases p with
  | i => simp [zImage]
  | x =>
    simpa [zImage, Pauli.at_z] using
      local_anticommute q .z .x (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | y =>
    simpa [zImage, Pauli.at_z] using
      local_anticommute q .z .y (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | z => simp [zImage, Pauli.at_z]

private theorem placedImage_sound {n : Nat} (g : Gate n) (r q : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) (hm : g.matrix = Matrix.unitaryAt r U)
    (f : Pauli → Assertion n) (p : Pauli)
    (hf : Intertwines [g] (Pauli.at r p).val (f p).denote) :
    Intertwines [g] (Pauli.at q p).val (placedImage r q f p).denote := by
  by_cases hqr : q = r
  · subst q
    simpa [placedImage] using hf
  · rw [intertwines_singleton]
    simpa only [placedImage, ite_eq_right hqr, Assertion.denote_atom, hm] using
      Conjugation.local_commute r q (Ne.symm hqr) U p

private theorem cnotImage_sound {n : Nat} (c t q : Fin n) (hct : c ≠ t) (p : Pauli) :
    Intertwines [Gate.cx c t hct] (Pauli.at q p).val (cnotImage c t q p).denote := by
  have hx : Intertwines [Gate.cx c t hct] (Pauli.at c .x).val
      (Assertion.mul (Assertion.atom c .x) (Assertion.atom t .x)).denote := by
    simpa using (intertwines_singleton _ _ _).2 (Conjugation.cnot_x_control c t hct)
  have hz : Intertwines [Gate.cx c t hct] (Pauli.at c .z).val
      (Assertion.atom c .z).denote := by
    simpa using (intertwines_singleton _ _ _).2 (Conjugation.cnot_z_control c t hct)
  have hxt : Intertwines [Gate.cx c t hct] (Pauli.at t .x).val
      (Assertion.atom t .x).denote := by
    simpa using (intertwines_singleton _ _ _).2 (Conjugation.cnot_x_target c t hct)
  have hzt : Intertwines [Gate.cx c t hct] (Pauli.at t .z).val
      (Assertion.mul (Assertion.atom c .z) (Assertion.atom t .z)).denote := by
    simpa using (intertwines_singleton _ _ _).2 (Conjugation.cnot_z_target c t hct)
  by_cases hqc : q = c
  · subst q
    cases p with
    | i => simp [cnotImage]
    | x => simpa [cnotImage] using hx
    | y =>
      simpa [cnotImage, Pauli.at_y_val] using (hx.mul hz).smul Complex.I
    | z => simpa [cnotImage] using hz
  · by_cases hqt : q = t
    · subst q
      cases p with
      | i => simp [cnotImage, hqc]
      | x => simpa [cnotImage, hqc] using hxt
      | y =>
        simpa [cnotImage, hqc, Pauli.at_y_val] using (hxt.mul hzt).smul Complex.I
      | z => simpa [cnotImage, hqc] using hzt
    · rw [intertwines_singleton]
      simpa [cnotImage, hqc, hqt] using Conjugation.cnot_spectator c t q hct hqc hqt p

/-- The exact local generator image is sound for each gate in the checked support domain. -/
theorem image_sound {n : Nat} (g : Gate n) (q : Fin n) (p : Pauli)
    (hs : supported g = true) :
    Intertwines [g] (Pauli.at q p).val (image g q p).denote := by
  cases g with
  | h r =>
    exact placedImage_sound (.h r) r q (qubitUnitary Qubit.H) rfl _ p (hImage_sound r p)
  | x r =>
    exact placedImage_sound (.x r) r q (qubitUnitary Qubit.X) rfl _ p (xImage_sound r p)
  | z r =>
    exact placedImage_sound (.z r) r q (qubitUnitary Qubit.Z) rfl _ p (zImage_sound r p)
  | cx c t hct => exact cnotImage_sound c t q hct p
  | phase a r =>
    have ha : a = 0 ∨ a = 1 ∨ a = 1 / 2 ∨ a = 1 / 4 := by
      simpa only [supported, decide_eq_true_eq] using hs
    rcases ha with rfl | rfl | rfl | rfl
    · simp [image, intertwines_singleton]
    · have h := placedImage_sound (.z r) r q (qubitUnitary Qubit.Z) rfl _ p (zImage_sound r p)
      simpa [image, intertwines_singleton] using h
    · have h := placedImage_sound (Gate.S r) r q (qubitUnitary Qubit.S)
        (Gate.matrix_S r) _ p (sImage_sound r p)
      simpa [image, Gate.S] using h
    · have h := placedImage_sound (Gate.T r) r q (qubitUnitary Qubit.T)
        (Gate.matrix_T r) _ p (tImage_sound r p)
      simpa [image, Gate.T] using h

/-- Multiply generator images in the supplied coordinate order, before term collection. -/
def imageFactors {n : Nat} (g : Gate n) (w : PauliString n) : List (Fin n) → Assertion n
  | [] => Assertion.one
  | q :: qs => Assertion.mul (image g q (w q)) (imageFactors g w qs)

private theorem imageFactors_sound {n : Nat} (g : Gate n) (w : PauliString n)
    (qs : List (Fin n)) (hs : supported g = true) :
    Intertwines [g] ((qs.map (fun q => (Pauli.at q (w q)).val)).prod)
      (imageFactors g w qs).denote := by
  induction qs with
  | nil => simp [imageFactors]
  | cons q qs ih =>
    simpa [imageFactors] using (image_sound g q (w q) hs).mul ih

/-- Image of a complete Pauli word in its established coordinate order. -/
def imageWord {n : Nat} (g : Gate n) (w : PauliString n) : Assertion n :=
  imageFactors g w (List.ofFn (fun q : Fin n => q))

private theorem matrix_eq_prod {n : Nat} (w : PauliString n) :
    w.matrix = (List.ofFn (fun q => (Pauli.at q (w q)).val)).prod := by
  change (Matrix.unitaryGroup (Register n) ℂ).subtype
    (List.ofFn (fun q => Pauli.at q (w q))).prod = _
  rw [map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, Submonoid.subtype_apply]

private theorem imageWord_sound {n : Nat} (g : Gate n) (w : PauliString n)
    (hs : supported g = true) : Intertwines [g] w.matrix (imageWord g w).denote := by
  simpa only [List.map_ofFn, Function.comp_def, matrix_eq_prod, imageWord] using
    imageFactors_sound g w (List.ofFn (fun q : Fin n => q)) hs

/-- Distribute generator transport through all exact coefficient-word terms.
Gate support is checked by `forwardGate` before this implementation kernel is called. -/
def imageAssertion {n : Nat} (g : Gate n) : Assertion n → Assertion n
  | [] => Assertion.zero
  | (c, w) :: a => Assertion.add (Assertion.scale c (imageWord g w)) (imageAssertion g a)

private theorem imageAssertion_sound {n : Nat} (g : Gate n) (a : Assertion n)
    (hs : supported g = true) :
    Intertwines [g] a.denote (imageAssertion g a).denote := by
  induction a with
  | nil => simp [imageAssertion]
  | cons cw a ih =>
    rcases cw with ⟨c, w⟩
    simpa [imageAssertion] using ((imageWord_sound g w hs).smul (Coeff.eval c)).add ih

/-- Executable forward transport through one supported SQIR gate. -/
def forwardGate {n : Nat} (g : Gate n) (a : Assertion n) : Option (Assertion n) :=
  if supported g then some ((imageAssertion g a).collectFast) else none

/-- Every successful symbolic gate step transports the exact full-register operator. -/
theorem forwardGate_sound {n : Nat} {g : Gate n} {a b : Assertion n}
    (h : forwardGate g a = some b) : Intertwines [g] a.denote b.denote := by
  unfold forwardGate at h
  simp only [Assertion.collectFast_eq_collectTerms] at h
  split at h
  next hs =>
    have hb : (imageAssertion g a).collectTerms = b := Option.some.inj h
    subst b
    simpa only [Assertion.denote_collectTerms] using imageAssertion_sound g a hs
  next => simp at h

/-- Unsupported gates fail even on the zero assertion. -/
theorem forwardGate_of_unsupported {n : Nat} (g : Gate n) (a : Assertion n)
    (h : supported g = false) : forwardGate g a = none := by
  simp [forwardGate, h]

/-- Execute symbolic transport in the actual SQIR circuit's left-to-right gate order. -/
def forward {n : Nat} : Circuit n → Assertion n → Option (Assertion n)
  | [], a => some a.collectFast
  | g :: gs, a => (forwardGate g a).bind (forward gs)

/-- Transparent kernel proof view of propagation, retaining exact collection order. -/
def forwardReference {n : Nat} : Circuit n → Assertion n → Option (Assertion n)
  | [], a => some a.collectTerms
  | g :: gs, a =>
    if supported g then forwardReference gs ((imageAssertion g a).collectTerms) else none

/-- Runtime hash acceleration has exactly the transparent reference's output. -/
theorem forward_eq_reference {n : Nat} (c : Circuit n) (a : Assertion n) :
    forward c a = forwardReference c a := by
  induction c generalizing a with
  | nil => simp only [forward, forwardReference, Assertion.collectFast_eq_collectTerms]
  | cons g gs ih =>
    simp only [forward, forwardGate, Assertion.collectFast_eq_collectTerms, forwardReference]
    split <;> simp_all

/-- Every circuit in the declared executable gate domain has an actual computed output. -/
theorem forward_exists {n : Nat} (c : Circuit n) (a : Assertion n)
    (hc : ∀ g ∈ c, supported g = true) : ∃ b, forward c a = some b := by
  induction c generalizing a with
  | nil => exact ⟨a.collectFast, rfl⟩
  | cons g gs ih =>
    have hg : supported g = true := hc g List.mem_cons_self
    have hgs : ∀ k ∈ gs, supported k = true :=
      fun k hk => hc k (List.mem_cons_of_mem g hk)
    obtain ⟨b, hb⟩ := ih ((imageAssertion g a).collectFast) hgs
    exact ⟨b, by simp only [forward, forwardGate, hg, ↓reduceIte, Option.bind_some, hb]⟩

/-- Successful propagation is universally sound at every width and for every exact assertion. -/
theorem forward_sound {n : Nat} {c : Circuit n} {a b : Assertion n}
    (h : forward c a = some b) : Intertwines c a.denote b.denote := by
  induction c generalizing a b with
  | nil =>
    have hb : a.collectTerms = b := by
      simpa only [Assertion.collectFast_eq_collectTerms] using Option.some.inj h
    subst b
    simpa only [Assertion.denote_collectTerms] using Intertwines.skip a.denote
  | cons g gs ih =>
    cases hg : forwardGate g a with
    | none => simp [forward, hg] at h
    | some a' =>
      have ht : forward gs a' = some b := by simpa [forward, hg] using h
      simpa only [List.singleton_append] using (forwardGate_sound hg).seq (ih ht)

/-- The executable propagator yields the corresponding +1-eigenspace Hoare triple. -/
theorem forward_triple {n : Nat} {c : Circuit n} {a b : Assertion n}
    (h : forward c a = some b) : Triple c a.denote b.denote := (forward_sound h).sound

/-- Compare collected exact terms. Structural equality is sufficient; ordering completeness is
not claimed. Unsupported gates return false before any expected-result comparison. -/
def check {n : Nat} (c : Circuit n) (a b : Assertion n) : Bool :=
  match forward c a with
  | none => false
  | some out => decide (out.collectTerms = b.collectTerms)

/-- A successful certificate comparison proves exact operator transport. -/
theorem check_sound {n : Nat} {c : Circuit n} {a b : Assertion n}
    (h : check c a b = true) : Intertwines c a.denote b.denote := by
  unfold check at h
  cases hf : forward c a with
  | none => simp [hf] at h
  | some out =>
    have he : out.collectTerms = b.collectTerms := by simpa only [hf, decide_eq_true_eq] using h
    have hm : out.denote = b.denote := by
      simpa only [Assertion.denote_collectTerms] using congrArg Assertion.denote he
    simpa only [hm] using forward_sound hf

/-- A successful executable certificate comparison is sound for source-style Hoare validity. -/
theorem check_triple {n : Nat} {c : Circuit n} {a b : Assertion n}
    (h : check c a b = true) : Triple c a.denote b.denote := (check_sound h).sound

end HeisenbergLogic.Symbolic
