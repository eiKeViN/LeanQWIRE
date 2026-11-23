/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Control
public import SQIR.ExtractionGateSet.Freshness

/-! # Checked external entry points for named extraction operations -/

@[expose] public section
namespace SQIR.Extraction

/-- All source transformations check complete operands before emitting a replacement tree. -/
noncomputable def Source.transform (n : Nat) (op : Checked n → Checked n) (s : Source) :
    Option Source := (s.check n).map (fun c => (op c).erase)

@[simp] theorem Source.transform_isSome_iff (n : Nat) (op : Checked n → Checked n) (s : Source) :
    (s.transform n op).isSome = true ↔ s.WellTyped n := by simp [transform]

theorem Source.transform_output_wellTyped {n : Nat} (op : Checked n → Checked n)
    {s out : Source} (h : s.transform n op = some out) : out.WellTyped n := by
  cases hc : s.check n with
  | none => simp [transform,hc] at h
  | some c =>
    simp [transform,hc] at h
    rw [←h]
    exact (op c).erase_wellTyped

noncomputable def Source.invert (n : Nat) (s : Source) : Option Source :=
  s.transform n Checked.invert

noncomputable def Source.decomposeToVOQC1 (n : Nat) (s : Source) : Option Source :=
  s.transform n Checked.decomposeToVOQC1

noncomputable def Source.decomposeToVOQC2 (n : Nat) (s : Source) : Option Source :=
  s.transform n Checked.decomposeToVOQC2

noncomputable def Source.decomposeToVOQC (n : Nat) (s : Source) : Option Source :=
  s.transform n Checked.decomposeToVOQC

theorem Source.invert_denote {n : Nat} {s : Source} {c : Checked n}
    (h : s.check n = some c) :
    (s.invert n).bind (Source.denote n) = some c.matrix⁻¹ := by
  simp [invert,transform,h,denote,Checked.invert_matrix]

theorem Source.decomposeToVOQC_denote {n : Nat} {s : Source} {c : Checked n}
    (h : s.check n = some c) :
    (s.decomposeToVOQC n).bind (Source.denote n) = some c.matrix := by
  simp [decomposeToVOQC,transform,h,denote,Checked.decomposeToVOQC_matrix]

noncomputable instance {n : Nat} (q : Fin n) (c : Checked n) : Decidable (c.Fresh q) :=
  decidable_of_iff (q ∉ c.lower.support)
    (NativeCircuit.fresh_iff_not_mem_support q c.lower).symm

/-- Fuel exhaustion and invalid/freshness failures are explicit; neither produces a dummy SKIP. -/
noncomputable def Source.controlFuel (n q fuel : Nat) (s : Source) : Option Source := do
  let c ← s.check n
  if hq : q < n then
    if hf : c.Fresh ⟨q,hq⟩ then
      (Checked.controlFuel fuel ⟨q,hq⟩ c hf).map Checked.erase
    else none
  else none

/-- The default checked compiler supplies a proved sufficient structural fuel bound. -/
noncomputable def Source.control (n q : Nat) (s : Source) : Option Source := do
  let c ← s.check n
  if hq : q < n then
    if hf : c.Fresh ⟨q,hq⟩ then some (c.control ⟨q,hq⟩ hf).erase else none
  else none

theorem Source.control_of_checked {n : Nat} (q : Fin n) (c : Checked n) (h : c.Fresh q) :
    c.erase.control n q.val = some (c.control q h).erase := by
  simp only [control,Checked.check_erase]
  dsimp only [Bind.bind,Option.bind]
  rw [dite_eq_left q.isLt,dite_eq_left h]

theorem Source.control_guaranteed {n : Nat} (q : Fin n) (c : Checked n) (h : c.Fresh q) :
    (c.erase.control n q.val).isSome = true := by rw [control_of_checked q c h]; rfl

theorem Source.controlFuel_guaranteed {n : Nat} (q : Fin n) (c : Checked n)
    (h : c.Fresh q) (fuel : Nat) (hf : c.depth < fuel) :
    (c.erase.controlFuel n q.val fuel).isSome = true := by
  simp only [controlFuel,Checked.check_erase]
  dsimp only [Bind.bind,Option.bind]
  rw [dite_eq_left q.isLt,dite_eq_left h]
  simpa only [Option.isSome_map] using Checked.controlFuel_success c fuel q h hf

/-- Source control has exactly the same coherent amplitude contract as the native backend. -/
theorem Source.control_matrix_apply {n : Nat} (q : Fin n) (c : Checked n)
    (h : c.Fresh q) (a b : Register n) :
    (((c.control q h).erase.check n).map (fun out => out.matrix.val a b)) =
      some (if a q then c.matrix.val a b else (1 : Matrix (Register n) (Register n) ℂ) a b) := by
  simp only [Checked.check_erase,Option.map_some,Checked.control_matrix_apply]

/-- Every valid raw source and existing fresh control has a successful computed-fuel compilation. -/
theorem Source.control_guaranteed_of_wellTyped {n q : Nat} (s : Source)
    (hq : q < n) (hw : s.WellTyped n) (hf : s.Fresh q) :
    (s.control n q).isSome = true := by
  cases hc : s.check n with
  | none =>
    have hh := (Source.check_isSome_iff n s).mpr hw
    simp [hc] at hh
  | some c =>
    have he := Source.erase_of_check hc
    have hf' : c.Fresh ⟨q,hq⟩ := (Checked.fresh_erase_iff ⟨q,hq⟩ c).mpr (by
      simpa only [he] using hf)
    rw [←he]
    exact Source.control_guaranteed ⟨q,hq⟩ c hf'

/-- Successful external control also returns a source accepted at the original register width. -/
theorem Source.control_output_wellTyped {n q : Nat} {s out : Source}
    (h : s.control n q = some out) : out.WellTyped n := by
  cases hc : s.check n with
  | none => simp [control,hc] at h
  | some c =>
    simp only [control,hc] at h
    dsimp only [Bind.bind,Option.bind] at h
    split at h
    next hq =>
      split at h
      next hf =>
        cases h
        exact (c.control ⟨q,hq⟩ hf).erase_wellTyped
      next => cases h
    next => cases h

end SQIR.Extraction
