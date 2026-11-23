/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Layouts.Basic

/-! # Exact finite-table layout I/O contracts -/

@[expose] public section
namespace VOQC.Layout

/-- Successful parsing is exactly representability as a bijective physical-to-logical table. -/
theorem checkList_isSome_iff {n} (xs : List Nat) :
    (checkList (n := n) xs).isSome = true ↔ ∃ lay : VOQC.Layout n, toList lay = xs := by
  constructor
  · intro h
    cases hc : checkList (n := n) xs with
    | none => simp [hc] at h
    | some lay => exact ⟨lay, toList_of_checkList hc⟩
  · rintro ⟨lay, rfl⟩
    simp

/-- A serialized layout has the exact register width, bounded entries, and no duplicates. -/
theorem toList_valid {n} (lay : VOQC.Layout n) :
    (toList lay).length = n ∧ (∀ v ∈ toList lay, v < n) ∧ (toList lay).Nodup := by
  refine ⟨by simp [toList], ?_, ?_⟩
  · intro v hv
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hv
    exact (lay.symm p).isLt
  · apply List.nodup_ofFn.mpr
    intro a b h
    exact lay.symm.injective (Fin.ext h)

/-- Every bounded, duplicate-free table of the correct width represents a layout. -/
theorem exists_of_valid {n} (xs : List Nat) (hlen : xs.length = n)
    (hb : ∀ v ∈ xs, v < n) (hn : xs.Nodup) :
    ∃ lay : VOQC.Layout n, toList lay = xs := by
  let b : Fin n → Fin n := fun p =>
    ⟨xs[p.val]'(by omega), hb _ (List.getElem_mem _)⟩
  have hi : Function.Injective b := by
    intro i j hij
    have hv : xs[i.val]'(by omega) = xs[j.val]'(by omega) := congrArg Fin.val hij
    have he := List.nodup_iff_injective_get.mp hn
      (show xs.get ⟨i.val, by omega⟩ = xs.get ⟨j.val, by omega⟩ from hv)
    exact Fin.ext (congrArg (fun p : Fin xs.length => p.val) he)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective b ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨e.symm, ?_⟩
  apply List.ext_getElem
  · simp [toList, hlen]
  · intro i hi hj
    simp only [toList, Equiv.symm_symm] at hi ⊢
    rw [List.getElem_ofFn]
    rfl

/-- Checking rejects precisely wrong widths, out-of-bounds entries, or duplicate logical qubits. -/
theorem checkList_valid_iff {n} (xs : List Nat) :
    (checkList (n := n) xs).isSome = true ↔
      xs.length = n ∧ (∀ v ∈ xs, v < n) ∧ xs.Nodup := by
  rw [checkList_isSome_iff]
  constructor
  · rintro ⟨lay, rfl⟩
    exact toList_valid lay
  · rintro ⟨hlen, hb, hn⟩
    exact exists_of_valid xs hlen hb hn

end VOQC.Layout
