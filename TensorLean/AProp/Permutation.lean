/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Semantics
public import ForMathlib.Basic.PEquiv
public import Mathlib.Data.List.FinRange

/-!
# Checked source-order wire permutations

TensorRocq lists the input read at each output position: `[1, 2, 0]` sends the
three outputs to inputs `1`, `2`, and `0`, respectively. Native port equivalences
run from input positions to output positions, so this list describes the inverse
equivalence. The decoder checks bounds, compatibility and totality using native
partial equivalences, then certifies that its output has exactly the supplied order.
Malformed lists are rejected rather than repaired or assigned default positions.
-/

@[expose] public section

namespace TensorLean.AProp

variable {G A R : Type*} {n m : ℕ}

/-- Read a source output-order list as a certified native permutation. Each list entry is
the input position read by the corresponding output. -/
def decodePermutation (n : ℕ) (order : List ℕ) :
    Option {e : Equiv.Perm (Fin n) // List.ofFn (fun j => (e.symm j).val) = order} := do
  if order.length = n then
    let inputs ← order.mapM fun i => if h : i < n then some (⟨i, h⟩ : Fin n) else none
    let ports ← PEquiv.insertPairs (⊥ : Fin n ≃. Fin n) ((List.finRange n).zip inputs)
    let outputToInput ← ports.toEquiv?
    let e := outputToInput.symm
    if h : List.ofFn (fun j => (e.symm j).val) = order then some ⟨e, h⟩ else none
  else none

/-- The accepted permutation retains the supplied output order exactly. -/
theorem decodePermutation_eq_some_order {order : List ℕ}
    {decoded : {e : Equiv.Perm (Fin n) // List.ofFn (fun j => (e.symm j).val) = order}}
    (_h : decodePermutation n order = some decoded) :
    List.ofFn (fun j => (decoded.val.symm j).val) = order := decoded.property

/-- Accepted lists contain each input port exactly once. -/
theorem decodePermutation_eq_some_valid {order : List ℕ}
    {decoded : {e : Equiv.Perm (Fin n) // List.ofFn (fun j => (e.symm j).val) = order}}
    (_h : decodePermutation n order = some decoded) :
    order.length = n ∧ order.Nodup ∧ ∀ i, i ∈ order ↔ i < n := by
  rw [← decoded.property]
  refine ⟨List.length_ofFn, List.nodup_ofFn.mpr
    (Fin.val_injective.comp decoded.val.symm.injective), ?_⟩
  intro i
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact (decoded.val.symm j).isLt
  · intro hi
    exact ⟨decoded.val ⟨i, hi⟩, by simp⟩

/-- A source order has one entry per output port. -/
theorem decodePermutation_eq_none_of_length_ne {order : List ℕ} (h : order.length ≠ n) :
    decodePermutation n order = none := by
  simp [decodePermutation, h]

/-- A repeated input is rejected rather than silently reused. -/
theorem decodePermutation_eq_none_of_not_nodup {order : List ℕ} (h : ¬ order.Nodup) :
    decodePermutation n order = none := by
  cases hs : decodePermutation n order with
  | none => rfl
  | some decoded => exact (h (decodePermutation_eq_some_valid hs).2.1).elim

/-- Out-of-range positions are rejected rather than clamped to a valid port. -/
theorem decodePermutation_eq_none_of_mem_ge {order : List ℕ} {i : ℕ}
    (hi : i ∈ order) (hn : n ≤ i) : decodePermutation n order = none := by
  cases hs : decodePermutation n order with
  | none => rfl
  | some decoded =>
    exact (Nat.not_lt_of_ge hn ((decodePermutation_eq_some_valid hs).2.2 i |>.mp hi)).elim

/-- Omitting any input port prevents a complete permutation from being returned. -/
theorem decodePermutation_eq_none_of_missing {order : List ℕ} {i : ℕ}
    (hi : i < n) (hmem : i ∉ order) : decodePermutation n order = none := by
  cases hs : decodePermutation n order with
  | none => rfl
  | some decoded =>
    exact (hmem ((decodePermutation_eq_some_valid hs).2.2 i |>.mpr hi)).elim

/-- Build raw syntax only after the source output-order list has been checked. -/
def permutationOfList (n : ℕ) (order : List ℕ) : Option (AProp G n n) :=
  (decodePermutation n order).map fun decoded => .permutation decoded.val

/-- Every accepted term is a native wire permutation with the certified source order. -/
theorem permutationOfList_eq_some_iff {order : List ℕ} {t : AProp G n n} :
    permutationOfList n order = some t ↔
      ∃ decoded, decodePermutation n order = some decoded ∧
        t = .permutation decoded.val := by
  simp only [permutationOfList, Option.map_eq_some_iff]
  constructor
  · rintro ⟨decoded, hdecoded, rfl⟩
    exact ⟨decoded, hdecoded, rfl⟩
  · rintro ⟨decoded, hdecoded, rfl⟩
    exact ⟨decoded, hdecoded, rfl⟩

/-- The native permutation reads inputs in inverse-port order at the outputs. -/
theorem eval_permutation_outputOrder [DecidableEq A] [Semiring R]
    (d : Domain A) (I : G → List A → List A → R) (e : Fin n ≃ Fin m)
    (v : Boundary A n) (w : Boundary A m) :
    eval d I (.permutation e) v w = if w = v ∘ e.symm then 1 else 0 := by
  have h : v = w ∘ e ↔ w = v ∘ e.symm := by
    constructor
    · intro hv
      funext j
      simpa [Function.comp_def] using (congrFun hv (e.symm j)).symm
    · intro hw
      funext i
      simpa [Function.comp_def] using (congrFun hw (e i)).symm
  change (if v = w ∘ e then (1 : R) else 0) = _
  simp only [h]

/-- The checked list-to-syntax adapter has the native permutation semantics and preserves
the source list as the order in which the output boundary reads its inputs. -/
theorem eval_permutationOfList [DecidableEq A] [Semiring R]
    (d : Domain A) (I : G → List A → List A → R) {order : List ℕ} {t : AProp G n n}
    (h : permutationOfList n order = some t) :
    ∃ e : Equiv.Perm (Fin n),
      List.ofFn (fun j => (e.symm j).val) = order ∧
      ∀ v w, eval d I t v w = if w = v ∘ e.symm then 1 else 0 := by
  obtain ⟨decoded, _, rfl⟩ := permutationOfList_eq_some_iff.mp h
  exact ⟨decoded.val, decoded.property, eval_permutation_outputOrder d I decoded.val⟩

end TensorLean.AProp
