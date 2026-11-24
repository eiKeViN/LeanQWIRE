/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeEmbedding
public import Mathlib.Logic.Equiv.Fintype

/-! # Exact native-circuit action on arbitrary physical subregisters

Operand embeddings extend the contiguous tensor and permutation interfaces.
These generic native-gate laws are shared by clients such as VQO's QFT compiler.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace SQIR
open scoped BigOperators

@[simp] theorem NativeGate.map_comp {l m n : Nat} (f : Fin l ↪ Fin m)
    (g : Fin m ↪ Fin n) (c : NativeGate l) :
    (c.map f).map g = c.map (f.trans g) := by
  cases c <;> rfl

@[simp] theorem NativeCircuit.map_comp {l m n : Nat} (f : Fin l ↪ Fin m)
    (g : Fin m ↪ Fin n) (c : NativeCircuit l) :
    (c.map f).map g = c.map (f.trans g) := by
  simp [NativeCircuit.map, List.map_map, Function.comp_def]

private theorem exists_map_coordinates_add {m s : Nat} (f : Fin m ↪ Fin (m+s)) :
    ∃ e : Register (m+s) ≃ Register m × Register s,
      (∀ x, (e x).1 = x ∘ f) ∧
      (∀ x y, (e x).2 = (e y).2 ↔
        ∀ q, (∀ i, f i ≠ q) → x q = y q) ∧
      ∀ c : NativeCircuit m, (c.map f).matrix =
        Matrix.unitaryTransport e (Matrix.unitaryTensor c.matrix 1) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAddEmb s) f (Fin.castAddEmb s).injective f.injective
  let e := (Register.relabel σ).symm.trans (Register.splitAdd m s)
  have he1 (x : Register (m+s)) : (e x).1 = x ∘ f := by
    funext i
    exact congrArg x (hσ i)
  have he2 (x : Register (m+s)) (j : Fin s) : (e x).2 j = x (σ (j.natAdd m)) := rfl
  refine ⟨e, he1, ?_, ?_⟩
  · intro x y
    constructor
    · intro h q
      obtain ⟨z, rfl⟩ := σ.surjective q
      revert z
      intro z
      refine Fin.addCases ?_ ?_ z
      · intro i hi
        exact False.elim (hi i (hσ i).symm)
      · intro j _
        exact congrFun h j
    · intro h
      funext j
      apply h
      intro i hi
      have hij : i.castAdd s = j.natAdd m := σ.injective ((hσ i).trans hi)
      have hv := congrArg Fin.val hij
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
  · intro c
    have hf : (Fin.castAddEmb s).trans σ.toEmbedding = f := by
      apply Function.Embedding.ext
      exact hσ
    rw [← hf, ← NativeCircuit.map_comp, NativeCircuit.matrix_map_relabel,
      NativeCircuit.matrix_map_left, Matrix.unitaryTransport_trans]

private theorem exists_map_coordinates {m n : Nat} (f : Fin m ↪ Fin n) :
    ∃ (s : Nat) (e : Register n ≃ Register m × Register s),
      (∀ x, (e x).1 = x ∘ f) ∧
      (∀ x y, (e x).2 = (e y).2 ↔
        ∀ q, (∀ i, f i ≠ q) → x q = y q) ∧
      ∀ c : NativeCircuit m, (c.map f).matrix =
        Matrix.unitaryTransport e (Matrix.unitaryTensor c.matrix 1) := by
  have hmn : m ≤ n := by
    simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨e, ha, hs, hM⟩ := exists_map_coordinates_add f
  exact ⟨s, e, ha, hs, hM⟩

/-- Mapping actual operands into any subregister leaves every other coordinate untouched. -/
theorem NativeCircuit.matrix_map_apply {m n : Nat} (f : Fin m ↪ Fin n)
    (c : NativeCircuit m) (x y : Register n) :
    (c.map f).matrix.val x y = c.matrix.val (x ∘ f) (y ∘ f) *
      if (∀ q, (∀ i, f i ≠ q) → x q = y q) then 1 else 0 := by
  classical
  obtain ⟨s, e, ha, hs, hM⟩ := exists_map_coordinates f
  rw [hM, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply]
  change c.matrix.val (e x).1 (e y).1 *
    (if (e x).2 = (e y).2 then 1 else 0) = _
  simp only [ha, hs]

/-- The mapped circuit acts on its own factor of an independent product state.
The second factor may depend arbitrarily on all spectator coordinates. -/
theorem NativeCircuit.mulVec_map_product {m n : Nat} (f : Fin m ↪ Fin n)
    (c : NativeCircuit m) (ψ : Register m → ℂ) (χ : Register n → ℂ)
    (hχ : ∀ x y, (∀ q, (∀ i, f i ≠ q) → x q = y q) → χ x = χ y)
    (x : Register n) :
    (c.map f).matrix.val.mulVec (fun y => ψ (y ∘ f) * χ y) x =
      c.matrix.val.mulVec ψ (x ∘ f) * χ x := by
  classical
  obtain ⟨s, e, ha, hs, hM⟩ := exists_map_coordinates f
  rw [hM]
  change (∑ y, c.matrix.val (e x).1 (e y).1 *
    (if (e x).2 = (e y).2 then 1 else 0) * (ψ (y ∘ f) * χ y)) = _
  rw [ha]
  calc
    _ = ∑ p : Register m × Register s,
        c.matrix.val (x ∘ f) p.1 * (if (e x).2 = p.2 then 1 else 0) *
          (ψ p.1 * χ (e.symm p)) := by
      apply Fintype.sum_equiv e
      intro y
      simp only [Equiv.symm_apply_apply, ha]
    _ = ∑ a : Register m,
        c.matrix.val (x ∘ f) a * ψ a * χ (e.symm (a, (e x).2)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_assoc]
    _ = (∑ a, c.matrix.val (x ∘ f) a * ψ a) * χ x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      have hspec : χ (e.symm (a, (e x).2)) = χ x := by
        apply hχ
        apply (hs _ _).mp
        simp
      rw [hspec]
    _ = c.matrix.val.mulVec ψ (x ∘ f) * χ x := rfl

private theorem split_product {m n : Nat} (f : Fin m ↪ Fin n)
    (v : Fin n → Bool → ℂ) (x : Register n) :
    (∏ q : Fin n, v q (x q)) =
      (∏ i : Fin m, v (f i) (x (f i))) *
        ∏ q : {q : Fin n // q ∉ Set.range f}, v q (x q) := by
  classical
  have ha : (∏ i : Fin m, v (f i) (x (f i))) =
      ∏ q : {q : Fin n // q ∈ Set.range f}, v q (x q) := by
    exact Fintype.prod_equiv (Equiv.ofInjective f f.injective) _ _ (fun _ => rfl)
  rw [ha]
  convert (Fintype.prod_subtype_mul_prod_subtype (fun q => q ∈ Set.range f)
    (fun q => v q (x q))).symm using 1
  congr 1
  apply Finset.prod_congr
  · ext q
    simp
  · intro q _
    rfl

/-- An arbitrary physical placement applies the circuit to precisely its local
product factors, preserving the complementary product without any permutation
or additional phase. -/
theorem NativeCircuit.mulVec_map_pi {m n : Nat} (f : Fin m ↪ Fin n)
    (c : NativeCircuit m) (v : Fin n → Bool → ℂ) (x : Register n) :
    (c.map f).matrix.val.mulVec (fun y => ∏ q : Fin n, v q (y q)) x =
      c.matrix.val.mulVec (fun a => ∏ i : Fin m, v (f i) (a i)) (x ∘ f) *
        ∏ q : {q : Fin n // q ∉ Set.range f}, v q (x q) := by
  classical
  simp_rw [split_product f v]
  apply NativeCircuit.mulVec_map_product f c
    (fun a => ∏ i : Fin m, v (f i) (a i))
    (fun y => ∏ q : {q : Fin n // q ∉ Set.range f}, v q (y q))
  intro a b hab
  apply Finset.prod_congr rfl
  intro q _
  congr 1
  apply hab q
  intro i hi
  exact q.property ⟨i, hi⟩

end SQIR
