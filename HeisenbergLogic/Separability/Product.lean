/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.Product
public import HeisenbergLogic.Predicate.Basic
public import HeisenbergLogic.Stabilizer.Dimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Product vectors from one-dimensional local fixed spaces

Normalized nonzero local generators determine every coordinate slice. Replacing the finite
coordinates successively gives the complete product-vector factorization, including zero.
-/

@[expose] public section

namespace HeisenbergLogic.Separability

open Stabilizer

/-- Coordinatewise replacement by the selected reference coordinates. -/
def replaceCoordinates {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (s : Finset ι) (base x : (i : ι) → E i) : (i : ι) → E i :=
  fun i => if i ∈ s then base i else x i

/-- A finite array whose every coordinate slice is a fixed normalized local vector factors.
The scalar coefficient is its value at the reference tuple. -/
theorem factor_of_slices {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    (base : (i : ι) → E i) (u : (i : ι) → E i → ℂ) (f : ((i : ι) → E i) → ℂ)
    (hf : ∀ i x, f x = u i (x i) * f (Function.update x i (base i)))
    (x : (i : ι) → E i) : f x = (∏ i, u i (x i)) * f base := by
  have aux : ∀ s : Finset ι,
      f x = (∏ i ∈ s, u i (x i)) * f (replaceCoordinates s base x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have he : replaceCoordinates (∅ : Finset ι) base x = x := by
        funext i
        simp [replaceCoordinates]
      simp [he]
    | @insert i s hi ih =>
      rw [ih, hf i (replaceCoordinates s base x)]
      have hui : replaceCoordinates s base x i = x i := by simp [replaceCoordinates, hi]
      have hup : Function.update (replaceCoordinates s base x) i (base i) =
          replaceCoordinates (insert i s) base x := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [replaceCoordinates]
        · simp [replaceCoordinates, hji]
      rw [hui, hup, Finset.prod_insert hi]
      ring
  have hu : replaceCoordinates (Finset.univ : Finset ι) base x = base := by
    funext i
    simp [replaceCoordinates]
  simpa only [hu] using aux Finset.univ

/-- A one-dimensional function subspace has a generator normalized at some coordinate. -/
theorem exists_normalized_generator {E : Type*} (S : Submodule ℂ (E → ℂ))
    (hd : Module.finrank ℂ S = 1) :
    ∃ base : E, ∃ u : E → ℂ, u ∈ S ∧ u base = 1 ∧
      ∀ g ∈ S, ∀ x, g x = u x * g base := by
  have hn : S ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hd
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).mp hn
  obtain ⟨base, hb⟩ : ∃ base, v base ≠ 0 := by
    by_contra h
    apply hv0
    funext x
    simpa using not_exists.mp h x
  let u : E → ℂ := (v base)⁻¹ • v
  have hu : u ∈ S := S.smul_mem _ hv
  have hub : u base = 1 := by simp [u, hb]
  refine ⟨base, u, hu, hub, ?_⟩
  intro g hg x
  have hu0 : (⟨u, hu⟩ : S) ≠ 0 := by
    intro hz
    have := congrArg (fun z : S => (z : E → ℂ) base) hz
    simp [hub] at this
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hd hu0 (⟨g, hg⟩ : S)
  have hx := congrArg (fun z : S => (z : E → ℂ) x) ha
  have hbase := congrArg (fun z : S => (z : E → ℂ) base) ha
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hub, mul_one] at hx hbase
  rw [← hx, ← hbase]
  exact mul_comm _ _

/-- One-dimensional coordinate-slice spaces force a pure product of local members.
At least one coordinate is required to absorb the overall scalar, including scalar zero. -/
theorem exists_product_of_one_dimensional_slices {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {E : ι → Type*}
    (spaces : (i : ι) → Submodule ℂ (E i → ℂ))
    (hd : ∀ i, Module.finrank ℂ (spaces i) = 1)
    (f : ((i : ι) → E i) → ℂ)
    (hslice : ∀ i x, (fun a => f (Function.update x i a)) ∈ spaces i) :
    ∃ u : (i : ι) → E i → ℂ,
      (∀ i, u i ∈ spaces i) ∧ f = fun x => ∏ i, u i (x i) := by
  classical
  choose base u hu hub hgen using fun i => exists_normalized_generator (spaces i) (hd i)
  have hf : ∀ i x, f x = u i (x i) * f (Function.update x i (base i)) := by
    intro i x
    have hh := hgen i (fun a => f (Function.update x i a)) (hslice i x) (x i)
    simpa only [Function.update_eq_self] using hh
  let c := f base
  let k : ι := Classical.choice inferInstance
  let v : (i : ι) → E i → ℂ := fun i => (if i = k then c else 1) • u i
  refine ⟨v, fun i => (spaces i).smul_mem _ (hu i), ?_⟩
  funext x
  rw [factor_of_slices base u f hf x]
  have hv : (∏ i, v i (x i)) = c * (∏ i, u i (x i)) := by
    simp only [v, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' _ k (fun _ => c)]
    simp
  rw [hv]
  exact mul_comm _ _

/-- A phase-aware stabilizer family in each actual partition block. -/
noncomputable def specification {n : Nat} (p : WirePartition n)
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i))) : SepSpec n :=
  ⟨p, fun i => (rows i).map PhasedPauli.matrix⟩

/-- Every slice of a globally constrained vector belongs to the corresponding local space. -/
theorem slice_mem_fixedSpace {n : Nat} (p : WirePartition n)
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (ψ : SQIR.Register n → ℂ) (hψ : SatisfiesAll (specification p rows).operators ψ)
    (i : Fin p.blocks) (x : (j : Fin p.blocks) → SQIR.Register (p.width j)) :
    (fun a => ψ (p.registerEquiv.symm (Function.update x i a))) ∈ fixedSpace (rows i) := by
  intro r hr
  have hlocal := (SepSpec.satisfiesAll_operators (specification p rows) ψ).mp hψ i
    r.matrix (List.mem_map.mpr ⟨r, hr, rfl⟩)
  funext a
  have he := congrFun hlocal (p.registerEquiv.symm (Function.update x i a))
  change (p.blockOperator i r.matrix).mulVec ψ
    (p.registerEquiv.symm (Function.update x i a)) = _ at he
  rw [WirePartition.blockOperator_mulVec] at he
  have hfirst : (p.splitBlock i (p.registerEquiv.symm (Function.update x i a))).1 = a := by
    change ((Equiv.piSplitAt i (fun j => SQIR.Register (p.width j)))
      (p.registerEquiv (p.registerEquiv.symm (Function.update x i a)))).1 = a
    simp [Equiv.piSplitAt]
  simpa only [WirePartition.splitBlock_symm_update, Equiv.apply_symm_apply,
    Function.update_idem, hfirst] using he

/-- Sufficiently constrained blocks force an actual product vector, after the recorded wire
permutation. The scalar, including zero, is absorbed into one local factor. -/
theorem exists_productVector_of_finrank_one {n : Nat} (p : WirePartition n)
    [Nonempty (Fin p.blocks)]
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (hd : ∀ i, Module.finrank ℂ (fixedSpace (rows i)) = 1)
    (ψ : SQIR.Register n → ℂ) (hψ : SatisfiesAll (specification p rows).operators ψ) :
    ∃ vectors : (i : Fin p.blocks) → SQIR.Register (p.width i) → ℂ,
      (∀ i, vectors i ∈ fixedSpace (rows i)) ∧ ψ = p.productVector vectors := by
  obtain ⟨vectors, hmem, heq⟩ := exists_product_of_one_dimensional_slices
    (fun i => fixedSpace (rows i)) hd (fun x => ψ (p.registerEquiv.symm x))
    (slice_mem_fixedSpace p rows ψ hψ)
  refine ⟨vectors, hmem, ?_⟩
  funext x
  have hx := congrFun heq (p.registerEquiv x)
  simpa only [Equiv.symm_apply_apply, WirePartition.productVector] using hx

/-- Full independent commuting real-sign stabilizers in every block provide the source
separability guarantee, with no assumed dimension or factorization premise. -/
theorem exists_productVector {n : Nat} (p : WirePartition n)
    [Nonempty (Fin p.blocks)]
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (hind : ∀ i, LinearIndependent (ZMod 2)
      (fun j : Fin (rows i).length => ((rows i).get j).binary))
    (hphase : ∀ i r, r ∈ rows i → RealPhase r)
    (hcomm : ∀ i r, r ∈ rows i → ∀ s, s ∈ rows i → Commute r.matrix s.matrix)
    (hfull : ∀ i, (rows i).length = p.width i)
    (ψ : SQIR.Register n → ℂ) (hψ : SatisfiesAll (specification p rows).operators ψ) :
    ∃ vectors : (i : Fin p.blocks) → SQIR.Register (p.width i) → ℂ,
      (∀ i, vectors i ∈ fixedSpace (rows i)) ∧ ψ = p.productVector vectors :=
  exists_productVector_of_finrank_one p rows
    (fun i => finrank_fixedSpace_eq_one (rows i) (hind i) (hphase i) (hcomm i) (hfull i)) ψ hψ

/-- Local fixed vectors always give a globally satisfying product vector. -/
theorem productVector_satisfies {n : Nat} (p : WirePartition n)
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (vectors : (i : Fin p.blocks) → SQIR.Register (p.width i) → ℂ)
    (hv : ∀ i, vectors i ∈ fixedSpace (rows i)) :
    SatisfiesAll (specification p rows).operators (p.productVector vectors) := by
  apply (SepSpec.satisfiesAll_operators _ _).mpr
  intro i A hA
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
  exact p.satisfies_blockOperator_productVector i r.matrix vectors (hv i r hr)

/-- The actual separated predicate is equivalent to a pure product of local fixed vectors,
under the source's full-independent commuting real-sign stabilizer premises. -/
theorem predicate_sep_iff {n : Nat} (p : WirePartition n)
    [Nonempty (Fin p.blocks)]
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (hind : ∀ i, LinearIndependent (ZMod 2)
      (fun j : Fin (rows i).length => ((rows i).get j).binary))
    (hphase : ∀ i r, r ∈ rows i → RealPhase r)
    (hcomm : ∀ i r, r ∈ rows i → ∀ s, s ∈ rows i → Commute r.matrix s.matrix)
    (hfull : ∀ i, (rows i).length = p.width i) (ψ : SQIR.Register n → ℂ) :
    (Predicate.sep (specification p rows)).Holds ψ ↔
      ∃ vectors : (i : Fin p.blocks) → SQIR.Register (p.width i) → ℂ,
        (∀ i, vectors i ∈ fixedSpace (rows i)) ∧ ψ = p.productVector vectors := by
  constructor
  · exact exists_productVector p rows hind hphase hcomm hfull ψ
  · rintro ⟨vectors, hv, rfl⟩
    exact productVector_satisfies p rows vectors hv

/-- Finite binary certificates discharge the independence and commutation premises. -/
theorem predicate_sep_iff_of_checks {n : Nat} (p : WirePartition n)
    [Nonempty (Fin p.blocks)]
    (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (hind : ∀ i, Binary.checkIndependent (rows i).get = true)
    (hcomm : ∀ i, Binary.checkCommuting (rows i).get = true)
    (hphase : ∀ i r, r ∈ rows i → RealPhase r)
    (hfull : ∀ i, (rows i).length = p.width i) (ψ : SQIR.Register n → ℂ) :
    (Predicate.sep (specification p rows)).Holds ψ ↔
      ∃ vectors : (i : Fin p.blocks) → SQIR.Register (p.width i) → ℂ,
        (∀ i, vectors i ∈ fixedSpace (rows i)) ∧ ψ = p.productVector vectors := by
  apply predicate_sep_iff p rows
    (fun i => (Binary.checkIndependent_eq_true _).mp (hind i)) hphase
  · intro i r hr s hs
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    obtain ⟨k, rfl⟩ := List.get_of_mem hs
    exact Binary.checkCommuting_sound _ (hcomm i) j k
  · exact hfull

end HeisenbergLogic.Separability
