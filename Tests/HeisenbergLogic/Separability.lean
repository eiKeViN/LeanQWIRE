/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Separability.Product
public meta import HeisenbergLogic.Stabilizer.Binary

/-! # Pure-product characterization of complete separated stabilizer constraints -/

@[expose] public section

namespace HeisenbergLogicTests.Separability

open HeisenbergLogic HeisenbergLogic.Stabilizer HeisenbergLogic.Separability

/-- The two actual wires, each regarded as a one-qubit block. -/
abbrev twoSingles : WirePartition 2 where
  blocks := 2
  width := fun _ => 1
  wires :=
    { toFun := fun q => ⟨q, 0⟩
      invFun := fun q => q.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, q⟩
        have hq : q = 0 := Subsingleton.elim _ _
        cases hq
        rfl }

def localZ (i : Fin twoSingles.blocks) : List (PhasedPauli (twoSingles.width i)) :=
  [PhasedPauli.atom 0 .z]

/-- The actual separated Z constraints characterize products of local fixed vectors.
All rank, commutation and scalar-sign premises are discharged for this closed family. -/
theorem two_local_z_product_iff (ψ : SQIR.Register 2 → ℂ) :
    (Predicate.sep (specification twoSingles localZ)).Holds ψ ↔
      ∃ vectors : (i : Fin twoSingles.blocks) → SQIR.Register (twoSingles.width i) → ℂ,
        (∀ i, vectors i ∈ fixedSpace (localZ i)) ∧ ψ = twoSingles.productVector vectors := by
  apply predicate_sep_iff_of_checks twoSingles localZ
  · intro i
    change Binary.checkIndependent ([PhasedPauli.atom (0 : Fin 1) .z] : List (PhasedPauli 1)).get = true
    decide +kernel
  · intro i
    change Binary.checkCommuting ([PhasedPauli.atom (0 : Fin 1) .z] : List (PhasedPauli 1)).get = true
    decide +kernel
  · intro i r hr
    simp only [localZ, List.mem_singleton] at hr
    subst r
    simp [RealPhase, PhasedPauli.atom]
  · intro i
    rfl

/-- One-dimensional local spaces are substantive: an unconstrained one-qubit block has
dimension two, so it does not satisfy the factorization theorem's premise. -/
theorem unconstrained_local_dimension :
    Module.finrank ℂ (fixedSpace ([] : List (PhasedPauli 1))) = 2 := by
  apply finrank_fixedSpace_of_checks [] (by decide +kernel) (by decide +kernel)
  · simp
  · decide

/-- The zero vector remains covered by the product construction. -/
theorem zero_product : twoSingles.productVector (fun _ _ => (0 : ℂ)) = 0 := by
  funext x
  simp [WirePartition.productVector, twoSingles]

/-- Bell entanglement witnesses why unconstrained blocks cannot receive the same guarantee. -/
theorem bell_not_product :
    ¬ ∃ vectors : (i : Fin twoSingles.blocks) → SQIR.Register (twoSingles.width i) → ℂ,
      (fun x : SQIR.Register 2 => if x 0 = x 1 then (1 : ℂ) else 0) =
        twoSingles.productVector vectors := by
  rintro ⟨vectors, he⟩
  let z : SQIR.Register 1 := fun _ => false
  let o : SQIR.Register 1 := fun _ => true
  have h00 := congrFun he (![false, false] : SQIR.Register 2)
  have h01 := congrFun he (![false, true] : SQIR.Register 2)
  have h11 := congrFun he (![true, true] : SQIR.Register 2)
  have a : (1 : ℂ) = vectors 0 z * vectors 1 z := by
    simpa [WirePartition.productVector, twoSingles, WirePartition.registerEquiv,
      Fin.prod_univ_two, z] using h00
  have b : (0 : ℂ) = vectors 0 z * vectors 1 o := by
    simpa [WirePartition.productVector, twoSingles, WirePartition.registerEquiv,
      Fin.prod_univ_two, z, o] using h01
  have c : (1 : ℂ) = vectors 0 o * vectors 1 o := by
    simpa [WirePartition.productVector, twoSingles, WirePartition.registerEquiv,
      Fin.prod_univ_two, o] using h11
  have hn : vectors 0 z ≠ 0 := by
    intro hz
    simp [hz] at a
  have ho : vectors 1 o = 0 := (mul_eq_zero.mp b.symm).resolve_left hn
  simp [ho] at c

end HeisenbergLogicTests.Separability
