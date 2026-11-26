/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Separation

/-! # Source separation application regressions

The interfaces exercise the actual interleaved and mixed-width partitions, retain the source
negative signs, and supply both separated Hoare judgments and full product-vector conclusions.
-/

@[expose] public section

namespace HeisenbergLogicTests.Separation

open HeisenbergLogic HeisenbergLogic.Stabilizer HeisenbergLogic.Applications.Separation

/-- The source four-wire partition is interleaved, rather than two contiguous pairs. -/
theorem interleaved_wire_order :
    (List.ofFn fun q : Fin 4 => ((fourPartition.wires q).1.val,
      (fourPartition.wires q).2.val)) = [(0,0),(1,0),(0,1),(1,1)] := by decide +kernel

/-- The source seven-wire partition has exactly the recorded 2/3/2 local coordinates. -/
theorem mixed_width_wire_order :
    (List.ofFn fun q : Fin 7 => ((sevenPartition.wires q).1.val,
      (sevenPartition.wires q).2.val)) =
      [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(2,1)] := by decide +kernel

/-- The local negative sign survives actual padding onto nonadjacent coordinates. -/
theorem interleaved_negative_row :
    (liftRow fourPartition 0 (⟨2, ![.y,.x]⟩ : PhasedPauli 2)).code =
      (2, [.y,.i,.x,.i]) := by decide +kernel

/-- The seven-wire source's only changed row retains its negative sign and spectators. -/
theorem seven_negative_row :
    (liftRow sevenPartition 0 (⟨2, ![.y,.x]⟩ : PhasedPauli 2)).code =
      (2, [.y,.x,.i,.i,.i,.i,.i]) := by decide +kernel

theorem four_source_hoare :
    Predicate.Triple (circuit 4) (.cap (fourInitial.map PhasedPauli.matrix))
      (.sep (Separability.specification fourPartition fourLocal)) := four_triple

theorem seven_source_hoare :
    Predicate.Triple (circuit 7) (.cap (sevenInitial.map PhasedPauli.matrix))
      (.sep (Separability.specification sevenPartition sevenLocal)) := seven_triple

/-- No dimension or independence assumption remains for the concrete four-wire application. -/
theorem four_source_product (ψ : SQIR.Register 4 → ℂ)
    (hψ : SatisfiesAll (fourInitial.map PhasedPauli.matrix) ψ) :
    ∃ vectors : (i : Fin fourPartition.blocks) → SQIR.Register (fourPartition.width i) → ℂ,
      (∀ i, vectors i ∈ fixedSpace (fourLocal i)) ∧
      (circuit 4).matrix.val.mulVec ψ = fourPartition.productVector vectors := four_product ψ hψ

/-- The mixed-width source application similarly supplies three actual local factors. -/
theorem seven_source_product (ψ : SQIR.Register 7 → ℂ)
    (hψ : SatisfiesAll (sevenInitial.map PhasedPauli.matrix) ψ) :
    ∃ vectors : (i : Fin sevenPartition.blocks) → SQIR.Register (sevenPartition.width i) → ℂ,
      (∀ i, vectors i ∈ fixedSpace (sevenLocal i)) ∧
      (circuit 7).matrix.val.mulVec ψ = sevenPartition.productVector vectors := seven_product ψ hψ

end HeisenbergLogicTests.Separation
