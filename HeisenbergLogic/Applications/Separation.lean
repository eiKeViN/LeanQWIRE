/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Basic
public import HeisenbergLogic.Separability.Product

/-! # The source four-wire and seven-wire separation applications

The H;S;H circuit retains the source's negative output rows. Its separated postconditions
use actual padded local matrices, and full independent local families force pure products.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.Separation

open Stabilizer Automation

/-- A local Pauli placed through the actual partition is the corresponding global atom. -/
theorem blockOperator_atom {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (q : Fin (p.width i)) (a : Pauli) :
    p.blockOperator i (Pauli.at q a).val =
      (Pauli.at (p.wires.symm ⟨i, q⟩) a).val := by
  ext x y
  rw [WirePartition.blockOperator_apply]
  simp only [Pauli.at, Matrix.unitaryAt_apply, WirePartition.registerEquiv_apply]
  have he :
      ((fun j : {j : Fin (p.width i) // j ≠ q} => x (p.wires.symm ⟨i, j⟩)) =
        (fun j : {j : Fin (p.width i) // j ≠ q} => y (p.wires.symm ⟨i, j⟩))) ∧
      ((fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv x j) =
        (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv y j)) ↔
      ((fun j : {j : Fin n // j ≠ p.wires.symm ⟨i, q⟩} => x j) =
        (fun j : {j : Fin n // j ≠ p.wires.symm ⟨i, q⟩} => y j)) := by
    constructor
    · rintro ⟨hl, hr⟩
      funext j
      obtain ⟨k, r, hkr⟩ : ∃ k r, p.wires j = ⟨k, r⟩ := ⟨_, _, rfl⟩
      have hj : j.val = p.wires.symm ⟨k, r⟩ := by rw [← hkr, Equiv.symm_apply_apply]
      by_cases hk : k = i
      · subst k
        have hq : r ≠ q := by intro h; subst r; exact j.property hj
        simpa only [hj] using congrFun hl ⟨r, hq⟩
      · simpa only [WirePartition.registerEquiv_apply, hj] using congrFun (congrFun hr ⟨k, hk⟩) r
    · intro h
      constructor
      · funext r
        exact congrFun h ⟨p.wires.symm ⟨i, r⟩, by
          intro heq
          have := p.wires.symm.injective heq
          exact r.property (Fin.ext (congrArg (fun s => s.2.val) this))⟩
      · funext k r
        exact congrFun h ⟨p.wires.symm ⟨k, r⟩, by
          intro heq
          exact k.property (congrArg Sigma.fst (p.wires.symm.injective heq))⟩
  by_cases hl : (fun j : {j : Fin (p.width i) // j ≠ q} => x (p.wires.symm ⟨i, j⟩)) =
      (fun j : {j : Fin (p.width i) // j ≠ q} => y (p.wires.symm ⟨i, j⟩)) <;>
    by_cases hr : (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv x j) =
      (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv y j) <;>
    simp [hl, hr, ← he]

/-- Lift a local row by actual coordinate insertion, retaining its entire scalar phase. -/
def liftRow {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (r : PhasedPauli (p.width i)) : PhasedPauli n :=
  Clifford.shift r.phase (Binary.productRows (List.ofFn fun q =>
    PhasedPauli.atom (p.wires.symm ⟨i, q⟩) (r.word q)))

theorem liftRow_matrix {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (r : PhasedPauli (p.width i)) :
    (liftRow p i r).matrix = p.blockOperator i r.matrix := by
  rw [liftRow, Clifford.matrix_shift]
  change _ = p.blockOperator i ((Complex.I ^ r.phase.val) • r.word.matrix)
  rw [WirePartition.blockOperator_smul]
  congr 1
  rw [Binary.matrix_productRows]
  have hm : ∀ rs : List (Operator (p.width i)),
      p.blockOperator i rs.prod = (rs.map (p.blockOperator i)).prod := by
    intro rs
    induction rs with
    | nil => simp
    | cons A As ih => simp only [List.prod_cons, List.map_cons, WirePartition.blockOperator_mul, ih]
  have hw : r.word.matrix = (List.ofFn (fun q => (Pauli.at q (r.word q)).val)).prod := by
    change (Matrix.unitaryGroup (SQIR.Register (p.width i)) ℂ).subtype
      (List.ofFn (fun q => Pauli.at q (r.word q))).prod = _
    rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def, Submonoid.subtype_apply]
  rw [hw, hm]
  simp only [List.map_ofFn, Function.comp_def, blockOperator_atom, PhasedPauli.matrix_atom]

/-- The shared source H;S;H circuit at wire zero. -/
def circuit (n : Nat) [NeZero n] : SQIR.Circuit n := [.h 0, SQIR.Gate.S 0, .h 0]

/-- Source partition [[0,2],[1,3]], retaining the noncontiguous wire order. -/
abbrev fourPartition : WirePartition 4 where
  blocks := 2
  width := fun _ => 2
  wires :=
    { toFun := fun q => ⟨⟨q.val % 2, by omega⟩, ⟨q.val / 2, by omega⟩⟩
      invFun := fun ⟨i, q⟩ => ⟨2 * q.val + i.val, by omega⟩
      left_inv := by intro q; apply Fin.ext; dsimp; omega
      right_inv := by rintro ⟨i, q⟩; fin_cases i <;> fin_cases q <;> rfl }

/-- Exact four-wire source input constraints. -/
def fourInitial : List (PhasedPauli 4) := [
  ⟨0, ![.y,.i,.z,.i]⟩, ⟨0, ![.i,.y,.i,.z]⟩,
  ⟨0, ![.z,.i,.x,.i]⟩, ⟨0, ![.i,.z,.i,.y]⟩]

/-- Exact source output, including the negative YIXI row. -/
def fourOutput : List (PhasedPauli 4) := [
  ⟨0, ![.z,.i,.z,.i]⟩, ⟨0, ![.i,.y,.i,.z]⟩,
  ⟨2, ![.y,.i,.x,.i]⟩, ⟨0, ![.i,.z,.i,.y]⟩]

/-- The source's separated rows ZZ,-YX and YZ,ZY. -/
def fourLocal (i : Fin fourPartition.blocks) : List (PhasedPauli (fourPartition.width i)) :=
  if i = 0 then [⟨0, ![.z,.z]⟩, ⟨2, ![.y,.x]⟩]
  else [⟨0, ![.y,.z]⟩, ⟨0, ![.z,.y]⟩]

/-- Source partition [[0,1],[2,3,4],[5,6]]. -/
abbrev sevenPartition : WirePartition 7 where
  blocks := 3
  width := fun i => if i = 1 then 3 else 2
  wires :=
    { toFun := fun q => (![⟨0,0⟩, ⟨0,1⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,1⟩] :
          Fin 7 → (i : Fin 3) × Fin (if i = 1 then 3 else 2)) q
      invFun := fun ⟨i,q⟩ => ⟨if i = 0 then q.val else if i = 1 then 2 + q.val else 5 + q.val, by
        fin_cases i <;> simp_all <;> omega⟩
      left_inv := by intro q; fin_cases q <;> rfl
      right_inv := by rintro ⟨i,q⟩; fin_cases i <;> fin_cases q <;> rfl }

/-- The seven source rows before H;S;H. -/
def sevenInitial : List (PhasedPauli 7) := [
  ⟨0, ![.i,.i,.i,.i,.i,.y,.z]⟩, ⟨0, ![.i,.i,.i,.i,.i,.z,.x]⟩,
  ⟨0, ![.i,.i,.z,.x,.z,.i,.i]⟩, ⟨0, ![.i,.i,.z,.z,.y,.i,.i]⟩,
  ⟨0, ![.i,.i,.x,.x,.y,.i,.i]⟩, ⟨0, ![.x,.y,.i,.i,.i,.i,.i]⟩,
  ⟨0, ![.z,.x,.i,.i,.i,.i,.i]⟩]

/-- H;S;H changes only the final source row, to negative YXIIIII. -/
def sevenOutput : List (PhasedPauli 7) := [
  ⟨0, ![.i,.i,.i,.i,.i,.y,.z]⟩, ⟨0, ![.i,.i,.i,.i,.i,.z,.x]⟩,
  ⟨0, ![.i,.i,.z,.x,.z,.i,.i]⟩, ⟨0, ![.i,.i,.z,.z,.y,.i,.i]⟩,
  ⟨0, ![.i,.i,.x,.x,.y,.i,.i]⟩, ⟨0, ![.x,.y,.i,.i,.i,.i,.i]⟩,
  ⟨2, ![.y,.x,.i,.i,.i,.i,.i]⟩]

/-- Exact local source rows, with block widths two, three and two. -/
def sevenLocal : (i : Fin sevenPartition.blocks) → List (PhasedPauli (sevenPartition.width i))
  | 0 => [⟨0, ![.x,.y]⟩, ⟨2, ![.y,.x]⟩]
  | 1 => [⟨0, ![.z,.x,.z]⟩, ⟨0, ![.z,.z,.y]⟩, ⟨0, ![.x,.x,.y]⟩]
  | 2 => [⟨0, ![.y,.z]⟩, ⟨0, ![.z,.x]⟩]

/-- Exact finite row codes certify actual whole-circuit propagation. -/
theorem four_computed : Clifford.forwardRows (circuit 4) fourInitial = some fourOutput := by
  apply optionRows_eq_of_codes
  decide +kernel

theorem seven_computed : Clifford.forwardRows (circuit 7) sevenInitial = some sevenOutput := by
  apply optionRows_eq_of_codes
  decide +kernel

attribute [local instance] Automation.rowDecidableEq

/-- Each actual padded four-wire block row is a displayed source output constraint. -/
theorem four_lift_mem (i : Fin fourPartition.blocks)
    (r : PhasedPauli (fourPartition.width i)) (hr : r ∈ fourLocal i) :
    liftRow fourPartition i r ∈ fourOutput := by
  fin_cases i <;> simp [fourLocal] at hr
  all_goals rcases hr with rfl | rfl <;> decide +kernel

/-- The seven-wire block rows retain the exact source signs and supports. -/
theorem seven_lift_mem (i : Fin sevenPartition.blocks)
    (r : PhasedPauli (sevenPartition.width i)) (hr : r ∈ sevenLocal i) :
    liftRow sevenPartition i r ∈ sevenOutput := by
  fin_cases i <;> simp [sevenLocal] at hr
  all_goals rcases hr with rfl | rfl | rfl <;> decide +kernel

/-- Actual row propagation and a padded-row membership bridge prove a separated predicate. -/
theorem triple_sep_of_lift_mem {n : Nat} {c : SQIR.Circuit n}
    {initial output : List (PhasedPauli n)}
    (p : WirePartition n) (rows : (i : Fin p.blocks) → List (PhasedPauli (p.width i)))
    (hc : Clifford.forwardRows c initial = some output)
    (hrows : ∀ i r, r ∈ rows i → liftRow p i r ∈ output) :
    Predicate.Triple c (.cap (initial.map PhasedPauli.matrix))
      (.sep (Separability.specification p rows)) := by
  intro ψ hψ
  apply (SepSpec.satisfiesAll_operators _ _).mpr
  change ∀ i : Fin p.blocks, ∀ A ∈ (rows i).map PhasedPauli.matrix,
    Satisfies (p.blockOperator i A) (c.matrix.val.mulVec ψ)
  intro i A hA
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
  rw [← liftRow_matrix]
  exact Clifford.forwardRows_sound hc ψ hψ _
    (List.mem_map.mpr ⟨liftRow p i r, hrows i r hr, rfl⟩)

/-- The first source separated Hoare postcondition, for its actual H;S;H circuit. -/
theorem four_triple :
    Predicate.Triple (circuit 4) (.cap (fourInitial.map PhasedPauli.matrix))
      (.sep (Separability.specification fourPartition fourLocal)) :=
  triple_sep_of_lift_mem fourPartition fourLocal four_computed four_lift_mem

/-- The second source separated Hoare postcondition, with its 2/3/2 wire partition. -/
theorem seven_triple :
    Predicate.Triple (circuit 7) (.cap (sevenInitial.map PhasedPauli.matrix))
      (.sep (Separability.specification sevenPartition sevenLocal)) :=
  triple_sep_of_lift_mem sevenPartition sevenLocal seven_computed seven_lift_mem

/-- Full independent local source constraints characterize actual four-wire product vectors. -/
theorem four_sep_iff (ψ : SQIR.Register 4 → ℂ) :
    (Predicate.sep (Separability.specification fourPartition fourLocal)).Holds ψ ↔
      ∃ vectors : (i : Fin fourPartition.blocks) → SQIR.Register (fourPartition.width i) → ℂ,
        (∀ i, vectors i ∈ fixedSpace (fourLocal i)) ∧ ψ = fourPartition.productVector vectors := by
  apply Separability.predicate_sep_iff_of_checks fourPartition fourLocal
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i r hr
    fin_cases i <;> simp [fourLocal] at hr
    all_goals rcases hr with rfl | rfl <;> simp [RealPhase]
  · intro i; fin_cases i <;> rfl

/-- The three full independent local source families give actual seven-wire products. -/
theorem seven_sep_iff (ψ : SQIR.Register 7 → ℂ) :
    (Predicate.sep (Separability.specification sevenPartition sevenLocal)).Holds ψ ↔
      ∃ vectors : (i : Fin sevenPartition.blocks) → SQIR.Register (sevenPartition.width i) → ℂ,
        (∀ i, vectors i ∈ fixedSpace (sevenLocal i)) ∧ ψ = sevenPartition.productVector vectors := by
  apply Separability.predicate_sep_iff_of_checks sevenPartition sevenLocal
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i r hr
    fin_cases i <;> simp [sevenLocal] at hr
    all_goals rcases hr with rfl | rfl | rfl <;> simp [RealPhase]
  · intro i; fin_cases i <;> rfl

/-- Every satisfying four-wire source input evolves to a pure product on [[0,2],[1,3]]. -/
theorem four_product (ψ : SQIR.Register 4 → ℂ)
    (hψ : SatisfiesAll (fourInitial.map PhasedPauli.matrix) ψ) :
    ∃ vectors : (i : Fin fourPartition.blocks) → SQIR.Register (fourPartition.width i) → ℂ,
      (∀ i, vectors i ∈ fixedSpace (fourLocal i)) ∧
      (circuit 4).matrix.val.mulVec ψ = fourPartition.productVector vectors :=
  (four_sep_iff _).mp (four_triple ψ hψ)

/-- Every satisfying seven-wire source input evolves to a pure product on widths 2/3/2. -/
theorem seven_product (ψ : SQIR.Register 7 → ℂ)
    (hψ : SatisfiesAll (sevenInitial.map PhasedPauli.matrix) ψ) :
    ∃ vectors : (i : Fin sevenPartition.blocks) → SQIR.Register (sevenPartition.width i) → ℂ,
      (∀ i, vectors i ∈ fixedSpace (sevenLocal i)) ∧
      (circuit 7).matrix.val.mulVec ψ = sevenPartition.productVector vectors :=
  (seven_sep_iff _).mp (seven_triple ψ hψ)

end HeisenbergLogic.Applications.Separation
