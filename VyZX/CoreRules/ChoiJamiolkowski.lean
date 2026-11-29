/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Choi
public import VyZX.CoreData.Vectorization
public import VyZX.CoreRules.CapCupRules
public import VyZX.CoreData.Proportional

/-! # Exact Choi–Jamiołkowski process/state correspondence

The equations retain arbitrary complex amplitudes. They include rectangular maps,
zero maps and empty boundaries, and introduce neither conjugation nor normalization.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix

@[simp] theorem registerCast_inverse_apply {n m : Nat} (h : n = m) (x : Register m) :
    registerCast h.symm (registerCast h x) = x := by subst m; rfl

@[simp] theorem split_zero_add_cast (m : Nat) (y : Register m) :
    (Register.splitAdd 0 m (registerCast (Nat.zero_add m) y)).2 = y := by
  funext i
  simp only [splitAdd_snd_apply, registerCast_apply]
  congr 1
  apply Fin.ext
  simp

@[simp] theorem split_add_zero_first (n : Nat) (x : Register n) :
    (Register.splitAdd n 0 x).1 = x := by funext q; rfl

/-- Bending inputs gives precisely Mathlib's column-vectorization ordering. -/
theorem ZX.denote_procToState_apply {n m : Nat} (d : ZX n m)
    (y : Register (n + m)) (x : Register 0) :
    d.procToState.denote y x = d.denote (Register.splitAdd n m y).2
      (Register.splitAdd n m y).1 := by
  rw [procToState, denote_compose, Matrix.mul_apply,
    ← (Register.splitAdd n n).symm.sum_comp]
  simp only [Fintype.sum_prod_type, denote_stack, denote_wires, tensor_apply,
    denote_pairState_apply, Equiv.apply_symm_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite]

theorem ZX.denote_procToState {n m : Nat} (d : ZX n m) :
    d.procToState.denote = vectorize d.denote := by
  ext y x
  exact denote_procToState_apply d y x

/-- Unbending the first state block recovers the corresponding matrix entries exactly. -/
theorem ZX.denote_stateToProc_apply {n m : Nat} (s : ZX 0 (n + m))
    (y : Register m) (x : Register n) :
    s.stateToProc.denote y x = s.denote ((Register.splitAdd n m).symm (x, y)) (fun _ => false) := by
  rw [stateToProc, denote_cast, Matrix.submatrix_apply, denote_compose, Matrix.mul_apply]
  rw [← (registerCast (Nat.add_assoc n n m)).sum_comp]
  simp only [denote_stack, tensor_apply, denote_pairEffect_apply, denote_wires,
    denote_cast, Matrix.submatrix_apply, registerCast_inverse_apply, registerCast_rfl,
    Equiv.refl_apply, split_assoc_left, split_assoc_middle, split_assoc_right,
    split_zero_add_cast, Matrix.one_apply]
  rw [← (Register.splitAdd n (n + m)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  simp_rw [← (Register.splitAdd n m).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  have hx : (Register.splitAdd n 0 x).2 = (fun _ => false) := Subsingleton.elim _ _
  simp [ite_mul, mul_ite, hx]

theorem ZX.denote_stateToProc {n m : Nat} (s : ZX 0 (n + m)) :
    s.stateToProc.denote = unvectorize s.denote := by
  ext y x
  exact denote_stateToProc_apply s y x

/-- Every process is recovered after bending and unbending its input wires. -/
theorem ZX.stateToProc_procToState {n m : Nat} (d : ZX n m) :
    Exact d.procToState.stateToProc d := by
  change _ = _
  rw [denote_stateToProc, denote_procToState, unvectorize_vectorize]

/-- Every state is recovered after unbending and bending the chosen input block. -/
theorem ZX.procToState_stateToProc {n m : Nat} (s : ZX 0 (n + m)) :
    Exact s.stateToProc.procToState s := by
  change _ = _
  rw [denote_procToState, denote_stateToProc, vectorize_unvectorize]

theorem ZX.Exact.procToState {n m : Nat} {d e : ZX n m} (h : Exact d e) :
    Exact d.procToState e.procToState := by
  change _ = _
  rw [denote_procToState, denote_procToState, h]

theorem ZX.Exact.stateToProc {n m : Nat} {s t : ZX 0 (n + m)} (h : Exact s t) :
    Exact s.stateToProc t.stateToProc := by
  change _ = _
  rw [denote_stateToProc, denote_stateToProc, h]

theorem ZX.exact_procToState_iff {n m : Nat} (d e : ZX n m) :
    Exact d.procToState e.procToState ↔ Exact d e := by
  change _ = _ ↔ _ = _
  rw [denote_procToState, denote_procToState]
  exact (vectorize_injective n m).eq_iff

theorem ZX.exact_stateToProc_iff {n m : Nat} (s t : ZX 0 (n + m)) :
    Exact s.stateToProc t.stateToProc ↔ Exact s t := by
  change _ = _ ↔ _ = _
  rw [denote_stateToProc, denote_stateToProc]
  exact (unvectorize_injective n m).eq_iff

theorem ZX.ProportionalBy.procToState {n m : Nat} {c : ℂ} {d e : ZX n m}
    (h : ProportionalBy c d e) : ProportionalBy c d.procToState e.procToState := by
  refine ⟨?_, h.2⟩
  rw [denote_procToState, denote_procToState, h.1, vectorize_smul]

theorem ZX.ProportionalBy.stateToProc {n m : Nat} {c : ℂ} {s t : ZX 0 (n + m)}
    (h : ProportionalBy c s t) : ProportionalBy c s.stateToProc t.stateToProc := by
  refine ⟨?_, h.2⟩
  rw [denote_stateToProc, denote_stateToProc, h.1, unvectorize_smul]

theorem ZX.proportionalBy_procToState_iff {n m : Nat} (c : ℂ) (d e : ZX n m) :
    ProportionalBy c d.procToState e.procToState ↔ ProportionalBy c d e := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨?_, hc⟩
    rw [denote_procToState, denote_procToState, ← vectorize_smul] at h
    exact vectorize_injective n m h
  · exact ProportionalBy.procToState

theorem ZX.proportionalBy_stateToProc_iff {n m : Nat} (c : ℂ) (s t : ZX 0 (n + m)) :
    ProportionalBy c s.stateToProc t.stateToProc ↔ ProportionalBy c s t := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨?_, hc⟩
    rw [denote_stateToProc, denote_stateToProc, ← unvectorize_smul] at h
    exact unvectorize_injective n m h
  · exact ProportionalBy.stateToProc

theorem ZX.proportional_procToState_iff {n m : Nat} (d e : ZX n m) :
    Proportional d.procToState e.procToState ↔ Proportional d e := by
  simp only [Proportional, proportionalBy_procToState_iff]

theorem ZX.proportional_stateToProc_iff {n m : Nat} (s t : ZX 0 (n + m)) :
    Proportional s.stateToProc t.stateToProc ↔ Proportional s t := by
  simp only [Proportional, proportionalBy_stateToProc_iff]

/-- The process/state adjunction, with no invertibility or nonzero premise. -/
theorem ZX.stateToProc_exact_left {n m : Nat} (s : ZX 0 (n + m)) (d : ZX n m) :
    Exact s.stateToProc d ↔ Exact s d.procToState := by
  constructor
  · intro h
    exact (procToState_stateToProc s).symm.trans h.procToState
  · intro h
    exact h.stateToProc.trans (stateToProc_procToState d)

theorem ZX.stateToProc_exact_right {n m : Nat} (s : ZX 0 (n + m)) (d : ZX n m) :
    Exact d s.stateToProc ↔ Exact d.procToState s := by
  constructor
  · intro h
    exact h.procToState.trans (procToState_stateToProc s)
  · intro h
    exact (stateToProc_procToState d).symm.trans h.stateToProc

theorem ZX.procToState_exact_left {n m : Nat} (d : ZX n m) (s : ZX 0 (n + m)) :
    Exact d.procToState s ↔ Exact d s.stateToProc := (stateToProc_exact_right s d).symm

theorem ZX.procToState_exact_right {n m : Nat} (s : ZX 0 (n + m)) (d : ZX n m) :
    Exact s d.procToState ↔ Exact s.stateToProc d := (stateToProc_exact_left s d).symm

/-- The identity process bends to the same-order unnormalized compact pair. -/
theorem ZX.procToState_wires (n : Nat) : Exact (wires n).procToState (pairState n) := by
  change _ = _
  ext y x
  simp only [denote_procToState_apply, denote_wires, Matrix.one_apply,
    denote_pairState_apply]
  simp only [eq_comm]

/-- All-width yanking, including the vacuum register. -/
theorem ZX.stateToProc_pairState (n : Nat) : Exact (pairState n).stateToProc (wires n) := by
  exact ((procToState_wires n).symm.stateToProc).trans (stateToProc_procToState (wires n))

/-- The left compact kink as an explicit diagram. -/
def ZX.yankLeftN (n : Nat) : ZX n n := (pairState n).stateToProc

/-- Its right dual is again an explicit basic ZX diagram. -/
def ZX.yankRightN (n : Nat) : ZX n n := (yankLeftN n).transpose

theorem ZX.yankLeftN_exact (n : Nat) : Exact (yankLeftN n) (wires n) := stateToProc_pairState n

theorem ZX.yankRightN_exact (n : Nat) : Exact (yankRightN n) (wires n) := by
  change (yankLeftN n).transpose.denote = _
  rw [denote_transpose, yankLeftN_exact n, denote_wires, Matrix.transpose_one]

/-- Bending the opposite boundary yields the same state with the same output ordering. -/
theorem ZX.procToState_alt {n m : Nat} (d : ZX n m) :
    Exact d.procToState ((pairState m).compose (d.transpose.stack (wires m))) := by
  change _ = _
  ext y x
  rw [denote_procToState_apply, denote_compose, Matrix.mul_apply,
    ← (Register.splitAdd m m).symm.sum_comp]
  simp only [Fintype.sum_prod_type, denote_stack, tensor_apply, denote_pairState_apply,
    denote_wires, denote_transpose, Matrix.transpose_apply, Equiv.apply_symm_apply,
    Matrix.one_apply]
  simp [mul_ite]

/-- Matrix transpose exchanges the two state blocks, without conjugating any coefficient. -/
theorem ZX.procToState_transpose {n m : Nat} (d : ZX n m) :
    Exact d.transpose.procToState (d.procToState.compose (blockSwap n m)) := by
  change _ = _
  rw [denote_procToState, denote_transpose, denote_compose, denote_blockSwap,
    denote_procToState, wireEquivalenceMatrix_mul]
  ext y x
  simp only [vectorize_apply, Matrix.submatrix_apply, id_eq, splitAdd_pullback_flip,
    Matrix.transpose_apply]

theorem ZX.procToState_conjugate {n m : Nat} (d : ZX n m) :
    Exact d.conjugate.procToState d.procToState.conjugate := by
  change _ = _
  rw [denote_procToState, denote_conjugate, denote_conjugate,
    denote_procToState, vectorize_star]

theorem ZX.procToState_adjoint {n m : Nat} (d : ZX n m) :
    Exact d.adjoint.procToState (d.procToState.conjugate.compose (blockSwap n m)) := by
  exact (procToState_transpose d.conjugate).trans
    ((procToState_conjugate d).compose (Exact.refl (blockSwap n m)))

private theorem hadamards_vacuum : hadamards 0 = (1 : Operator 0 0) := by
  ext y x
  simp [hadamards, Matrix.one_apply, Subsingleton.elim x y]

theorem ZX.procToState_colorSwap {n m : Nat} (d : ZX n m) :
    Exact d.procToState.colorSwap d.colorSwap.procToState := by
  change _ = _
  rw [denote_colorSwap, denote_procToState, denote_procToState, denote_colorSwap,
    vectorize_hadamards, hadamards_vacuum, Matrix.mul_one]

theorem ZX.stateToProc_colorSwap {n m : Nat} (s : ZX 0 (n + m)) :
    Exact s.stateToProc.colorSwap s.colorSwap.stateToProc := by
  apply (exact_procToState_iff _ _).mp
  exact (procToState_colorSwap s.stateToProc).symm.trans
    (((procToState_stateToProc s).colorSwap).trans (procToState_stateToProc s.colorSwap).symm)

theorem ZX.procToState_effect {n : Nat} (d : ZX n 0) :
    Exact d.procToState d.transpose := by
  change _ = _
  ext y x
  rw [denote_procToState_apply, denote_transpose]
  simp only [Matrix.transpose_apply, split_add_zero_first]
  congr 1
  exact Subsingleton.elim _ _

/-- Bending the entire compact effect produces its unnormalized pair state. -/
theorem ZX.procToState_pairEffect (n : Nat) :
    Exact (pairEffect n).procToState (pairState n) := by
  simpa only [pairEffect, transpose_transpose] using procToState_effect (pairEffect n)

theorem ZX.procToState_state {m : Nat} (s : ZX 0 m) :
    Exact (s.procToState.cast rfl (Nat.zero_add m)) s := by
  change _ = _
  ext y x
  simp only [denote_cast, Matrix.submatrix_apply, denote_procToState_apply,
    registerCast_rfl, Equiv.refl_apply, split_zero_add_cast]
  congr 1
  exact Subsingleton.elim _ _

/-- Wrapping an input over the left side reflects exact process equality. -/
theorem ZX.exact_wrapOverLeft_iff {n m : Nat} (d e : ZX n m) :
    Exact ((pairState n).compose ((wires n).stack d))
      ((pairState n).compose ((wires n).stack e)) ↔ Exact d e :=
  exact_procToState_iff d e

/-- The alternative output ordering also reflects exact process equality. -/
theorem ZX.exact_wrapUnderLeft_iff {n m : Nat} (d e : ZX n m) :
    Exact ((pairState n).compose (d.stack (wires n)))
      ((pairState n).compose (e.stack (wires n))) ↔ Exact d e := by
  constructor
  · intro h
    have ht : Exact d.transpose.procToState e.transpose.procToState := by
      have hd : Exact d.transpose.procToState ((pairState n).compose (d.stack (wires n))) := by
        simpa only [transpose_transpose] using procToState_alt d.transpose
      have he : Exact e.transpose.procToState ((pairState n).compose (e.stack (wires n))) := by
        simpa only [transpose_transpose] using procToState_alt e.transpose
      exact hd.trans (h.trans he.symm)
    simpa only [transpose_transpose] using ((exact_procToState_iff _ _).mp ht).transpose
  · intro h
    exact (Exact.refl (pairState n)).compose (h.stack (Exact.refl (wires n)))

/-- Closing the right boundary over the diagram remains faithful on all rectangular maps. -/
theorem ZX.exact_wrapOverRight_iff {n m : Nat} (d e : ZX n m) :
    Exact (((wires m).stack d).compose (pairEffect m))
      (((wires m).stack e).compose (pairEffect m)) ↔ Exact d e := by
  constructor
  · intro h
    have ht : Exact d.transpose.procToState e.transpose.procToState := by
      simpa only [Exact, procToState, denote_transpose, denote_compose, denote_stack,
        denote_wires, tensor_transpose, Matrix.transpose_mul, Matrix.transpose_one,
        pairEffect, Matrix.transpose_transpose] using h.transpose
    simpa only [transpose_transpose] using ((exact_procToState_iff _ _).mp ht).transpose
  · intro h
    exact ((Exact.refl (wires m)).stack h).compose (Exact.refl (pairEffect m))

/-- Closing the right boundary under the diagram has the same exact reflection property. -/
theorem ZX.exact_wrapUnderRight_iff {n m : Nat} (d e : ZX n m) :
    Exact ((d.stack (wires m)).compose (pairEffect m))
      ((e.stack (wires m)).compose (pairEffect m)) ↔ Exact d e := by
  constructor
  · intro h
    have ht : Exact ((pairState m).compose (d.transpose.stack (wires m)))
        ((pairState m).compose (e.transpose.stack (wires m))) := by
      simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_wires,
        tensor_transpose, Matrix.transpose_mul, Matrix.transpose_one, pairEffect,
        Matrix.transpose_transpose] using h.transpose
    exact (exact_procToState_iff d e).mp
      ((procToState_alt d).trans (ht.trans (procToState_alt e).symm))
  · intro h
    exact (h.stack (Exact.refl (wires m))).compose (Exact.refl (pairEffect m))

end VyZX
