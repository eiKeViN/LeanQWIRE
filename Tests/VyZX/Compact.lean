/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ChoiJamiolkowski
public import Tests.VyZX.Semantics

/-! # Compact pairing and process/state convention regressions

The state labels place the input block before the output block. Bending preserves
amplitudes bilinearly; it does not insert a complex conjugation or normalization.
-/

@[expose] public section
namespace VyZXTests
open VyZX

theorem empty_pair_state : (ZX.pairState 0).denote vacuum vacuum = 1 := by
  simp [ZX.pairState]

theorem empty_pair_effect : (ZX.pairEffect 0).denote vacuum vacuum = 1 := by
  simp [ZX.pairEffect, ZX.denote_transpose, ZX.pairState, ZX.denote]

theorem pair_two_same_order :
    (ZX.pairState 2).denote ![false, true, false, true] vacuum = 1 := by
  simp [ZX.denote_pairState_apply, SQIR.Register.splitAdd, finSumFinEquiv,
    funext_iff, Fin.forall_fin_succ]

theorem pair_two_rejects_reversed_order :
    (ZX.pairState 2).denote ![false, true, true, false] vacuum = 0 := by
  simp [ZX.denote_pairState_apply, SQIR.Register.splitAdd, finSumFinEquiv,
    funext_iff, Fin.forall_fin_succ]

theorem pair_two_rejects_adjacent_pairs :
    (ZX.pairState 2).denote ![false, false, true, true] vacuum = 0 := by
  simp [ZX.denote_pairState_apply, SQIR.Register.splitAdd, finSumFinEquiv,
    funext_iff, Fin.forall_fin_succ]

theorem pair_effect_has_the_same_order :
    (ZX.pairEffect 2).denote vacuum ![true, false, true, false] = 1 := by
  simp [ZX.denote_pairEffect_apply, SQIR.Register.splitAdd, finSumFinEquiv,
    funext_iff, Fin.forall_fin_succ]

/-- Three pairs make interleaving non-self-inverse, exposing its forward direction. -/
theorem three_pair_interleaving_direction :
    List.ofFn (fun q => (pairInterleaveEquiv 3 q).val) = [0, 2, 4, 1, 3, 5] := by decide

theorem process_state_process_roundtrip {n m : Nat} (d : ZX n m) :
    ZX.Exact d.procToState.stateToProc d :=
  ZX.stateToProc_procToState d

theorem state_process_state_roundtrip {n m : Nat} (s : ZX 0 (n + m)) :
    ZX.Exact s.stateToProc.procToState s :=
  ZX.procToState_stateToProc s

/-- The reference block is the input label, even for arbitrary rectangular maps. -/
theorem process_state_label_order {n m : Nat} (d : ZX n m)
    (input : SQIR.Register n) (output : SQIR.Register m) :
    d.procToState.denote ((SQIR.Register.splitAdd n m).symm (input, output)) vacuum =
      d.denote output input := by
  rw [ZX.denote_procToState_apply]
  simp

theorem state_process_label_order {n m : Nat} (s : ZX 0 (n + m))
    (input : SQIR.Register n) (output : SQIR.Register m) :
    s.stateToProc.denote output input =
      s.denote ((SQIR.Register.splitAdd n m).symm (input, output)) vacuum := by
  rw [ZX.denote_stateToProc_apply]
  congr 1
  exact Subsingleton.elim _ _

noncomputable def imaginaryEffect : ZX 1 0 := ZX.zSpider 1 0 (Real.pi / 2)

theorem bending_an_effect_retains_i :
    imaginaryEffect.procToState.denote (bit true) vacuum = Complex.I := by
  rw [ZX.denote_procToState_apply]
  simp [imaginaryEffect, zSpiderMatrix, constant, bit,
    SQIR.Register.splitAdd, finSumFinEquiv, funext_iff, phase]

theorem bending_conjugated_effect_negates_i :
    imaginaryEffect.conjugate.procToState.denote (bit true) vacuum = -Complex.I := by
  rw [ZX.denote_procToState_apply, ZX.denote_conjugate]
  simp [imaginaryEffect, zSpiderMatrix, constant, bit,
    SQIR.Register.splitAdd, finSumFinEquiv, funext_iff, phase]

/-- Reflection of a nonunit factor does not strengthen equality to exact equality. -/
theorem choi_preserves_specified_nonunit_factor {n m : Nat} {d e : ZX n m}
    (h : ZX.ProportionalBy 2 d e) : ZX.ProportionalBy 2 d.procToState e.procToState :=
  h.procToState

end VyZXTests
