/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.States
public import VyZX.CoreRules.StateRules
public import Tests.VyZX.Semantics

/-! # Exact normalized basis states and unnormalized uniform states -/

@[expose] public section
namespace VyZXTests
open VyZX
open scoped BigOperators

theorem zero_ket_entries :
    ZX.state0.denote (bit false) vacuum = 1 ∧ ZX.state0.denote (bit true) vacuum = 0 := by
  simp [bit]

theorem one_ket_entries :
    ZX.state1.denote (bit false) vacuum = 0 ∧ ZX.state1.denote (bit true) vacuum = 1 := by
  simp [bit]

theorem plus_ket_entries :
    ZX.statePlus.denote (bit false) vacuum = (Real.sqrt 2 : ℂ)⁻¹ ∧
      ZX.statePlus.denote (bit true) vacuum = (Real.sqrt 2 : ℂ)⁻¹ := by simp

theorem minus_ket_entries :
    ZX.stateMinus.denote (bit false) vacuum = (Real.sqrt 2 : ℂ)⁻¹ ∧
      ZX.stateMinus.denote (bit true) vacuum = -(Real.sqrt 2 : ℂ)⁻¹ := by simp [bit]

theorem basis_word_coordinate_order :
    (ZX.basisState ![false, true, false]).denote ![false, true, false] vacuum = 1 := by simp

theorem basis_word_rejects_a_different_word :
    (ZX.basisState ![false, true, false]).denote ![false, false, true] vacuum = 0 := by
  simp [funext_iff, Fin.forall_fin_succ]

theorem natural_bit_function_adapter :
    (ZX.bitsState 3 (fun q => decide (q = 1))).denote ![false, true, false] vacuum = 1 := by
  simp [ZX.bitsState, funext_iff, Fin.forall_fin_succ]

theorem vacuum_basis_amplitude : (ZX.basisState vacuum).denote vacuum vacuum = 1 := by simp

theorem basis_states_have_unit_squared_norm {n : Nat} (b : SQIR.Register n) :
    (∑ y, Complex.normSq ((ZX.basisState b).denote y vacuum)) = 1 := by
  classical
  simp

theorem empty_uniform_amplitude : (ZX.uniformState 0).denote vacuum vacuum = 1 := by simp

theorem uniform_amplitudes_are_not_normalized :
    (∑ y : SQIR.Register 3, Complex.normSq ((ZX.uniformState 3).denote y vacuum)) = 8 := by
  norm_num

theorem all_basis_inputs_determine_a_process {n m : Nat} (d e : ZX n m)
    (h : ∀ b, ((ZX.basisState b).compose d).denote = ((ZX.basisState b).compose e).denote) :
    ZX.Exact d e :=
  ZX.exact_of_basisStates d e h

theorem unequal_bitstring_split :
    (ZX.bitsState 3 (fun q => decide (q = 1))).denote =
      ((ZX.bitsState 1 (fun q => decide (q = 1))).stack
        (ZX.bitsState 2 (fun q => decide (1 + q = 1)))).denote :=
  ZX.bitsState_split 1 2 _

end VyZXTests
