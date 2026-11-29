/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.CertifiedSynthesis
public import VyZX.Permutations.Blocks
public import VyZX.Permutations.Routing
public import VyZX.CoreRules.Automation

/-! # Permutation direction and structural proof regressions

Expected forward index lists are explicit. Extraction traverses certificates for the
actual generated base-generator graph and is checked by kernel reduction.
-/

@[expose] public section
namespace VyZXTests
open VyZX

/-- The non-self-inverse forward cycle 0 ↦ 1 ↦ 2 ↦ 0. -/
def cycle3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem cycle3_is_not_self_inverse : cycle3 ≠ cycle3⁻¹ := by decide

theorem synthesized_cycle3_direction :
    List.ofFn (fun q => ((ZX.ofPermutationCertificate cycle3).permutation q).val) =
      [1, 2, 0] := by decide

theorem synthesized_cycle3_inverse_direction :
    List.ofFn (fun q => ((ZX.ofPermutationCertificate cycle3⁻¹).permutation q).val) =
      [2, 0, 1] := by decide

theorem synthesized_zero_width :
    List.ofFn (fun q => ((ZX.ofPermutationCertificate (1 : Equiv.Perm (Fin 0))).permutation q).val) =
      [] := by decide

theorem synthesized_one_width :
    List.ofFn (fun q => ((ZX.ofPermutationCertificate (1 : Equiv.Perm (Fin 1))).permutation q).val) =
      [0] := by decide

theorem synthesized_nonadjacent_swap :
    List.ofFn (fun q => ((ZX.transpositionCertificate (0 : Fin 4) 3).permutation q).val) =
      [3, 1, 2, 0] := by decide

/-- The left graph executes first; the final swap follows the three-cycle. -/
theorem sequential_extraction_direction :
    List.ofFn (fun q => ((PermutationDiagram.compose (ZX.ofPermutationCertificate cycle3)
      (ZX.transpositionCertificate 0 1)).permutation q).val) = [0, 2, 1] := by decide

theorem stacked_extraction_blocks :
    List.ofFn (fun q => ((PermutationDiagram.stack (ZX.ofPermutationCertificate cycle3)
      (ZX.transpositionCertificate (0 : Fin 2) 1)).permutation q).val) =
      [1, 2, 0, 4, 3] := by decide

theorem unequal_block_swap_direction :
    List.ofFn (fun q => (blockPermutation 1 2 q).val) = [2, 0, 1] := by decide

theorem empty_left_block_swap_direction :
    List.ofFn (fun q => (blockPermutation 0 3 q).val) = [0, 1, 2] := by decide

theorem empty_right_block_swap_direction :
    List.ofFn (fun q => (blockPermutation 3 0 q).val) = [0, 1, 2] := by decide

theorem differently_typed_block_extraction :
    List.ofFn (fun q => ((ZX.blockSwapWitness 1 2).permutation q).val) =
      [2, 0, 1] := by decide

theorem source_top_to_bottom_direction :
    List.ofFn (fun q => ((ZX.topToBottomWitness 3).permutation q).val) =
      [2, 0, 1] := by decide

theorem source_bottom_to_top_direction :
    List.ofFn (fun q => ((ZX.bottomToTopWitness 3).permutation q).val) =
      [1, 2, 0] := by decide

theorem source_reversal_direction :
    List.ofFn (fun q => ((ZX.reverseWiresWitness 4).permutation q).val) =
      [3, 2, 1, 0] := by decide

/-- A fresh rectangular client combines association, block naturality and identity removal. -/
theorem structural_client {n m p q : Nat} (d : ZX n m) (e : ZX p q) :
    ((((ZX.wires (n + p)).compose (d.stack e)).compose (ZX.blockSwap m q)).compose
      (ZX.wires (q + m))).denote =
      ((ZX.blockSwap n p).compose (e.stack d)).denote := by
  calc
    _ = ((d.stack e).compose (ZX.blockSwap m q)).denote := by zx_cleanup
    _ = _ := ZX.blockSwap_natural d e

/-- Stack reassociation also remains available without opening the interpreter. -/
theorem rectangular_stack_association {n m p q r s : Nat}
    (d : ZX n m) (e : ZX p q) (f : ZX r s) :
    (((d.stack e).stack f).cast (Nat.add_assoc n p r) (Nat.add_assoc m q s)).denote =
      (d.stack (e.stack f)).denote :=
  ZX.stack_assoc d e f

theorem cleanup_exact_client {n m : Nat} (d : ZX n m) :
    ZX.Exact ((ZX.wires n).compose d) d := by zx_cleanup

theorem cast_exact_client {n m : Nat} (d : ZX n m) :
    ZX.Exact (d.cast rfl rfl) d := by zx_cast

theorem permutation_exact_client {n : Nat} (e : Equiv.Perm (Fin n)) :
    ZX.Exact ((ZX.ofPermutation e).compose (ZX.ofPermutation e⁻¹)) (ZX.wires n) := by
  zx_perm

theorem transpose_rule_client {n m : Nat} {d e : ZX n m} (h : ZX.Exact d e) :
    ZX.Exact d.transpose e.transpose := by zx_transpose_of h

theorem adjoint_scalar_rule_client {n m : Nat} {c : ℂ} {d e : ZX n m}
    (h : ZX.ProportionalBy c d e) :
    ZX.ProportionalBy (star c) d.adjoint e.adjoint := by zx_adjoint_of h

theorem colorswap_scalar_rule_client {n m : Nat} {c : ℂ} {d e : ZX n m}
    (h : ZX.ProportionalBy c d e) :
    ZX.ProportionalBy c d.colorSwap e.colorSwap := by zx_colorswap_of h

end VyZXTests
