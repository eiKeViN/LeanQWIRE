/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure
public import VyZX.Permutations.Coherence
public import VyZX.CoreRules.Equivalence

/-! # Small proof-producing normalization for exact ZX structural goals

This tactic only invokes Lean's simplifier with proved equations. It removes identity
wires and normalizes sequential association in the full complex matrix semantics.
-/
@[expose] public section

/-- Normalize compositions, identity-wire graphs and matrix associativity. -/
macro "zx_cleanup" : tactic =>
  `(tactic| (change _ = _; simp only [VyZX.ZX.denote_compose, VyZX.ZX.denote_wires,
    VyZX.ZX.denote_wire, VyZX.ZX.denote_empty, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]))

/-- Normalize explicit dimension casts using their proved syntax and matrix laws. -/
macro "zx_cast" : tactic =>
  `(tactic| (change _ = _; simp only [VyZX.ZX.cast_rfl, VyZX.ZX.cast_cast,
    VyZX.ZX.cast_compose, VyZX.ZX.cast_stack, VyZX.ZX.denote_cast,
    VyZX.registerCast_rfl, Matrix.submatrix_id_id]))

/-- Reduce synthesized permutation-diagram goals to exact finite wire maps. -/
macro "zx_perm" : tactic =>
  `(tactic| (change _ = _; simp only [VyZX.ZX.denote_compose, VyZX.ZX.denote_stack,
      VyZX.ZX.denote_ofPermutation, VyZX.ZX.denote_ofSwapWord,
      VyZX.ZX.denote_transposition, VyZX.ZX.denote_wires,
      VyZX.tensor_wirePermutationMatrix, ← VyZX.wirePermutationMatrix_mul,
      VyZX.wirePermutationMatrix_one, mul_inv_cancel, inv_mul_cancel, mul_one, one_mul]))

/-- Derive a transposed rule from a proved exact or proportional rule. -/
macro "zx_transpose_of " h:term : tactic =>
  `(tactic| first
    | simpa only [VyZX.ZX.transpose] using (VyZX.ZX.Exact.transpose $h)
    | simpa only [VyZX.ZX.transpose] using (VyZX.ZX.ProportionalBy.transpose $h)
    | simpa only [VyZX.ZX.transpose] using (VyZX.ZX.Proportional.transpose $h))

/-- Derive an adjointed rule, preserving conjugation of its scalar witness. -/
macro "zx_adjoint_of " h:term : tactic =>
  `(tactic| first
    | simpa only [VyZX.ZX.adjoint, VyZX.ZX.conjugate, VyZX.ZX.transpose] using
        (VyZX.ZX.Exact.adjoint $h)
    | simpa only [VyZX.ZX.adjoint, VyZX.ZX.conjugate, VyZX.ZX.transpose] using
        (VyZX.ZX.ProportionalBy.adjoint $h)
    | simpa only [VyZX.ZX.adjoint, VyZX.ZX.conjugate, VyZX.ZX.transpose] using
        (VyZX.ZX.Proportional.adjoint $h))

/-- Derive a color-exchanged rule from its already checked counterpart. -/
macro "zx_colorswap_of " h:term : tactic =>
  `(tactic| first
    | simpa only [VyZX.ZX.colorSwap] using (VyZX.ZX.Exact.colorSwap $h)
    | simpa only [VyZX.ZX.colorSwap] using (VyZX.ZX.ProportionalBy.colorSwap $h)
    | simpa only [VyZX.ZX.colorSwap] using (VyZX.ZX.Proportional.colorSwap $h))
