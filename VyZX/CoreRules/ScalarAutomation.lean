/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.GadgetRules

/-! # Proof-producing scalar normalization

The conversion form consumes a proved specified-factor proportionality. General
parameterized rules can be instantiated normally, for example `zx_to_scale (h α)`.
The tactic normalizes actual denotations through proved scalar equations.
-/

@[expose] public section

/-- Turn a specified-factor proportionality into exact equality with a derived scalar graph. -/
macro "zx_to_scale " h:term : term => `(VyZX.ZX.ProportionalBy.to_scale $h)

/-- Normalize scalar multiplication throughout graph composition, tensoring and transforms. -/
macro "zx_distribute_scale" : tactic =>
  `(tactic| (change _ = _; simp only [VyZX.ZX.denote_scale, VyZX.ZX.denote_zero,
    VyZX.ZX.denote_compose, VyZX.ZX.denote_stack, VyZX.ZX.denote_adjoint,
    VyZX.ZX.denote_transpose, VyZX.ZX.denote_colorSwap,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.conjTranspose_smul,
    VyZX.tensor_smul_left, VyZX.tensor_smul_right, smul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    VyZX.tensor_zero_left, VyZX.tensor_zero_right, one_smul, zero_smul, smul_zero]))
