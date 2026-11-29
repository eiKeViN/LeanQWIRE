/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Gadgets
public import VyZX.CoreRules.GadgetRules
public import VyZX.CoreRules.ScalarAutomation
public import Tests.VyZX.Semantics

/-! # Scalar synthesis clients and zero-sensitive boundaries

The universal clients use exact real scalar synthesis. Finite numerical checks of
concrete primitive scalar paths are maintained separately by the actual-output checker.
-/

@[expose] public section
namespace VyZXTests
open VyZX

theorem arbitrary_scalar_client (c : ℂ) : (ZX.ofConst c).denote vacuum vacuum = c :=
  ZX.denote_ofConst_apply c _ _

theorem scalar_zero_client : (ZX.ofConst 0).denote vacuum vacuum = 0 :=
  arbitrary_scalar_client 0

theorem scalar_one_client : (ZX.ofConst 1).denote vacuum vacuum = 1 :=
  arbitrary_scalar_client 1

theorem scalar_negative_one_client : (ZX.ofConst (-1)).denote vacuum vacuum = -1 :=
  arbitrary_scalar_client (-1)

theorem scalar_i_client : (ZX.ofConst Complex.I).denote vacuum vacuum = Complex.I :=
  arbitrary_scalar_client Complex.I

theorem scalar_inverse_root_client :
    (ZX.ofConst (Real.sqrt 2 : ℂ)⁻¹).denote vacuum vacuum = (Real.sqrt 2 : ℂ)⁻¹ :=
  arbitrary_scalar_client _

theorem scalar_two_client : (ZX.ofConst 2).denote vacuum vacuum = 2 :=
  arbitrary_scalar_client 2

theorem scalar_general_complex_client :
    (ZX.ofConst (3 + 4 * Complex.I)).denote vacuum vacuum = 3 + 4 * Complex.I :=
  arbitrary_scalar_client _

/-- Transposition of a scalar retains i; it does not conjugate its amplitude. -/
theorem scalar_transpose_retains_i :
    (ZX.ofConst Complex.I).transpose.denote vacuum vacuum = Complex.I := by
  rw [ZX.denote_transpose]
  exact scalar_i_client

/-- Adjoint does conjugate the amplitude, so its result differs from transpose. -/
theorem scalar_adjoint_negates_i :
    (ZX.ofConst Complex.I).adjoint.denote vacuum vacuum = -Complex.I := by
  rw [ZX.denote_adjoint]
  simp [Matrix.conjTranspose_apply, ZX.denote_ofConst_apply]

theorem scalar_generators_cancel_exactly :
    (ZX.scalarSqrt2.compose ZX.scalarInvSqrt2).constValue = 1 := by
  rw [ZX.constValue_compose, ZX.constValue_scalarSqrt2,
    ZX.constValue_scalarInvSqrt2, mul_inv_cancel₀ sqrtTwo_ne_zero]

theorem scale_zero_erases_distinct_scalars :
    ZX.Exact (ZX.scale 0 ZX.empty) (ZX.scale 0 ZX.scalarTwo) ∧
      ¬ ZX.Exact ZX.empty ZX.scalarTwo := by
  constructor
  · simp [ZX.Exact, ZX.denote_scale]
  · intro h
    have he := congrArg (fun A : Operator 0 0 => A vacuum vacuum) h
    norm_num [ZX.scalarTwo, ZX.denote, zSpiderMatrix_zero_zero] at he

/-- A zero-output and a zero-input boundary are both valid scaling clients. -/
theorem rectangular_scale_client (c α : ℝ) :
    (ZX.scale (c : ℂ) (ZX.zSpider 2 0 α)).denote =
      (c : ℂ) • (ZX.zSpider 2 0 α).denote :=
  ZX.denote_scale _ _

theorem rectangular_zero_client : (ZX.zero 2 3).denote = 0 :=
  ZX.denote_zero _ _

/-- Empty repetition is a scalar identity, even when the repeated map is zero. -/
theorem zero_map_empty_repetition :
    ((ZX.zero 2 3).nStack 0).denote vacuum vacuum = 1 := by
  rw [ZX.denote_nStack]
  rfl

theorem nonzero_scale_cancellation_client {n m : Nat} (c : ℂ) (hc : c ≠ 0)
    (d e : ZX n m) : ZX.Exact (ZX.scale c d) (ZX.scale c e) ↔ ZX.Exact d e :=
  ZX.scale_cancel c hc d e

theorem scalar_conversion_client {n m : Nat} {c : ℂ} {d e : ZX n m}
    (h : ZX.ProportionalBy c d e) : ZX.Exact d (ZX.scale c e) :=
  zx_to_scale h

theorem scalar_context_normalization_client {n m k p q : Nat} (c d : ℂ)
    (a : ZX n m) (b : ZX m k) (f : ZX p q) :
    ZX.Exact ((((ZX.scale c a).compose b).stack (ZX.scale d f)).adjoint)
      (ZX.scale (star (c * d)) (((a.compose b).stack f).adjoint)) := by
  zx_distribute_scale
  simp only [mul_comm]

end VyZXTests
