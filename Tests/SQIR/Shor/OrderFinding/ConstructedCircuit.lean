/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.ConstructedCircuit
public import Tests.SQIR.Shor.OrderFinding.Orbit

/-! # Complete synthesized zero-input Shor circuit acceptance

The examples instantiate the generic arithmetic circuit constructor. They supply
neither a multiplier implementation promise nor a spectrum/probability premise.
-/

@[expose] public section
noncomputable section
namespace SQIRTests.ShorConstructedCircuit
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

/-- Estimator/scratch positions do not alter the one-X data preparation convention. -/
example : List.ofFn (Initialization.basis 3 4 2) =
    [false,false,false,false,false,false,true,false,false] := by decide

example : Examples.QFT.value (Initialization.basis 3 4 2) = 4 := by
  rw [Initialization.value_basis]
  norm_num

example : (Initialization.prepare 3 4 2).lower.length = 1 := by
  rw [Initialization.prepare_lower_length]
  decide

/-- The vacuum-data edge case emits no fictitious X on a spectator coordinate. -/
example : (Initialization.prepare 3 0 2).lower.length = 0 := by
  rw [Initialization.prepare_lower_length]
  decide

example : Initialization.basis 3 0 2 = Initialization.zero 5 := by decide

/-- Widths refer to the actual 32-wire constructed circuit for this input. -/
example : Constructed.qubits (estimatorWidth 15) (arithmeticWidth 15) = 32 := by
  decide

/-- Full native-circuit/Born/decoding/recovery success for actual general arithmetic. -/
theorem synthesized_fifteen_success :
    (1/16 : ℝ) ≤
      (((Constructed.gridSampler (estimatorWidth 15) (arithmeticWidth 15) 2 15).map
        (fun y => postprocess 2 15 (estimatorWidth 15) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  have h := Constructed.default_success (a := 2) (N := 15)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [SQIRTests.ShorOrbit.order_two_fifteen]; decide)
    (by rw [SQIRTests.ShorOrbit.order_two_fifteen]; norm_num)
  have hL : Nat.log2 15 = 3 := by decide
  simpa only [hL, Nat.cast_ofNat,
    show (1/4 : ℝ)/(3+1) = 1/16 by norm_num] using h

private theorem order_two_twenty_one : orderOf (2 : ZMod 21) = 6 := by
  apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 21) (by decide : 0 < 6)).mpr
  constructor
  · norm_num
  · intro k hk hp
    by_contra hh
    have hk6 : k < 6 := by omega
    interval_cases k <;> norm_num at *

/-- The same constructor handles non-dyadic order-six phases and a different modulus. -/
theorem synthesized_twenty_one_success :
    (1/20 : ℝ) ≤
      (((Constructed.gridSampler (estimatorWidth 21) (arithmeticWidth 21) 2 21).map
        (fun y => postprocess 2 21 (estimatorWidth 21) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  have h := Constructed.default_success (a := 2) (N := 21)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat, order_two_twenty_one] using (by decide : Even 6))
    (by norm_num [Nat.cast_ofNat, order_two_twenty_one])
  have hL : Nat.log2 21 = 4 := by decide
  simpa only [hL, Nat.cast_ofNat,
    show (1/4 : ℝ)/(4+1) = 1/20 by norm_num] using h

#print axioms Constructed.sampler_eq_reference
#print axioms Constructed.default_success

end SQIRTests.ShorConstructedCircuit
