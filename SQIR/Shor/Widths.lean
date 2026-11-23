/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log
public import SQIR.Shor.ContFrac.ClassicalRecovery

/-! # Executable source widths and their mathematical precision obligations

These are natural floor logarithms, exactly as in the source extraction. The
strict lower bounds also hold when the modulus or its square is a power of two.
-/

@[expose] public section
namespace SQIR.Shor

/-- Source arithmetic register width. -/
def arithmeticWidth (N : Nat) : Nat := Nat.log2 (2*N)

/-- Source estimator width, sufficient for Legendre recovery of every unit order. -/
def estimatorWidth (N : Nat) : Nat := Nat.log2 (2*N^2)

private theorem width_bounds {B : Nat} (hB : 0 < B) :
    B < 2^(Nat.log2 (2*B)) ∧ 2^(Nat.log2 (2*B)) ≤ 2*B := by
  rw [Nat.log2_eq_log_two]
  constructor
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (2*B)
    rw [Nat.pow_succ] at h
    omega
  · exact Nat.pow_log_le_self 2 (by omega)

/-- Exactly the valid-residue sizing interval consumed by modular arithmetic. -/
theorem arithmeticWidth_bounds {N : Nat} (hN : 0 < N) :
    N < 2^(arithmeticWidth N) ∧ 2^(arithmeticWidth N) ≤ 2*N :=
  width_bounds hN

/-- Exactly the sampling precision interval consumed by the Shor proof. -/
theorem estimatorWidth_bounds {N : Nat} (hN : 0 < N) :
    N^2 < 2^(estimatorWidth N) ∧ 2^(estimatorWidth N) ≤ 2*N^2 :=
  width_bounds (by positivity)

/-- The algorithm's computed width discharges the order-dependent precision premise. -/
theorem order_sq_lt_estimator {a N : Nat} (hN : 1 < N) (ha : a.Coprime N) :
    orderOf (a : ZMod N)^2 < 2^(estimatorWidth N) := by
  have hr := ZMod.orderOf_natCast_lt hN ha
  have hsq : orderOf (a : ZMod N)^2 < N^2 := by nlinarith
  exact hsq.trans (estimatorWidth_bounds (by omega)).1

/-- No width/fuel oracle is needed at the final default classical consumer. -/
theorem postprocess_default_nearest {a N j : Nat} (hapos : 0 < a) (hN : 1 < N)
    (ha : a.Coprime N) (hj : j.Coprime (orderOf (a : ZMod N)))
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    postprocess a N (estimatorWidth N)
      (SamplingGrid.nearest (2^(estimatorWidth N)) (orderOf (a : ZMod N)) j) =
        some (Nat.gcd (a^(orderOf (a : ZMod N)/2)-1) N) :=
  postprocess_nearest hapos hN ha (order_sq_lt_estimator hN ha) hj heven hneg

end SQIR.Shor
