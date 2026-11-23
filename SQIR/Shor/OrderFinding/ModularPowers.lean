/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.OrbitPowers

/-! # Actual modular multipliers supply the descending QPE power family

Each power is compiled once for its classically computed residue constant.
No exponentially repeated target program is part of the constructed circuit.
-/

@[expose] public section
namespace SQIR.Shor

/-- Descending modular powers matching the existing big-endian estimator convention. -/
def powerConstant (m a N : Nat) (q : Fin m) : Nat :=
  Nat.powMod a (2^(m-1-q.val)) N

theorem powerConstant_lt {m a N : Nat} (hN : 0 < N) (q : Fin m) :
    powerConstant m a N q < N := by
  simp only [powerConstant, Nat.powMod_def]
  exact Nat.mod_lt _ hN

theorem powerConstant_coprime {m a N : Nat} (ha : a.Coprime N) (q : Fin m) :
    (powerConstant m a N q).Coprime N := by
  simp only [powerConstant, Nat.powMod_def]
  change Nat.gcd (a^(2^(m-1-q.val))%N) N = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.pow_left _ ha

theorem powerConstant_pos {m a N : Nat} (hN : 1 < N) (ha : a.Coprime N) (q : Fin m) :
    0 < powerConstant m a N q := by
  have hc := powerConstant_coprime ha q
  by_contra hn
  have hz : powerConstant m a N q = 0 := by omega
  rw [hz] at hc
  simp only [Nat.coprime_zero_left] at hc
  omega

namespace Orbit

/-- Arbitrary modular powers act by the corresponding wrapped orbit translation. -/
theorem cleanModularOrbit_add {n w a N : Nat} [NeZero N] (ha : a.Coprime N)
    (t : Nat) (i : ZMod (orderOf (a : ZMod N))) :
    cleanModularOrbit n w a N (i+(t : ZMod (orderOf (a : ZMod N)))) =
      cleanEncoding n w (((a^t%N)*(a^i.val%N))%N) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (modularOrder_pos ha)⟩
  have hi : ((i.val+t : Nat) : ZMod (orderOf (a : ZMod N))) = i+(t : ZMod (orderOf (a : ZMod N))) := by simp
  have hval : (i+(t : ZMod (orderOf (a : ZMod N)))).val = (i.val+t)%orderOf (a : ZMod N) := by
    rw [← hi, ZMod.val_natCast]
  have hp : a^(i+(t : ZMod (orderOf (a : ZMod N)))).val%N = a^(i.val+t)%N := by
    apply (ZMod.pow_mod_eq_pow_mod_iff ha).mpr
    rw [Nat.mod_eq_of_lt (ZMod.val_lt (i+(t : ZMod (orderOf (a : ZMod N))))), hval]
  rw [cleanModularOrbit_eq, hp]
  congr 1
  simp [pow_add, Nat.mul_mod, mul_comm]

/-- Valid-input clean multiplication by a precomputed residue proves the precise
orbit-only power contract required by efficient phase estimation. -/
theorem clean_modular_powers {m n w a N : Nat} [NeZero N]
    (ha : a.Coprime N) (W : Fin m → UnitaryProgram (n+w))
    (hW : ∀ q, ImplementsCleanModularMultiply (n := n) (w := w)
      (W q) (powerConstant m a N q) N) :
    OrderFinding.ImplementsOrbitPowers W (cleanModularOrbit n w a N) := by
  intro q i
  rw [cleanModularOrbit_add ha]
  simpa only [cleanModularOrbit_eq, powerConstant, Nat.powMod_def] using
    hW q (a^i.val%N) (Nat.mod_lt _ (NeZero.pos N))

end Orbit

noncomputable section
namespace OrderFinding

/-- Actual variable-QPE measurement on the source's explicit clean target input. -/
def cleanVariableGridSampler {m n w a N : Nat} [NeZero N]
    (ha : a.Coprime N) (W : Fin m → UnitaryProgram (n+w)) : PMF (Fin (2^m)) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  exact variableGridSampler W (Orbit.cleanModularOrbit n w a N)

/-- The efficient power family has the identical complete grid law to the
semantic reference. All spectral/probability premises follow from actual basis action. -/
theorem cleanVariableGridSampler_eq {m n w a N : Nat} [NeZero N]
    (ha : a.Coprime N) (U : UnitaryProgram (n+w))
    (hU : Orbit.ImplementsCleanModularMultiply (n := n) (w := w) U a N)
    (W : Fin m → UnitaryProgram (n+w))
    (hW : ∀ q, Orbit.ImplementsCleanModularMultiply (n := n) (w := w)
      (W q) (powerConstant m a N q) N) :
    cleanVariableGridSampler ha W = cleanModularGridSampler m ha U := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  apply variableGridSampler_eq U W (Orbit.cleanModularOrbit n w a N)
  · exact Orbit.implementsCleanModularMultiply_shift ha U hU
  · exact implementsOrbitPowers_agrees U W _
      (Orbit.implementsCleanModularMultiply_shift ha U hU) (Orbit.clean_modular_powers ha W hW)

end OrderFinding
end
end SQIR.Shor
