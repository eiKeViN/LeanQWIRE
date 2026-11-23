/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ContFrac.ClassicalRecovery
public import SQIR.Shor.Registers

/-! # Actual measured register to certified classical factor

The QFT big-endian register convention is explicit all the way to classical
continued fractions and modular validation. There is no implicit integer bit order.
-/

@[expose] public section
namespace SQIR.Shor

/-- Feed the QFT's actual big-endian measurement register to classical recovery. -/
def postprocessRegister (a N : Nat) {m : Nat} (sample : Register m) : Option Nat :=
  postprocess a N m (Examples.QFT.value sample)

theorem postprocessRegister_sound {a N m d : Nat} {sample : Register m}
    (h : postprocessRegister a N sample = some d) :
    ProperFactor N d := postprocess_sound h

/-- Finite grid values survive the physical-register representation unchanged. -/
theorem postprocessRegister_ofFin (a N m : Nat) (y : Fin (2^m)) :
    postprocessRegister a N (Register.ofNatBE m y.val) = postprocess a N m y.val := by
  simp only [postprocessRegister, Register.value_ofNatBE, Nat.mod_eq_of_lt y.isLt]

/-- A favorable nearest sample reaches the same checked factor after actual bit encoding. -/
theorem postprocessRegister_nearest {a N m : Nat} (hapos : 0 < a) (hN : 1 < N)
    (ha : a.Coprime N) (hsize : orderOf (a : ZMod N)^2 < 2^m)
    (j : Fin (orderOf (a : ZMod N)))
    (hj : j.val.Coprime (orderOf (a : ZMod N)))
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    postprocessRegister a N (Register.ofNatBE m
      (SamplingGrid.nearest (2^m) (orderOf (a : ZMod N)) j.val)) =
        some (Nat.gcd (a^(orderOf (a : ZMod N)/2)-1) N) := by
  let : NeZero N := ⟨by omega⟩
  have hr := ZMod.orderOf_natCast_pos ha
  have hrQ : orderOf (a : ZMod N) ≤ 2^m := by
    nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]
  have hy := SamplingGrid.nearest_lt hr hrQ j.isLt
  simp only [postprocessRegister, Register.value_ofNatBE, Nat.mod_eq_of_lt hy]
  exact postprocess_nearest hapos hN ha hsize hj heven hneg

end SQIR.Shor
