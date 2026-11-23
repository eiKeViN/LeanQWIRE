/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Data.ZMod.Order

/-! # Executable modular inverse for arithmetic circuit constants

Mathlib's `ZMod.inv` is the extended-Euclidean `Nat.gcdA` construction. Its
natural representative gives the circuit's inverse constant; no order search
or factoring oracle is involved.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular

/-- The existing Euclidean residue-ring inverse, read as a natural constant. -/
def inverseMod (C N : Nat) : Nat := ((C : ZMod N)⁻¹).val

@[simp] theorem inverseMod_cast (C N : Nat) [NeZero N] :
    (inverseMod C N : ZMod N) = (C : ZMod N)⁻¹ :=
  ZMod.natCast_zmod_val _

/-- The inverse constant fits in the same modulus-sized data word. -/
theorem inverseMod_lt (C : Nat) {N : Nat} (hN : 0 < N) : inverseMod C N < N := by
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact ZMod.val_lt _

/-- The executable constant satisfies the exact multiplier cleanup equation. -/
theorem mul_inverseMod_mod {C N : Nat} (hN : 1 < N) (hC : C.Coprime N) :
    (C * inverseMod C N) % N = 1 := by
  let : NeZero N := ⟨by omega⟩
  have he : ((C * inverseMod C N : Nat) : ZMod N) = (1 : ZMod N) := by
    rw [Nat.cast_mul, inverseMod_cast]
    exact ZMod.coe_mul_inv_eq_one C hC
  have hm := (ZMod.natCast_eq_natCast_iff' (C * inverseMod C N) 1 N).mp
    (by simpa only [Nat.cast_one] using he)
  simpa only [Nat.mod_eq_of_lt hN] using hm

theorem inverseMod_mul_mod {C N : Nat} (hN : 1 < N) (hC : C.Coprime N) :
    (inverseMod C N * C) % N = 1 := by
  simpa only [Nat.mul_comm] using mul_inverseMod_mod hN hC

/-- Multiplication by the computed inverse removes a valid modular product. -/
theorem inverseMod_mul_mod_cancel {C N x : Nat} (hN : 1 < N)
    (hC : C.Coprime N) (hx : x < N) :
    (inverseMod C N * ((C*x)%N)) % N = x := by
  calc
    _ = ((inverseMod C N*C)*x)%N := by
      simp only [Nat.mul_mod, Nat.mod_mod, Nat.mul_assoc]
    _ = (((inverseMod C N*C)%N)*x)%N := by
      simp only [Nat.mul_mod, Nat.mod_mod]
    _ = x := by rw [inverseMod_mul_mod hN hC, Nat.one_mul, Nat.mod_eq_of_lt hx]

end SQIR.Shor.Arithmetic.Modular
