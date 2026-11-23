/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.OrbitStates

/-! # Actual native modular multiplication and periodic eigenstate acceptance

For N = 15 and a = 2, multiplication is a physical cyclic permutation of four
wires. Three source SWAPs lower to nine CNOTs. The full valid-basis contract is
checked, then the generic orbit Fourier proofs apply to that actual circuit.
-/

@[expose] public section
noncomputable section
namespace SQIRTests.ShorOrbit
open SQIR SQIR.Shor.Orbit
open scoped BigOperators ComplexConjugate

/-- Exact source-style order, connected to Mathlib's multiplicative order. -/
theorem order_two_fifteen : orderOf ((2 : Nat) : ZMod 15) = 4 := by
  apply (ZMod.orderOf_natCast_eq_iff (a := 2) (by decide : 1 < 15) (by decide : 0 < 4)).mpr
  constructor
  · decide
  · intro k hk hp
    by_contra hn
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hp

instance : NeZero (orderOf ((2 : Nat) : ZMod 15)) := ⟨by rw [order_two_fifteen]; decide⟩

/-- A real gate network, with no arbitrary permutation primitive in the syntax. -/
def multiplier : UnitaryProgram 4 :=
  .seq (UnitaryProgram.SWAP 0 1 (by decide))
    (.seq (UnitaryProgram.SWAP 1 2 (by decide)) (UnitaryProgram.SWAP 2 3 (by decide)))

def rotate : Equiv.Perm (Register 4) :=
  Register.relabel (Equiv.swap 2 3) * Register.relabel (Equiv.swap 1 2) *
    Register.relabel (Equiv.swap 0 1)

theorem multiplier_matrix : multiplier.matrix = Matrix.unitaryPerm rotate := by
  simp only [multiplier, UnitaryProgram.matrix, UnitaryProgram.SWAP_matrix,
    ← Matrix.unitaryPerm_mul, rotate]

private theorem perm_single (p : Equiv.Perm (Register 4)) (x : Register 4) :
    (Matrix.unitaryPerm p).val.mulVec (Pi.single x 1) = Pi.single (p x) 1 := by
  ext y
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.unitaryPerm_apply, Pi.single_apply]
  simp [p.eq_symm_apply, eq_comm]

/-- All fifteen valid inputs, not just the four orbit points, satisfy modular multiplication. -/
theorem multiplier_implements : ImplementsModularMultiply multiplier 2 15 := by
  have h : ∀ y : Fin 15, rotate (Register.ofNatBE 4 y.val) =
      Register.ofNatBE 4 ((2*y.val) % 15) := by decide
  intro y hy
  rw [multiplier_matrix, perm_single, h ⟨y, hy⟩]

/-- Native lowering contains precisely the nine CNOTs making the three SWAPs. -/
example : multiplier.lower.length = 9 := by rfl

/-- Actual physical modular powers give the four distinct basis states 1,2,4,8. -/
example : Function.Injective (modularOrbit 4 2 15) :=
  modularOrbit_injective (n := 4) (by decide : Nat.Coprime 2 15) (by decide)

/-- The generic construction proves orthogonality of every pair on the complete 16-state basis. -/
example (j k : ZMod (orderOf ((2 : Nat) : ZMod 15))) :
    (∑ x : Register 4, conj (state (modularOrbit 4 2 15) j x) *
      state (modularOrbit 4 2 15) k x) = if j = k then 1 else 0 :=
  orthonormal _ (modularOrbit_injective (n := 4) (by decide : Nat.Coprime 2 15) (by decide)) j k

/-- Every actual modular Fourier eigenstate has unit norm. -/
example (j : ZMod (orderOf ((2 : Nat) : ZMod 15))) :
    (∑ x : Register 4, Complex.normSq (state (modularOrbit 4 2 15) j x)) = 1 :=
  normalized _ (modularOrbit_injective (n := 4) (by decide : Nat.Coprime 2 15) (by decide)) j

/-- The initialized target |1⟩ is exactly the coherent uniform eigenstate superposition. -/
example : ZMod.fourierScale (orderOf ((2 : Nat) : ZMod 15)) •
    (∑ j : ZMod (orderOf ((2 : Nat) : ZMod 15)), state (modularOrbit 4 2 15) j) =
      Pi.single (Register.ofNatBE 4 1) 1 := by
  rw [initial_decomposition, modularOrbit_zero (by decide : 1 < 15)]

/-- The lowered nine-CNOT implementation has the derived positive phases j/4. -/
example (j : ZMod (orderOf ((2 : Nat) : ZMod 15))) :
    multiplier.lower.matrix.val.mulVec (state (modularOrbit 4 2 15) j) =
      Examples.QFT.turn ((j.val : ℝ)/4) • state (modularOrbit 4 2 15) j := by
  have h := native_modular_eigenvector (by decide : Nat.Coprime 2 15)
    multiplier multiplier_implements j
  have horder : (orderOf ((2 : Nat) : ZMod 15) : ℝ) = 4 := by
    exact_mod_cast order_two_fifteen
  rw [horder] at h
  exact h

/-- A separate trailing two-qubit workspace shifts the big-endian whole-register value. -/
example : Examples.QFT.value (cleanEncoding 4 2 7) = 28 := by decide

/-- The explicitly retained workspace is clean independently of the data. -/
example : (Register.splitAdd 4 2 (cleanEncoding 4 2 7)).2 = (fun _ => false) :=
  congrArg Prod.snd (split_cleanEncoding 4 2 7)

/-- Source-style data-plus-clean-workspace implementation, with real idle spectator wires. -/
def cleanMultiplier : UnitaryProgram (4+2) := multiplier.par (.skip 2)

theorem cleanMultiplier_implements :
    ImplementsCleanModularMultiply (n := 4) (w := 2) cleanMultiplier 2 15 :=
  implementsCleanModularMultiply_par_skip 2 multiplier multiplier_implements

/-- The explicit spectators add no native gates. -/
example : cleanMultiplier.lower.length = 9 := by rfl

/-- The entire data-plus-workspace orbit is still an injective physical basis family. -/
example : Function.Injective (cleanModularOrbit 4 2 2 15) :=
  cleanModularOrbit_injective (by decide : Nat.Coprime 2 15) (by decide)

/-- Normalization sums over all 64 physical basis coordinates, retaining both clean ancillas. -/
example (j : ZMod (orderOf ((2 : Nat) : ZMod 15))) :
    (∑ x : Register (4+2), Complex.normSq (state (cleanModularOrbit 4 2 2 15) j x)) = 1 :=
  normalized _ (cleanModularOrbit_injective (n := 4) (w := 2)
    (by decide : Nat.Coprime 2 15) (by decide)) j

/-- The actual lowered clean-workspace circuit has the derived orbit eigenstates. -/
example (j : ZMod (orderOf ((2 : Nat) : ZMod 15))) :
    cleanMultiplier.lower.matrix.val.mulVec (state (cleanModularOrbit 4 2 2 15) j) =
      Examples.QFT.turn ((j.val : ℝ)/4) • state (cleanModularOrbit 4 2 2 15) j := by
  have h := native_clean_modular_eigenvector (by decide : Nat.Coprime 2 15)
    cleanMultiplier cleanMultiplier_implements j
  have horder : (orderOf ((2 : Nat) : ZMod 15) : ℝ) = 4 := by
    exact_mod_cast order_two_fifteen
  rw [horder] at h
  exact h

end SQIRTests.ShorOrbit
