/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularSum
public import SQIR.Shor.Arithmetic.MultiplyCleanup
public import SQIR.Shor.Arithmetic.Endian
public import SQIR.Shor.ReversibleOptimized

/-! # Constructed clean modular multipliers

Every gate comes from the preserved-input, controlled constant-add summer. A
linear physical swap and the inverse-constant summer erase the old input. Wire
relabeling alone converts LE arithmetic to the public BE data convention.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

/-- Actual multiply-compute, physical swap and inverse multiply-uncompute. -/
def modularMultiplyLE (n N C : Nat) : Reversible.Circuit (total n) :=
  computeSwapUncompute n (modularSummer n N C) (modularSummer n N (inverseMod C N))

@[simp] theorem valid_modularMultiplyLE (n N C : Nat) : (modularMultiplyLE n N C).Valid :=
  valid_computeSwapUncompute _ _ _ (valid_modularSummer _ _ _) (valid_modularSummer _ _ _)

/-- The complete Boolean execution has no leftover data, flags or arithmetic constants. -/
theorem eval_modularMultiplyLE {n N C x : Nat} (hN : 1<N) (hwidth : N<2^n)
    (hC : C.Coprime N) (hx : x<N) :
    (modularMultiplyLE n N C).eval (halfState n x 0)=halfState n ((C*x)%N) 0 := by
  apply eval_computeSwapUncompute hN hwidth hC hx
    (modularSummer n N C) (modularSummer n N (inverseMod C N)) (valid_modularSummer _ _ _)
  · intro t ht
    exact eval_modularSummer (ht.trans hwidth) (by omega) hwidth
  · intro t ht
    exact eval_modularSummer (ht.trans hwidth) (by omega) hwidth

/-- The public multiplier is the same actual gate list with only data operand labels reversed. -/
def modularMultiply (n N C : Nat) : Reversible.Circuit (total n) :=
  (modularMultiplyLE n N C).map (endianMap n)

@[simp] theorem valid_modularMultiply (n N C : Nat) : (modularMultiply n N C).Valid :=
  Reversible.Circuit.valid_map _ (endianMap n).injective _ (valid_modularMultiplyLE _ _ _)

@[simp] theorem nativeBound_modularMultiply (n N C : Nat) :
    (modularMultiply n N C).nativeBound =
      (modularSummer n N C).nativeBound+3*n+(modularSummer n N (inverseMod C N)).nativeBound := by
  simp only [modularMultiply,Reversible.Circuit.nativeBound_map,modularMultiplyLE,
    nativeBound_computeSwapUncompute]

theorem eval_modularMultiply {n N C x : Nat} (hN : 1<N) (hwidth : N<2^n)
    (hC : C.Coprime N) (hx : x<N) :
    (modularMultiply n N C).eval (Orbit.cleanEncoding n (workspace n) x)=
      Orbit.cleanEncoding n (workspace n) ((C*x)%N) :=
  eval_endianMap _ (eval_modularMultiplyLE hN hwidth hC hx)

/-- Executable native instructions retain exact rational multiples of pi. -/
def symbolicProgram (n N C : Nat) : SymbolicNative.Circuit (total n) :=
  if C=1 then []
  else (modularMultiply n N C).compileSymbolicOptimized (valid_modularMultiply n N C)

@[simp] theorem symbolicProgram_one (n N : Nat) : symbolicProgram n N 1 = [] := by
  simp only [symbolicProgram,ite_true]

/-- The mathematical actual-gate program is the realization of the executable output. -/
noncomputable def program (n N C : Nat) : UnitaryProgram (total n) :=
  (symbolicProgram n N C).realize.toProgram

@[simp] theorem program_one (n N : Nat) : program n N 1 = .skip (total n) := rfl

/-- Serialization and native mathematical semantics use exactly the same instruction list. -/
@[simp] theorem symbolicProgram_realize (n N C : Nat) :
    (symbolicProgram n N C).realize=(program n N C).lower := by
  simp only [program,NativeCircuit.lower_toProgram]

/-- The resource count concerns the actual executable native instruction list. -/
theorem symbolicProgram_length_le (n N C : Nat) :
    (symbolicProgram n N C).length ≤ (modularMultiply n N C).nativeBound := by
  unfold symbolicProgram
  split
  · exact Nat.zero_le _
  · exact Reversible.Circuit.compileSymbolicOptimized_length_le _ _

/-- Actual generated programs meet the clean-workspace compiler contract, rather
than taking this contract as a parameter supplied by the caller. -/
theorem program_implements_coprime {n N C : Nat} (hN : 1<N) (hwidth : N<2^n)
    (hcop : C.Coprime N) :
    Orbit.ImplementsCleanModularMultiply (n := n) (w := workspace n) (program n N C) C N := by
  intro x hx
  by_cases hidentity : C=1
  · subst C
    rw [program_one]
    change (1 : Matrix (Register (total n)) (Register (total n)) ℂ).mulVec
      (Pi.single (Orbit.cleanEncoding n (workspace n) x) 1)=_
    rw [Matrix.one_mulVec,Nat.one_mul,Nat.mod_eq_of_lt hx]
  · rw [program,NativeCircuit.toProgram_matrix,symbolicProgram,ite_eq_right hidentity]
    rw [Reversible.Circuit.compileSymbolicOptimized_basis]
    rw [eval_modularMultiply hN hwidth hcop hx]

/-- The normalized-constant form matches the source circuit-generation interface. -/
theorem program_implements {n N C : Nat} (hN : 1<N) (hwidth : N<2^n)
    (_hC : C<N) (hcop : C.Coprime N) :
    Orbit.ImplementsCleanModularMultiply (n := n) (w := workspace n) (program n N C) C N :=
  program_implements_coprime hN hwidth hcop

end SQIR.Shor.Arithmetic.Modular
