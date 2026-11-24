/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.CLArith.Modular
public import SQIR.Shor.Arithmetic.ModularSumResources

/-! # Clean modular multiply-accumulate

Source `modmult_half` preserves its input and adds its constant multiple to an
arbitrary reduced accumulator. Invertibility is unnecessary for this operation.
The physical implementation uses the existing controlled constant-add loop,
with a proved invariant for every prefix and no retained doubling history.

The adapted layout contains `4*n+8` actual wires. `modsummerPrefix` operates with
the modulus already loaded; `modmult_half` loads the fixed modulus internally
and unprepares it afterward. The former exposes the clean prefix invariant in
place of source `modsummer'`'s mutable input and history register. Every source
data bit is represented by an explicit injective physical placement.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The physical loop invariant rewritten as multiplication by the low input bits. -/
private theorem eval_summerPrefix_accumulate {n M C a y : Nat} (k : Nat) (hk : k ≤ n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M) :
    (Modular.summerPrefix n M C k hk).eval
        (Modular.workingState n false false a M y 0) =
      Modular.workingState n false false a M ((C*(a%2^k)+y)%M) 0 := by
  rw [Modular.eval_summerPrefix k hk ha hM0 hM hy]
  have hsum : (∑ i ∈ Finset.range k, if a.testBit i then (C*2^i)%M else 0)%M =
      (C*(a%2^k))%M := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Nat.sum_modular_bit_weights_prefix M C a k
  congr 1
  rw [Nat.add_mod y, hsum, ← Nat.add_mod, Nat.add_comm y]

/-- Actual controlled modular additions with a loaded, preserved modulus. -/
def modsummerPrefix {m n : Nat} (r : ModularMultiplyLayout m n) (M C k : Nat)
    (hk : k ≤ n) : Reversible.Circuit m :=
  (Modular.summerPrefix n M C k hk).map r.wire

theorem modsummerPrefix_valid {m n : Nat} (r : ModularMultiplyLayout m n) (M C k : Nat)
    (hk : k ≤ n) : (modsummerPrefix r M C k hk).Valid :=
  Reversible.Circuit.valid_map r.wire r.injective _ (Modular.valid_summerPrefix _ _ _ _ _)

/-- Every prefix restores carry, flag and the prepared constant word. The data
and modulus remain unchanged while the reduced accumulator contains the low-bit product. -/
theorem modsummerPrefix_correct {m n M C a y : Nat} (r : ModularMultiplyLayout m n)
    (k : Nat) (hk : k ≤ n) (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.workingState n false false a M y 0) :
    (modsummerPrefix r M C k hk).eval x ∘ r.wire =
      Modular.workingState n false false a M ((C*(a%2^k)+y)%M) 0 := by
  rw [modsummerPrefix, Reversible.Circuit.eval_map r.wire r.injective, hx]
  exact eval_summerPrefix_accumulate k hk ha hM0 hM hy

theorem modsummerPrefix_frame {m n : Nat} (r : ModularMultiplyLayout m n) (M C k : Nat)
    (hk : k ≤ n) (x : Register m) (q : Fin m) (hq : q ∉ Set.range r.wire) :
    (modsummerPrefix r M C k hk).eval x q = x q := by
  apply Reversible.Circuit.eval_map_fresh
  intro hh
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hh
  exact hq ⟨p, hp⟩

/-- The loaded-modulus form of the source half-multiplier contract. -/
theorem modmult_half_loaded_correct {m n M C a y : Nat} (r : ModularMultiplyLayout m n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.workingState n false false a M y 0) :
    (modsummerPrefix r M C n (Nat.le_refl _)).eval x ∘ r.wire =
      Modular.workingState n false false a M ((C*a+y)%M) 0 := by
  simpa only [Nat.mod_eq_of_lt ha] using
    modsummerPrefix_correct (C := C) r n (Nat.le_refl _) ha hM0 hM hy x hx

/-- Source `modmult_half` with the modulus prepared and unprepared internally. -/
def modmult_half {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    Reversible.Circuit m := (Modular.modularSummer n M C).map r.wire

theorem modmult_half_valid {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    (modmult_half r M C).Valid :=
  Reversible.Circuit.valid_map r.wire r.injective _ (Modular.valid_modularSummer _ _ _)

private theorem eval_modularSummer_accumulate {n M C a y : Nat}
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M) :
    (Modular.modularSummer n M C).eval (Modular.halfState n a y) =
      Modular.halfState n a ((C*a+y)%M) := by
  have hMw : M < 2^(Modular.width n) := by
    exact hM.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [Modular.width]; omega))
  rw [Modular.halfState_eq_workingState, Modular.halfState_eq_workingState]
  change (Modular.prepareModulus n M).inverse.eval
    ((Modular.summerPrefix n M C n (Nat.le_refl _)).eval
      ((Modular.prepareModulus n M).eval (Modular.workingState n false false a 0 y 0))) = _
  rw [Modular.eval_prepareModulus false false ha hMw (hy.trans hMw),
    eval_summerPrefix_accumulate n (Nat.le_refl _) ha hM0 hM hy,
    Nat.mod_eq_of_lt ha,
    Modular.eval_unprepareModulus false false ha hMw ((Nat.mod_lt _ hM0).trans hMw)]

/-- Arbitrary reduced accumulation, with no inverse or coprimality premise on C.
The equality specifies every placed data, padding, modulus, constant and flag bit. -/
theorem modmult_half_correct {m n M C a y : Nat} (r : ModularMultiplyLayout m n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a y) :
    (modmult_half r M C).eval x ∘ r.wire = Modular.halfState n a ((C*a+y)%M) := by
  rw [modmult_half, Reversible.Circuit.eval_map r.wire r.injective, hx]
  exact eval_modularSummer_accumulate ha hM0 hM hy

theorem modmult_half_frame {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat)
    (x : Register m) (q : Fin m) (hq : q ∉ Set.range r.wire) :
    (modmult_half r M C).eval x q = x q := by
  apply Reversible.Circuit.eval_map_fresh
  intro hh
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hh
  exact hq ⟨p, hp⟩

/-- The source multiplicand is restored bit for bit. -/
theorem modmult_half_input {m n M C a y : Nat} (r : ModularMultiplyLayout m n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a y) (i : Fin n) :
    (modmult_half r M C).eval x (r.wire (Modular.dataWire n i)) =
      x (r.wire (Modular.dataWire n i)) := by
  have hh := congrFun (modmult_half_correct (C := C) r ha hM0 hM hy x hx) (Modular.dataWire n i)
  have hi := congrFun hx (Modular.dataWire n i)
  simp only [Function.comp_apply, Modular.halfState_data] at hh hi
  exact hh.trans hi.symm

/-- The selected accumulator receives the exact reduced product plus its prior value. -/
theorem modmult_half_value {m n M C a y : Nat} (r : ModularMultiplyLayout m n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a y) :
    read r.outputWord ((modmult_half r M C).eval x) = (C*a+y)%M := by
  have hh := modmult_half_correct (C := C) r ha hM0 hM hy x hx
  unfold read
  have hv : (modmult_half r M C).eval x ∘ r.outputWord = Register.ofNatLE n ((C*a+y)%M) := by
    funext i
    have hi := congrFun hh
      (Modular.accumulatorWire n ⟨i.val, by have := i.isLt; simp [Modular.width]; omega⟩)
    simpa [ModularMultiplyLayout.outputWord, Function.comp_apply] using hi
  rw [hv, Register.toBitVecLE_ofNatLE, Nat.mod_eq_of_lt ((Nat.mod_lt _ hM0).trans hM)]

/-- Every placed coordinate outside the data and low accumulator words is zero,
including both accumulator padding bits. -/
theorem modmult_half_scratch {m n M C a y : Nat} (r : ModularMultiplyLayout m n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a y)
    (q : Fin (Modular.total n)) (hn : n ≤ q.val)
    (hacc : q.val < Modular.accumulatorStart n ∨ Modular.accumulatorStart n+n ≤ q.val) :
    (modmult_half r M C).eval x (r.wire q) = false := by
  have hh := congrFun (modmult_half_correct (C := C) r ha hM0 hM hy x hx) q
  simp only [Function.comp_apply, Modular.halfState, Nat.not_lt.mpr hn, ite_false] at hh
  rcases hacc with hlow | hhigh
  · simpa only [show ¬ Modular.accumulatorStart n ≤ q.val from by omega,
      false_and, ite_false] using hh
  · by_cases hq : Modular.accumulatorStart n ≤ q.val ∧
        q.val < Modular.accumulatorStart n+Modular.width n
    · rw [ite_eq_left hq, Nat.testBit_lt_two_pow] at hh
      · exact hh
      · exact ((Nat.mod_lt _ hM0).trans hM).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))
    · simpa only [hq, ite_false] using hh

/-- The emitted native list includes every load, controlled addition and unload. -/
def modmult_halfNative {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    SymbolicNative.Circuit m :=
  (modmult_half r M C).compileSymbolicOptimized (modmult_half_valid r M C)

theorem modmult_halfNative_basis {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat)
    (x : Register m) :
    (modmult_halfNative r M C).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((modmult_half r M C).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

theorem modmult_halfNative_clean {n M C a y : Nat}
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M) :
    (modmult_halfNative (ModularMultiplyLayout.canonical n) M C).realize.matrix.val.mulVec
      (Pi.single (Modular.halfState n a y) 1) =
        Pi.single (Modular.halfState n a ((C*a+y)%M)) 1 := by
  rw [modmult_halfNative_basis]
  have hh := modmult_half_correct (C := C) (ModularMultiplyLayout.canonical n) ha hM0 hM hy
    (Modular.halfState n a y) rfl
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using congrArg
    (fun x : Register (Modular.total n) => Pi.single x (1 : ℂ)) hh

theorem modmult_halfNative_length_le {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    (modmult_halfNative r M C).length ≤
      2*Modular.width n+n*(138212*Modular.width n+975) := by
  exact (Reversible.Circuit.compileSymbolicOptimized_length_le _ _).trans (by
    simpa only [modmult_half, Reversible.Circuit.nativeBound_map] using
      Modular.nativeBound_modularSummer_le n M C)

def modsummerPrefixNative {m n : Nat} (r : ModularMultiplyLayout m n) (M C k : Nat)
    (hk : k ≤ n) : SymbolicNative.Circuit m :=
  (modsummerPrefix r M C k hk).compileSymbolicOptimized (modsummerPrefix_valid r M C k hk)

theorem modsummerPrefixNative_basis {m n : Nat} (r : ModularMultiplyLayout m n) (M C k : Nat)
    (hk : k ≤ n) (x : Register m) :
    (modsummerPrefixNative r M C k hk).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((modsummerPrefix r M C k hk).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

/-- The actual emitted prefix has the complete loaded-modulus arithmetic action. -/
theorem modsummerPrefixNative_loaded {n M C a y : Nat} (k : Nat) (hk : k ≤ n)
    (ha : a < 2^n) (hM0 : 0 < M) (hM : M < 2^n) (hy : y < M) :
    (modsummerPrefixNative (ModularMultiplyLayout.canonical n) M C k hk).realize.matrix.val.mulVec
      (Pi.single (Modular.workingState n false false a M y 0) 1) =
        Pi.single (Modular.workingState n false false a M ((C*(a%2^k)+y)%M) 0) 1 := by
  rw [modsummerPrefixNative_basis]
  have hh := modsummerPrefix_correct (C := C) (ModularMultiplyLayout.canonical n) k hk
    ha hM0 hM hy (Modular.workingState n false false a M y 0) rfl
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using congrArg
    (fun x : Register (Modular.total n) => Pi.single x (1 : ℂ)) hh

theorem modsummerPrefixNative_length_le {m n : Nat} (r : ModularMultiplyLayout m n)
    (M C k : Nat) (hk : k ≤ n) :
    (modsummerPrefixNative r M C k hk).length ≤ k*(138212*Modular.width n+975) := by
  exact (Reversible.Circuit.compileSymbolicOptimized_length_le _ _).trans (by
    simpa only [modsummerPrefix, Reversible.Circuit.nativeBound_map] using
      Modular.nativeBound_summerPrefix_le n M C k hk)

end VQO.CLArith
