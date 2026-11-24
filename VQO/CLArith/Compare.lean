/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.CLArith.Adder

/-! # Source comparison polarity and subtraction

Source `comparator01` toggles its flag precisely when the first word is greater
than the second. Shor's comparator toggles on `≤`; the additional actual X gate
below implements the complementary predicate even for a dirty output flag.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- Source `subtractor01`: two's-complement subtraction into the second word. -/
def subtractor01 {m n : Nat} (r : AdderLayout m n) : Reversible.Circuit m :=
  Compare.subtractor r.carry r.pairs

theorem subtractor01_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    (subtractor01 r).Valid := Compare.valid_subtractor _ _ h

theorem subtractor01_value {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) (hc : x r.carry = false) :
    read r.target ((subtractor01 r).eval x) =
      (read r.target x + 2^n - read r.addend x) % 2^n := by
  simpa only [subtractor01, read_eq_value, r.pairs_fst, r.pairs_snd, r.pairs_length] using
    Compare.subtractor_value r.carry r.pairs h x hc

theorem subtractor01_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) (q : Fin m) (hq : ∀ i, q ≠ r.target i) :
    (subtractor01 r).eval x q = x q := by
  apply Compare.subtractor_frame r.carry r.pairs h x q
  simpa only [r.pairs_snd, List.mem_ofFn, not_exists] using fun i => Ne.symm (hq i)

theorem subtractor01_native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) :
    ((subtractor01 r).compile (subtractor01_valid r h)).matrix.val.mulVec
      (Pi.single x 1) = Pi.single ((subtractor01 r).eval x) 1 :=
  Reversible.Circuit.compile_basis _ _ _

/-- Fresh output flag, scratch carry and the two source words. -/
def ComparatorValid {m n : Nat} (r : AdderLayout m n) (flag : Fin m) : Prop :=
  (flag :: r.carry :: Ripple.wires r.pairs).Nodup

instance {m n : Nat} (r : AdderLayout m n) (flag : Fin m) :
    Decidable (ComparatorValid r flag) :=
  inferInstanceAs (Decidable (flag :: r.carry :: Ripple.wires r.pairs).Nodup)

/-- Source strict-greater comparator, with an arbitrary initial flag. -/
def comparator01 {m n : Nat} (r : AdderLayout m n) (flag : Fin m) : Reversible.Circuit m :=
  .seq (Compare.comparator r.carry flag r.pairs) (.x flag)

theorem comparator01_valid {m n : Nat} (r : AdderLayout m n) (flag : Fin m)
    (h : ComparatorValid r flag) : (comparator01 r flag).Valid :=
  ⟨Compare.valid_comparator _ _ _ h, trivial⟩

/-- Strict comparison, including equality and dirty-flag behavior. -/
theorem comparator01_eval {m n : Nat} (r : AdderLayout m n) (flag : Fin m)
    (h : ComparatorValid r flag) (x : Register m) (hc : x r.carry = false) :
    (comparator01 r flag).eval x = Function.update x flag
      (x flag ^^ decide (read r.addend x > read r.target x)) := by
  rw [comparator01, Reversible.Circuit.eval,
    Compare.comparator_eval r.carry flag r.pairs h x hc]
  simp only [Reversible.Circuit.eval, Function.update_self, Function.update_idem,
    r.pairs_fst, r.pairs_snd, ← read_eq_value]
  congr 1
  by_cases hle : read r.addend x ≤ read r.target x
  · have hgt : ¬read r.addend x > read r.target x := by omega
    cases hf : x flag <;> simp [hle, hgt]
  · have hgt : read r.addend x > read r.target x := by omega
    cases hf : x flag <;> simp [hle, hgt]

/-- Both words and carry are restored, including every unused ambient wire. -/
theorem comparator01_frame {m n : Nat} (r : AdderLayout m n) (flag : Fin m)
    (h : ComparatorValid r flag) (x : Register m) (hc : x r.carry = false)
    (q : Fin m) (hq : q ≠ flag) : (comparator01 r flag).eval x q = x q := by
  rw [comparator01_eval r flag h x hc, Function.update_of_ne hq]

theorem comparator01_native_basis {m n : Nat} (r : AdderLayout m n) (flag : Fin m)
    (h : ComparatorValid r flag) (x : Register m) (hc : x r.carry = false) :
    ((comparator01 r flag).compile (comparator01_valid r flag h)).matrix.val.mulVec
      (Pi.single x 1) = Pi.single (Function.update x flag
        (x flag ^^ decide (read r.addend x > read r.target x))) 1 := by
  rw [Reversible.Circuit.compile_basis, comparator01_eval r flag h x hc]

def subtractor01Native {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    SymbolicNative.Circuit m :=
  (subtractor01 r).compileSymbolicOptimized (subtractor01_valid r h)

theorem subtractor01Native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) :
    (subtractor01Native r h).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((subtractor01 r).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

def comparator01Native {m n : Nat} (r : AdderLayout m n) (flag : Fin m)
    (h : ComparatorValid r flag) : SymbolicNative.Circuit m :=
  (comparator01 r flag).compileSymbolicOptimized (comparator01_valid r flag h)

theorem comparator01Native_basis {m n : Nat} (r : AdderLayout m n) (flag : Fin m)
    (h : ComparatorValid r flag) (x : Register m) (hc : x r.carry = false) :
    (comparator01Native r flag h).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single (Function.update x flag
        (x flag ^^ decide (read r.addend x > read r.target x))) 1 := by
  rw [comparator01Native, Reversible.Circuit.compileSymbolicOptimized_basis,
    comparator01_eval r flag h x hc]

end VQO.CLArith
