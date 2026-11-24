/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.CLArith.Adder
public import SQIR.Shor.Arithmetic.ModularAddResources
public import SQIR.Shor.Arithmetic.ModularMultiplyResources

/-! # Classical modular arithmetic adapters

`modadder21` names the source operation: its target receives the modular sum
and its addend, modulus, carry and comparison flag are restored. The physical
words are explicit little-endian views of an arbitrary finite register.

The clean multiplier reuses the proved Shor compute/swap/uncompute construction.
Its inverse is computed by the existing Euclidean `inverseMod`, and its layout
uses `4*n+8` wires with three padded arithmetic words. This intentionally replaces
the source's supplied inverse, mutable doubling history and `4*n+1` layout.
The injective placement records every wire of that implementation in a caller's
register, so the complete scratch result and all outside spectators are explicit.
`modmultInPlace` retains the Shor input/output word. Source `modmult` additionally
swaps the live words: it clears its input and puts the product in its output word.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- Source-oriented modular-add words, with the adder's target updated in place. -/
structure ModularAddLayout (m n : Nat) where
  adder : AdderLayout m n
  modulus : Fin n → Fin m
  flag : Fin m

namespace ModularAddLayout

/-- The modulus is compared with, and subtracted from, the same physical target. -/
def modulusPairs {m n : Nat} (r : ModularAddLayout m n) : List (Fin m × Fin m) :=
  List.ofFn fun i => (r.modulus i, r.adder.target i)

/-- Distinct flags and word coordinates for each actual arithmetic primitive. -/
def Valid {m n : Nat} (r : ModularAddLayout m n) : Prop :=
  (r.flag :: r.adder.carry :: Ripple.wires r.adder.pairs).Nodup ∧
    (r.flag :: r.adder.carry :: Ripple.wires r.modulusPairs).Nodup

instance {m n : Nat} (r : ModularAddLayout m n) : Decidable r.Valid := by
  unfold Valid
  infer_instance

@[simp] theorem modulusPairs_fst {m n : Nat} (r : ModularAddLayout m n) :
    r.modulusPairs.map Prod.fst = List.ofFn r.modulus := by
  simp [modulusPairs, List.map_ofFn, Function.comp_def]

@[simp] theorem modulusPairs_snd {m n : Nat} (r : ModularAddLayout m n) :
    r.modulusPairs.map Prod.snd = List.ofFn r.adder.target := by
  simp [modulusPairs, List.map_ofFn, Function.comp_def]

@[simp] theorem modulusPairs_length {m n : Nat} (r : ModularAddLayout m n) :
    r.modulusPairs.length = n := by simp [modulusPairs]

end ModularAddLayout

/-- Actual ripple add, compare, controlled subtract and comparison cleanup. -/
def modadder21 {m n : Nat} (r : ModularAddLayout m n) : Reversible.Circuit m :=
  ModularAdd.circuit r.adder.carry r.flag r.adder.pairs r.modulusPairs

theorem valid_modadder21 {m n : Nat} (r : ModularAddLayout m n) (hr : r.Valid) :
    (modadder21 r).Valid :=
  ModularAdd.valid _ _ _ _ hr.1 hr.2

/-- Arbitrary-width modular addition, including the complete restoration frame.
The capacity premise prevents the nonmodular addition from overflowing. -/
theorem modadder21_correct {m n : Nat} (r : ModularAddLayout m n) (hr : r.Valid)
    (x : Register m) (hc : x r.adder.carry = false) (hf : x r.flag = false)
    (ha : read r.adder.addend x < read r.modulus x)
    (hb : read r.adder.target x < read r.modulus x)
    (hfit : 2 * read r.modulus x ≤ 2^n) :
    (∀ q, q ∉ List.ofFn r.adder.target → (modadder21 r).eval x q = x q) ∧
      read r.adder.target ((modadder21 r).eval x) =
        (read r.adder.addend x + read r.adder.target x) % read r.modulus x := by
  have hh := ModularAdd.correct r.adder.carry r.flag r.adder.pairs r.modulusPairs
    hr.1 hr.2 (by simp) x hc hf
    (by simpa only [r.adder.pairs_fst, r.modulusPairs_fst, ← read_eq_value] using ha)
    (by simpa only [r.adder.pairs_snd, r.modulusPairs_fst, ← read_eq_value] using hb)
    (by simpa only [r.modulusPairs_fst, r.adder.pairs_length, ← read_eq_value] using hfit)
  simpa only [modadder21, r.adder.pairs_fst, r.adder.pairs_snd, r.modulusPairs_fst,
    ← read_eq_value] using hh

/-- The executable exact-angle native list emitted for this physical VQO layout. -/
def modadder21Native {m n : Nat} (r : ModularAddLayout m n) (hr : r.Valid) :
    SymbolicNative.Circuit m :=
  (modadder21 r).compileSymbolicOptimized (valid_modadder21 r hr)

/-- Exact basis-state bridge for the emitted native list, with no phase quotient. -/
theorem modadder21Native_basis {m n : Nat} (r : ModularAddLayout m n) (hr : r.Valid)
    (x : Register m) :
    (modadder21Native r hr).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((modadder21 r).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ x

theorem modadder21Native_length_le {m n : Nat} (r : ModularAddLayout m n) (hr : r.Valid) :
    (modadder21Native r hr).length ≤ 9214*n+65 := by
  have hh := Reversible.Circuit.compileSymbolicOptimized_length_le
    (modadder21 r) (valid_modadder21 r hr)
  have hb : (modadder21 r).nativeBound = 9214*n+65 := by
    simpa only [modadder21, r.adder.pairs_length] using
      ModularAdd.nativeBound_circuit_of_length_eq r.adder.carry r.flag
        r.adder.pairs r.modulusPairs (by simp)
  simpa only [modadder21Native, hb] using hh

/-- An explicit placement of every data and scratch wire of the clean multiplier. -/
structure ModularMultiplyLayout (m n : Nat) where
  wire : Fin (Modular.total n) → Fin m
  injective : Function.Injective wire

/-- The standalone layout before placement inside a larger VQO register. -/
def ModularMultiplyLayout.canonical (n : Nat) : ModularMultiplyLayout (Modular.total n) n :=
  ⟨id, Function.injective_id⟩

/-- Clean in-place modular multiplication with a computed inverse.
Every gate of the actual construction is retained by the placement map. -/
def modmultInPlace {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    Reversible.Circuit m :=
  (Modular.modularMultiplyLE n M C).map r.wire

theorem valid_modmultInPlace {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    (modmultInPlace r M C).Valid :=
  Reversible.Circuit.valid_map r.wire r.injective _ (Modular.valid_modularMultiplyLE _ _ _)

/-- The whole placed workspace returns clean; the data becomes `(C*a)%M`. -/
theorem modmultInPlace_correct {m n M C a : Nat} (r : ModularMultiplyLayout m n)
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a 0) :
    (modmultInPlace r M C).eval x ∘ r.wire = Modular.halfState n ((C*a)%M) 0 := by
  rw [modmultInPlace, Reversible.Circuit.eval_map r.wire r.injective, hx]
  exact Modular.eval_modularMultiplyLE hM hwidth hC ha

/-- Spectators outside the full physical placement retain arbitrary dirty values. -/
theorem modmultInPlace_frame {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat)
    (x : Register m) (q : Fin m) (hq : q ∉ Set.range r.wire) :
    (modmultInPlace r M C).eval x q = x q := by
  apply Reversible.Circuit.eval_map_fresh
  intro hh
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hh
  exact hq ⟨p, hp⟩

/-- Explicit little-endian integer result on the source data register. -/
theorem modmultInPlace_value {m n M C a : Nat} (r : ModularMultiplyLayout m n)
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a 0) :
    read (r.wire ∘ Modular.dataWire n) ((modmultInPlace r M C).eval x) = (C*a)%M := by
  have hh := modmultInPlace_correct r hM hwidth hC ha x hx
  unfold read
  have hv : (modmultInPlace r M C).eval x ∘ (r.wire ∘ Modular.dataWire n) =
      Register.ofNatLE n ((C*a)%M) := by
    funext i
    have hi := congrFun hh (Modular.dataWire n i)
    simpa [Function.comp_apply] using hi
  rw [hv, Register.toBitVecLE_ofNatLE, Nat.mod_eq_of_lt
    ((Nat.mod_lt _ (by omega : 0 < M)).trans hwidth)]

/-- Every placed scratch coordinate is restored, including all padding bits. -/
theorem modmultInPlace_scratch {m n M C a : Nat} (r : ModularMultiplyLayout m n)
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a 0)
    (i : Fin (Modular.workspace n)) :
    (modmultInPlace r M C).eval x (r.wire (i.natAdd n)) = false := by
  have hh := congrFun (modmultInPlace_correct r hM hwidth hC ha x hx) (i.natAdd n)
  simpa [Function.comp_apply, Modular.halfState] using hh

/-- Executable native instructions for the actual placed multiplier. -/
def modmultInPlaceNative {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    SymbolicNative.Circuit m :=
  (modmultInPlace r M C).compileSymbolicOptimized (valid_modmultInPlace r M C)

/-- Native realization agrees exactly on all Boolean inputs. -/
theorem modmultInPlaceNative_basis {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat)
    (x : Register m) :
    (modmultInPlaceNative r M C).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((modmultInPlace r M C).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ x

/-- The actual emitted standalone multiplier has the complete clean basis action. -/
theorem modmultInPlaceNative_clean {n M C a : Nat}
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M) :
    (modmultInPlaceNative (ModularMultiplyLayout.canonical n) M C).realize.matrix.val.mulVec
        (Pi.single (Modular.halfState n a 0) 1) =
      Pi.single (Modular.halfState n ((C*a)%M) 0) 1 := by
  rw [modmultInPlaceNative_basis]
  have hh := modmultInPlace_correct (ModularMultiplyLayout.canonical n) hM hwidth hC ha
    (Modular.halfState n a 0) rfl
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using congrArg
    (fun x : Register (Modular.total n) => Pi.single x (1 : ℂ)) hh

/-- The resource bound counts the actual emitted one-qubit/CNOT instruction list. -/
theorem modmultInPlaceNative_length_le {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    (modmultInPlaceNative r M C).length ≤ Modular.multiplierBound n := by
  have hc := Reversible.Circuit.compileSymbolicOptimized_length_le
    (modmultInPlace r M C) (valid_modmultInPlace r M C)
  have hb := Modular.nativeBound_modularMultiply_le n M C
  have hb' : (modmultInPlace r M C).nativeBound ≤ Modular.multiplierBound n := by
    simpa only [modmultInPlace, Modular.modularMultiply, Reversible.Circuit.nativeBound_map] using hb
  exact hc.trans hb'

/-- The source's output word is the low `n` coordinates of the accumulator. -/
def ModularMultiplyLayout.outputWord {m n : Nat} (r : ModularMultiplyLayout m n) :
    Fin n → Fin m := fun i =>
  r.wire (Modular.accumulatorWire n ⟨i.val, by have := i.isLt; simp [Modular.width]; omega⟩)

/-- Source `modmult`: clear the input and transfer its modular product to the
initially zero output word. The final physical exchange is part of the circuit. -/
def modmult {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    Reversible.Circuit m :=
  (Reversible.Circuit.seq (Modular.modularMultiplyLE n M C) (Modular.swapData n)).map r.wire

theorem valid_modmult {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    (modmult r M C).Valid := by
  apply Reversible.Circuit.valid_map r.wire r.injective
  exact ⟨Modular.valid_modularMultiplyLE _ _ _, Modular.valid_swapData _⟩

/-- Complete source input/output behavior, including every flag, constant and
padding coordinate of the actual physical implementation. -/
theorem modmult_correct {m n M C a : Nat} (r : ModularMultiplyLayout m n)
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a 0) :
    (modmult r M C).eval x ∘ r.wire = Modular.halfState n 0 ((C*a)%M) := by
  rw [modmult, Reversible.Circuit.eval_map r.wire r.injective, hx,
    Reversible.Circuit.eval, Modular.eval_modularMultiplyLE hM hwidth hC ha]
  exact Modular.eval_swapData_halfState
    ((Nat.mod_lt _ (by omega : 0 < M)).trans hwidth) (by positivity)

theorem modmult_frame {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat)
    (x : Register m) (q : Fin m) (hq : q ∉ Set.range r.wire) :
    (modmult r M C).eval x q = x q := by
  apply Reversible.Circuit.eval_map_fresh
  intro hh
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hh
  exact hq ⟨p, hp⟩

/-- The source output register holds the exact reduced product. -/
theorem modmult_value {m n M C a : Nat} (r : ModularMultiplyLayout m n)
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a 0) :
    read r.outputWord ((modmult r M C).eval x) = (C*a)%M := by
  have hh := modmult_correct r hM hwidth hC ha x hx
  unfold read
  have hv : (modmult r M C).eval x ∘ r.outputWord = Register.ofNatLE n ((C*a)%M) := by
    funext i
    have hi := congrFun hh
      (Modular.accumulatorWire n ⟨i.val, by have := i.isLt; simp [Modular.width]; omega⟩)
    simpa [ModularMultiplyLayout.outputWord, Function.comp_apply] using hi
  rw [hv, Register.toBitVecLE_ofNatLE, Nat.mod_eq_of_lt
    ((Nat.mod_lt _ (by omega : 0 < M)).trans hwidth)]

/-- Every coordinate of the old source input is cleared. -/
theorem modmult_input_zero {m n M C a : Nat} (r : ModularMultiplyLayout m n)
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M)
    (x : Register m) (hx : x ∘ r.wire = Modular.halfState n a 0) (i : Fin n) :
    (modmult r M C).eval x (r.wire (Modular.dataWire n i)) = false := by
  have hh := congrFun (modmult_correct r hM hwidth hC ha x hx) (Modular.dataWire n i)
  simpa [Function.comp_apply] using hh

/-- The actual source-style circuit is emitted as exact native instructions. -/
def modmultNative {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    SymbolicNative.Circuit m :=
  (modmult r M C).compileSymbolicOptimized (valid_modmult r M C)

theorem modmultNative_basis {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat)
    (x : Register m) :
    (modmultNative r M C).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((modmult r M C).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ x

/-- Native source behavior, including the zeroed old input and all cleanup. -/
theorem modmultNative_clean {n M C a : Nat}
    (hM : 1 < M) (hwidth : M < 2^n) (hC : C.Coprime M) (ha : a < M) :
    (modmultNative (ModularMultiplyLayout.canonical n) M C).realize.matrix.val.mulVec
        (Pi.single (Modular.halfState n a 0) 1) =
      Pi.single (Modular.halfState n 0 ((C*a)%M)) 1 := by
  rw [modmultNative_basis]
  have hh := modmult_correct (ModularMultiplyLayout.canonical n) hM hwidth hC ha
    (Modular.halfState n a 0) rfl
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using congrArg
    (fun x : Register (Modular.total n) => Pi.single x (1 : ℂ)) hh

theorem modmultNative_length_le {m n : Nat} (r : ModularMultiplyLayout m n) (M C : Nat) :
    (modmultNative r M C).length ≤ Modular.multiplierBound n + 3*n := by
  have hc := Reversible.Circuit.compileSymbolicOptimized_length_le
    (modmult r M C) (valid_modmult r M C)
  have hb := Modular.nativeBound_modularMultiply_le n M C
  have hb' : (Modular.modularMultiplyLE n M C).nativeBound ≤ Modular.multiplierBound n := by
    simpa only [Modular.modularMultiply, Reversible.Circuit.nativeBound_map] using hb
  have h := Nat.add_le_add_right hb' (3*n)
  exact hc.trans (by simpa only [modmult, Reversible.Circuit.nativeBound_map,
    Reversible.Circuit.nativeBound, Modular.nativeBound_swapData] using h)

end VQO.CLArith
