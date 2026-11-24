/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.Compare
public import SQIR.Shor.Arithmetic.RippleResources
public import SQIR.Shor.RCIR.Native
public import SQIR.Shor.RCIR.Optimized

/-! # VQO classical word arithmetic

The source `CLArith.v` addresses little-endian words by variable and offset.
`AdderLayout` supplies the corresponding physical wires without imposing a
contiguous allocation. Its no-alias condition is the source freshness premise.
The implementation reuses the actual Cuccaro X/CNOT/Toffoli circuit, including
restoration of the addend and carry. Empty words execute the empty circuit.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- Read a source word in its little-endian offset order. -/
def read {m n : Nat} (word : Fin n → Fin m) (x : Register m) : Nat :=
  (Register.toBitVecLE (x ∘ word)).toNat

theorem read_eq_value {m n : Nat} (word : Fin n → Fin m) (x : Register m) :
    read word x = Ripple.value (List.ofFn word) x :=
  (Ripple.value_ofFn word x).symm

theorem read_lt {m n : Nat} (word : Fin n → Fin m) (x : Register m) :
    read word x < 2^n := by
  simpa only [read_eq_value, List.length_ofFn] using
    Ripple.value_lt (List.ofFn word) x

/-- The physical realization of two equally sized source words and one carry. -/
structure AdderLayout (m n : Nat) where
  carry : Fin m
  addend : Fin n → Fin m
  target : Fin n → Fin m

namespace AdderLayout

def pairs {m n : Nat} (r : AdderLayout m n) : List (Fin m × Fin m) :=
  List.ofFn fun i => (r.addend i, r.target i)

/-- Every source word offset and the carry occupy different wires. -/
def Valid {m n : Nat} (r : AdderLayout m n) : Prop :=
  (r.carry :: Ripple.wires r.pairs).Nodup

instance {m n : Nat} (r : AdderLayout m n) : Decidable r.Valid :=
  inferInstanceAs (Decidable (r.carry :: Ripple.wires r.pairs).Nodup)

@[simp] theorem pairs_length {m n : Nat} (r : AdderLayout m n) :
    r.pairs.length = n := List.length_ofFn

@[simp] theorem pairs_fst {m n : Nat} (r : AdderLayout m n) :
    r.pairs.map Prod.fst = List.ofFn r.addend := by
  simp [pairs, List.map_ofFn, Function.comp_def]

@[simp] theorem pairs_snd {m n : Nat} (r : AdderLayout m n) :
    r.pairs.map Prod.snd = List.ofFn r.target := by
  simp [pairs, List.map_ofFn, Function.comp_def]

theorem addend_nodup {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    (List.ofFn r.addend).Nodup := by
  simpa using h.tail.sublist (WordOps.fst_sublist_wires r.pairs)

theorem carry_not_addend {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    r.carry ∉ List.ofFn r.addend := by
  intro hc
  exact (List.nodup_cons.mp h).1
    ((WordOps.fst_sublist_wires r.pairs).subset (by simpa using hc))

theorem carry_not_target {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    r.carry ∉ List.ofFn r.target := by
  intro hc
  exact (List.nodup_cons.mp h).1
    ((WordOps.snd_sublist_wires r.pairs).subset (by simpa using hc))

theorem disjoint_words {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    List.Disjoint (List.ofFn r.addend) (List.ofFn r.target) := by
  simpa using WordOps.disjoint_fst_snd r.pairs h.tail

/-- A source control is separate from carry and all word coordinates. -/
def Fresh {m n : Nat} (r : AdderLayout m n) (q : Fin m) : Prop :=
  q ≠ r.carry ∧ (∀ i, q ≠ r.addend i) ∧ (∀ i, q ≠ r.target i)

instance {m n : Nat} (r : AdderLayout m n) (q : Fin m) : Decidable (r.Fresh q) := by
  unfold Fresh
  infer_instance

theorem fresh_not_wires {m n : Nat} (r : AdderLayout m n) (q : Fin m)
    (hq : r.Fresh q) : q ∉ Ripple.wires r.pairs := by
  simp only [Ripple.mem_wires, r.pairs_fst, r.pairs_snd, List.mem_ofFn,
    not_or, not_exists]
  exact ⟨fun i => Ne.symm (hq.2.1 i), fun i => Ne.symm (hq.2.2 i)⟩

end AdderLayout

/-- Source majority block, in its original incoming-carry/target/addend order. -/
def MAJ {m : Nat} (a b c : Fin m) : Reversible.Circuit m := Ripple.maj a b c

/-- Source unmajority block in the same operand order. -/
def UMA {m : Nat} (a b c : Fin m) : Reversible.Circuit m := Ripple.uma a b c

theorem MAJ_valid {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (MAJ a b c).Valid :=
  Ripple.valid_maj (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab)

theorem UMA_valid {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (UMA a b c).Valid :=
  Ripple.valid_uma (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab)

/-- Source `adder01`: add the first word to the second, with carry-in. -/
def adder01 {m n : Nat} (r : AdderLayout m n) : Reversible.Circuit m :=
  Ripple.adder r.carry r.pairs

theorem adder01_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    (adder01 r).Valid := Ripple.valid_adder _ _ h

/-- General-width carry-in addition, with truncation at the actual word width. -/
theorem adder01_value {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) :
    read r.target ((adder01 r).eval x) =
      (read r.addend x + read r.target x + (x r.carry).toNat) % 2^n := by
  simpa only [adder01, read_eq_value, r.pairs_fst, r.pairs_snd, r.pairs_length] using
    Ripple.adder_value r.carry r.pairs h x

theorem adder01_value_carry0 {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) (hc : x r.carry = false) :
    read r.target ((adder01 r).eval x) = (read r.addend x + read r.target x) % 2^n := by
  simpa [hc] using adder01_value r h x

/-- All coordinates outside the second source word, including scratch, are restored. -/
theorem adder01_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) (q : Fin m) (hq : ∀ i, q ≠ r.target i) :
    (adder01 r).eval x q = x q := by
  apply Ripple.adder_frame r.carry r.pairs h x q
  simpa only [r.pairs_snd, List.mem_ofFn, not_exists] using fun i => Ne.symm (hq i)

theorem adder01_fresh {m n : Nat} (r : AdderLayout m n) (q : Fin m)
    (hq : r.Fresh q) : q ∉ (adder01 r).support :=
  Ripple.adder_fresh _ _ _ hq.1 (r.fresh_not_wires q hq)

/-- Source controlled addition on an independent physical control. -/
def controlledAdder {m n : Nat} (r : AdderLayout m n) (control : Fin m) :
    Reversible.Circuit m := .controlled control (adder01 r)

theorem controlledAdder_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (hf : r.Fresh control) : (controlledAdder r control).Valid :=
  ⟨adder01_fresh r control hf, adder01_valid r h⟩

theorem controlledAdder_eval {m n : Nat} (r : AdderLayout m n) (control : Fin m)
    (x : Register m) : (controlledAdder r control).eval x =
      if x control then (adder01 r).eval x else x := rfl

theorem controlledAdder_value {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (x : Register m) (hc : x r.carry = false) :
    read r.target ((controlledAdder r control).eval x) =
      if x control then (read r.addend x + read r.target x) % 2^n else read r.target x := by
  rw [controlledAdder_eval]
  cases he : x control <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  exact adder01_value_carry0 r h x hc

theorem controlledAdder_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (x : Register m) (q : Fin m) (hq : ∀ i, q ≠ r.target i) :
    (controlledAdder r control).eval x q = x q := by
  rw [controlledAdder_eval]
  cases he : x control <;> simp [adder01_frame r h x q hq]

theorem controlledAdder_native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (hf : r.Fresh control) (x : Register m) :
    ((controlledAdder r control).compile (controlledAdder_valid r h control hf)).matrix.val.mulVec
      (Pi.single x 1) = Pi.single
        (if x control then (adder01 r).eval x else x) 1 :=
  Reversible.Circuit.compile_basis _ _ _

/-- Exact native U3/CNOT realization, with no discarded phase. -/
theorem adder01_native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) :
    ((adder01 r).compile (adder01_valid r h)).matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((adder01 r).eval x) 1 :=
  Reversible.Circuit.compile_basis _ _ _

/-- Executable exact-angle native output for the source word assignment. -/
def adder01Native {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    SymbolicNative.Circuit m := (adder01 r).compileSymbolicOptimized (adder01_valid r h)

theorem adder01Native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (x : Register m) :
    (adder01Native r h).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((adder01 r).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

theorem adder01Native_length_le {m n : Nat} (r : AdderLayout m n) (h : r.Valid) :
    (adder01Native r h).length ≤ 510*n := by
  simpa only [adder01Native, adder01, Ripple.nativeBound_adder, r.pairs_length] using
    Reversible.Circuit.compileSymbolicOptimized_length_le (adder01 r) (adder01_valid r h)

/-- Source `negator0`: bitwise complement of a word by individual X gates. -/
def negator0 {m n : Nat} (word : Fin n → Fin m) : Reversible.Circuit m :=
  WordOps.flips (List.ofFn word)

theorem negator0_valid {m n : Nat} (word : Fin n → Fin m) :
    (negator0 word).Valid := WordOps.valid_flips _

theorem negator0_value {m n : Nat} (word : Fin n → Fin m)
    (h : (List.ofFn word).Nodup) (x : Register m) :
    read word ((negator0 word).eval x) = 2^n - 1 - read word x := by
  simpa only [read_eq_value, negator0, List.length_ofFn] using
    WordOps.value_flips (List.ofFn word) h x

/-- Source `init_v`: XOR the finite representation of a classical constant into a word. -/
def init_v {m n : Nat} (word : Fin n → Fin m) (k : Nat) : Reversible.Circuit m :=
  WordOps.prepare (List.ofFn word) k

theorem init_v_valid {m n : Nat} (word : Fin n → Fin m) (k : Nat) :
    (init_v word k).Valid := WordOps.valid_prepare _ _

theorem init_v_value {m n : Nat} (word : Fin n → Fin m)
    (h : (List.ofFn word).Nodup) (x : Register m) (hx : ∀ i, x (word i) = false)
    (k : Nat) : read word ((init_v word k).eval x) = k % 2^n := by
  apply Eq.trans (read_eq_value _ _) ?_
  simpa only [init_v, List.length_ofFn] using
    WordOps.value_prepare_zero (List.ofFn word) h x (by simpa using hx) k

/-- Add a constant using a clean addend word, then unprepare that whole word. -/
def constantAdder {m n : Nat} (r : AdderLayout m n) (k : Nat) : Reversible.Circuit m :=
  .seq (init_v r.addend k) (.seq (adder01 r) (init_v r.addend k).inverse)

theorem constantAdder_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid) (k : Nat) :
    (constantAdder r k).Valid :=
  ⟨init_v_valid _ _, adder01_valid _ h,
    (Reversible.Circuit.valid_inverse _).mpr (init_v_valid _ _)⟩

/-- A preparation circuit acts independently on every coordinate. -/
theorem prepare_inverse_congr {m : Nat} (qs : List (Fin m)) (k : Nat)
    (x y : Register m) (q : Fin m) (hxy : x q = y q) :
    (WordOps.prepare qs k).inverse.eval x q =
      (WordOps.prepare qs k).inverse.eval y q := by
  induction qs generalizing k x y with
  | nil => exact hxy
  | cons t qs ih =>
    simp only [WordOps.prepare, Reversible.Circuit.inverse, Reversible.Circuit.eval]
    cases hk : k.testBit 0
    · simpa [hk, Reversible.Circuit.inverse, Reversible.Circuit.eval] using
        ih (k/2) x y hxy
    · have hh := ih (k/2) x y hxy
      by_cases hqt : q = t
      · subst q
        simp [Reversible.Circuit.inverse, Reversible.Circuit.eval, hh]
      · simp [Reversible.Circuit.inverse, Reversible.Circuit.eval, hqt, hh]

theorem constantAdder_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (k : Nat) (x : Register m) (q : Fin m) (hq : ∀ i, q ≠ r.target i) :
    (constantAdder r k).eval x q = x q := by
  let p := init_v r.addend k
  change p.inverse.eval ((adder01 r).eval (p.eval x)) q = x q
  calc
    _ = p.inverse.eval (p.eval x) q :=
      prepare_inverse_congr (List.ofFn r.addend) k _ _ q
        (adder01_frame r h (p.eval x) q hq)
    _ = x q := congrFun (Reversible.Circuit.eval_inverse p (init_v_valid _ _) x) q

/-- The auxiliary constant word and carry are returned to their input states. -/
theorem constantAdder_value {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (k : Nat) (x : Register m) (hc : x r.carry = false)
    (ha : ∀ i, x (r.addend i) = false) :
    read r.target ((constantAdder r k).eval x) =
      (k + read r.target x) % 2^n := by
  let p := init_v r.addend k
  have pfresh (q : Fin m) (hq : q ∉ List.ofFn r.addend) : q ∉ p.support := by
    intro hp
    exact hq (by simpa only [List.mem_toFinset] using WordOps.support_prepare _ _ hp)
  have htarget : ∀ q ∈ List.ofFn r.target, q ∉ p.support := by
    intro q hq
    exact pfresh q (fun ha => List.disjoint_left.mp (r.disjoint_words h) ha hq)
  have hpc : p.eval x r.carry = false := by
    rw [Reversible.Circuit.eval_fresh p x r.carry (pfresh _ (r.carry_not_addend h)), hc]
  have htarget_value : read r.target (p.eval x) = read r.target x := by
    exact (read_eq_value _ _).trans ((WordOps.value_fresh p _ x htarget).trans
      (read_eq_value _ _).symm)
  have htarget_inverse (z : Register m) :
      read r.target (p.inverse.eval z) = read r.target z := by
    rw [read_eq_value, read_eq_value]
    apply WordOps.value_fresh
    intro q hq
    simpa only [Reversible.Circuit.support_inverse] using htarget q hq
  change read r.target (p.inverse.eval ((adder01 r).eval (p.eval x))) = _
  rw [htarget_inverse, adder01_value_carry0 r h _ hpc,
    init_v_value _ (r.addend_nodup h) x ha k, htarget_value]
  exact Nat.mod_add_mod _ _ _

theorem constantAdder_native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (k : Nat) (x : Register m) :
    ((constantAdder r k).compile (constantAdder_valid r h k)).matrix.val.mulVec
      (Pi.single x 1) = Pi.single ((constantAdder r k).eval x) 1 :=
  Reversible.Circuit.compile_basis _ _ _

/-- Executable native synthesis also includes the constant preparation and cleanup. -/
def constantAdderNative {m n : Nat} (r : AdderLayout m n) (h : r.Valid) (k : Nat) :
    SymbolicNative.Circuit m :=
  (constantAdder r k).compileSymbolicOptimized (constantAdder_valid r h k)

theorem constantAdderNative_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (k : Nat) (x : Register m) :
    (constantAdderNative r h k).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((constantAdder r k).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

theorem constantAdder_fresh {m n : Nat} (r : AdderLayout m n) (k : Nat) (q : Fin m)
    (hq : r.Fresh q) : q ∉ (constantAdder r k).support := by
  have hp : q ∉ (init_v r.addend k).support := by
    intro hp
    have hh := WordOps.support_prepare (List.ofFn r.addend) k hp
    have hn : q ∉ List.ofFn r.addend := by
      simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hq.2.1 i)
    exact hn (by simpa only [List.mem_toFinset] using hh)
  simpa only [constantAdder, Reversible.Circuit.support,
    Reversible.Circuit.support_inverse, Finset.mem_union, not_or] using
    And.intro hp (And.intro (adder01_fresh r q hq) hp)

/-- Source `one_cl_cu_adder`: controlled load/add/unload of a classical constant. -/
def one_cl_cu_adder {m n : Nat} (r : AdderLayout m n) (control : Fin m) (k : Nat) :
    Reversible.Circuit m := .controlled control (constantAdder r k)

theorem one_cl_cu_adder_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (hf : r.Fresh control) (k : Nat) :
    (one_cl_cu_adder r control k).Valid :=
  ⟨constantAdder_fresh r k control hf, constantAdder_valid r h k⟩

theorem one_cl_cu_adder_eval {m n : Nat} (r : AdderLayout m n) (control : Fin m)
    (k : Nat) (x : Register m) : (one_cl_cu_adder r control k).eval x =
      if x control then (constantAdder r k).eval x else x := rfl

theorem one_cl_cu_adder_value {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (k : Nat) (x : Register m) (hc : x r.carry = false)
    (ha : ∀ i, x (r.addend i) = false) :
    read r.target ((one_cl_cu_adder r control k).eval x) =
      if x control then (k + read r.target x) % 2^n else read r.target x := by
  rw [one_cl_cu_adder_eval]
  cases he : x control <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  exact constantAdder_value r h k x hc ha

theorem one_cl_cu_adder_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (k : Nat) (x : Register m) (q : Fin m) (hq : ∀ i, q ≠ r.target i) :
    (one_cl_cu_adder r control k).eval x q = x q := by
  rw [one_cl_cu_adder_eval]
  cases he : x control <;> simp [constantAdder_frame r h k x q hq]

theorem one_cl_cu_adder_native_basis {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (control : Fin m) (hf : r.Fresh control) (k : Nat) (x : Register m) :
    ((one_cl_cu_adder r control k).compile
      (one_cl_cu_adder_valid r h control hf k)).matrix.val.mulVec (Pi.single x 1) =
        Pi.single (if x control then (constantAdder r k).eval x else x) 1 :=
  Reversible.Circuit.compile_basis _ _ _

end VQO.CLArith
