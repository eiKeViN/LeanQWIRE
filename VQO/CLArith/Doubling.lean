/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.CLArith.Compare
public import SQIR.Shor.Arithmetic.ModularAddResources

/-! # Classical source doubling and modular doubling

`doubler1` realizes the source cyclic left shift with adjacent physical SWAPs.
It multiplies the little-endian integer by two when the old high bit is zero.
`moddoubler01` then conditionally subtracts its preserved modulus and retains
the source history bit `M ≤ 2*x`; that bit is deliberately not cleaned here.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- Rotate the final `k+1` coordinates by one, using reverse-order adjacent swaps. -/
def leftShiftPrefix {m n : Nat} (word : Fin n → Fin m) :
    (k : Nat) → k < n → Reversible.Circuit m
  | 0, _ => .skip
  | k+1, hk => .seq (leftShiftPrefix word k (by omega))
      (.swap (word ⟨n-k-2, by omega⟩) (word ⟨n-k-1, by omega⟩))

theorem leftShiftPrefix_valid {m n : Nat} (word : Fin n → Fin m) (k : Nat) (hk : k<n) :
    (leftShiftPrefix word k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih (by omega), trivial⟩

theorem leftShiftPrefix_fresh {m n : Nat} (word : Fin n → Fin m) (k : Nat) (hk : k<n)
    (q : Fin m) (hq : ∀ i, q ≠ word i) : q ∉ (leftShiftPrefix word k hk).support := by
  induction k with
  | zero => simp [leftShiftPrefix, Reversible.Circuit.support]
  | succ k ih =>
    simp only [leftShiftPrefix, Reversible.Circuit.support, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ih (by omega), hq _, hq _⟩

/-- Exact bit movement of every partial SWAP network. -/
theorem leftShiftPrefix_eval {m n : Nat} (word : Fin n → Fin m)
    (hinj : Function.Injective word) (k : Nat) (hk : k<n) (x : Register m) (i : Fin n) :
    (leftShiftPrefix word k hk).eval x (word i) =
      if i.val < n-k-1 then x (word i)
      else if i.val = n-k-1 then x (word ⟨n-1, by omega⟩)
      else x (word ⟨i.val-1, by omega⟩) := by
  induction k generalizing i with
  | zero =>
    simp only [leftShiftPrefix, Reversible.Circuit.eval, Nat.sub_zero]
    split
    · rfl
    · split
      · congr 2; apply Fin.ext; omega
      · omega
  | succ k ih =>
    change (Reversible.Circuit.swap (word ⟨n-k-2, by omega⟩)
      (word ⟨n-k-1, by omega⟩)).eval ((leftShiftPrefix word k (by omega)).eval x) (word i) = _
    simp only [Reversible.Circuit.eval, hinj.eq_iff, Fin.ext_iff]
    split
    · rename_i hia
      rw [ih (by omega) ⟨n-k-1, by omega⟩]
      simp only [Nat.lt_irrefl, ite_false, ite_true]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rename_i hia
      split
      · rename_i hib
        rw [ih (by omega) ⟨n-k-2, by omega⟩,
          ite_eq_left (show (⟨n-k-2, by omega⟩ : Fin n).val < n-k-1 from by
            change n-k-2<n-k-1; omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 2
        apply Fin.ext
        change n-k-2=i.val-1
        omega
      · rw [ih (by omega) i]
        split_ifs <;> first | omega | rfl

/-- Source cyclic left shift; the empty word has the empty circuit. -/
def doubler1 {m n : Nat} (word : Fin n → Fin m) : Reversible.Circuit m :=
  if h : 0<n then leftShiftPrefix word (n-1) (by omega) else .skip

theorem doubler1_valid {m n : Nat} (word : Fin n → Fin m) : (doubler1 word).Valid := by
  unfold doubler1
  split
  · exact leftShiftPrefix_valid _ _ _
  · trivial

theorem doubler1_fresh {m n : Nat} (word : Fin n → Fin m) (q : Fin m)
    (hq : ∀ i, q ≠ word i) : q ∉ (doubler1 word).support := by
  unfold doubler1
  split
  · exact leftShiftPrefix_fresh _ _ _ q hq
  · simp [Reversible.Circuit.support]

theorem doubler1_frame {m n : Nat} (word : Fin n → Fin m) (x : Register m) (q : Fin m)
    (hq : ∀ i, q ≠ word i) : (doubler1 word).eval x q = x q :=
  Reversible.Circuit.eval_fresh _ _ _ (doubler1_fresh word q hq)

/-- The high coordinate wraps into coordinate zero, with all other bits shifted up. -/
theorem doubler1_eval {m n : Nat} (word : Fin n → Fin m)
    (hinj : Function.Injective word) (hn : 0<n) (x : Register m) (i : Fin n) :
    (doubler1 word).eval x (word i) =
      if i.val = 0 then x (word ⟨n-1, by omega⟩)
      else x (word ⟨i.val-1, by omega⟩) := by
  rw [doubler1, dite_eq_left hn, leftShiftPrefix_eval word hinj]
  have hb : n-(n-1)-1=0 := by omega
  simp only [hb, Nat.not_lt_zero, ite_false]

/-- Exact arithmetic doubling on the source high-zero domain. -/
theorem doubler1_value {m n : Nat} (word : Fin n → Fin m)
    (hinj : Function.Injective word) (hn : 0<n) (x : Register m)
    (hx : read word x < 2^(n-1)) :
    read word ((doubler1 word).eval x) = 2*read word x := by
  have hbits : x ∘ word = Register.ofNatLE n (read word x) :=
    (Register.ofNatLE_toBitVecLE (x ∘ word)).symm
  have hhigh : x (word ⟨n-1, by omega⟩) = false := by
    have hh := congrFun hbits ⟨n-1, by omega⟩
    simpa only [Function.comp_apply, Register.ofNatLE_apply,
      Nat.testBit_lt_two_pow hx] using hh
  have he : (doubler1 word).eval x ∘ word = Register.ofNatLE n (2*read word x) := by
    funext i
    rw [Function.comp_apply, doubler1_eval word hinj hn, Register.ofNatLE_apply]
    have htwo : 2*read word x = 2^1*read word x := by simp
    rw [htwo, Nat.testBit_two_pow_mul]
    by_cases hi : i.val=0
    · simp [hi, hhigh]
    · have hge : 1 ≤ i.val := by omega
      rw [ite_eq_right hi]
      have hb := congrFun hbits ⟨i.val-1, by omega⟩
      simpa only [Function.comp_apply, Register.ofNatLE_apply, hge, decide_true,
        Bool.true_and] using hb
  have hp : 2^n=2*2^(n-1) := by
    have hn' : n-1+1=n := by omega
    conv_lhs => rw [← hn', Nat.pow_succ]
    omega
  unfold read
  rw [he, Register.toBitVecLE_ofNatLE, Nat.mod_eq_of_lt (by rw [hp]; omega)]
  rfl

def doubler1Native {m n : Nat} (word : Fin n → Fin m) : SymbolicNative.Circuit m :=
  (doubler1 word).compileSymbolicOptimized (doubler1_valid word)

theorem doubler1Native_basis {m n : Nat} (word : Fin n → Fin m) (x : Register m) :
    (doubler1Native word).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((doubler1 word).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

theorem leftShiftPrefix_nativeBound {m n : Nat} (word : Fin n → Fin m)
    (k : Nat) (hk : k<n) : (leftShiftPrefix word k hk).nativeBound=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [leftShiftPrefix, Reversible.Circuit.nativeBound, ih]; omega

theorem doubler1_nativeBound {m n : Nat} (word : Fin n → Fin m) :
    (doubler1 word).nativeBound=3*(n-1) := by
  unfold doubler1
  split
  · exact leftShiftPrefix_nativeBound _ _ _
  · simp_all [Reversible.Circuit.nativeBound]

theorem doubler1Native_length_le {m n : Nat} (word : Fin n → Fin m) :
    (doubler1Native word).length ≤ 3*(n-1) := by
  have hh := Reversible.Circuit.compileSymbolicOptimized_length_le
    (doubler1 word) (doubler1_valid word)
  simpa only [doubler1Native, doubler1_nativeBound] using hh

/-- The adder's first word is the modulus and its target is the doubled data. -/
structure DoublingLayout (m n : Nat) where
  arith : AdderLayout m n
  flag : Fin m

namespace DoublingLayout

def Valid {m n : Nat} (r : DoublingLayout m n) : Prop := ComparatorValid r.arith r.flag

instance {m n : Nat} (r : DoublingLayout m n) : Decidable r.Valid :=
  inferInstanceAs (Decidable (ComparatorValid r.arith r.flag))

theorem arith_valid {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid) : r.arith.Valid :=
  hr.tail

theorem flag_fresh {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid) :
    r.arith.Fresh r.flag := by
  have hf := (List.nodup_cons.mp hr).1
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact hf (by simp [h])
  · intro i hi
    apply hf
    apply List.mem_cons_of_mem
    apply (WordOps.fst_sublist_wires r.arith.pairs).subset
    rw [r.arith.pairs_fst]
    exact List.mem_ofFn.mpr ⟨i, hi.symm⟩
  · intro i hi
    apply hf
    apply List.mem_cons_of_mem
    apply (WordOps.snd_sublist_wires r.arith.pairs).subset
    rw [r.arith.pairs_snd]
    exact List.mem_ofFn.mpr ⟨i, hi.symm⟩

theorem target_injective {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid) :
    Function.Injective r.arith.target := by
  apply List.nodup_ofFn.mp
  simpa using (r.arith_valid hr).tail.sublist (WordOps.snd_sublist_wires r.arith.pairs)

end DoublingLayout

/-- Source modular doubling, retaining the comparison history bit. -/
def moddoubler01 {m n : Nat} (r : DoublingLayout m n) : Reversible.Circuit m :=
  .seq (doubler1 r.arith.target) (.seq (.x r.flag)
    (.seq (comparator01 r.arith r.flag) (.controlled r.flag (subtractor01 r.arith))))

theorem moddoubler01_valid {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid) :
    (moddoubler01 r).Valid := by
  refine ⟨doubler1_valid _, trivial, comparator01_valid _ _ hr, ?_,
    subtractor01_valid _ (r.arith_valid hr)⟩
  exact Compare.subtractor_fresh _ _ _ (r.flag_fresh hr).1
    (r.arith.fresh_not_wires _ (r.flag_fresh hr))

private theorem read_eq_of_coords {m n : Nat} (word : Fin n → Fin m)
    (x y : Register m) (h : ∀ i, x (word i) = y (word i)) : read word x = read word y := by
  unfold read
  apply congrArg (fun z : Register n => (Register.toBitVecLE z).toNat)
  funext i
  exact h i

private theorem read_update_fresh {m n : Nat} (word : Fin n → Fin m)
    (x : Register m) (q : Fin m) (b : Bool) (hq : ∀ i, q ≠ word i) :
    read word (Function.update x q b) = read word x := by
  rw [read_eq_value, read_eq_value]
  apply WordOps.value_update_fresh
  simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hq i)

/-- The source flag is the only coordinate outside the target that may change. -/
theorem moddoubler01_frame {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (x : Register m) (hc : x r.arith.carry=false) (q : Fin m)
    (hqt : ∀ i, q ≠ r.arith.target i) (hqf : q ≠ r.flag) :
    (moddoubler01 r).eval x q = x q := by
  let d := (doubler1 r.arith.target).eval x
  let e := Function.update d r.flag (!(d r.flag))
  have hdc : d r.arith.carry=false := by
    apply Eq.trans (doubler1_frame _ x _ _) hc
    intro i hi
    exact r.arith.carry_not_target (r.arith_valid hr) (List.mem_ofFn.mpr ⟨i, hi.symm⟩)
  have hec : e r.arith.carry=false := by
    rw [show e r.arith.carry=d r.arith.carry from
      Function.update_of_ne (Ne.symm (r.flag_fresh hr).1) _ _]
    exact hdc
  have hsub (s : Register m) :
      (Reversible.Circuit.controlled r.flag (subtractor01 r.arith)).eval s q = s q := by
    cases hs : s r.flag <;>
      simp [Reversible.Circuit.eval, hs, subtractor01_frame r.arith (r.arith_valid hr) s q hqt]
  change (Reversible.Circuit.controlled r.flag (subtractor01 r.arith)).eval
    ((comparator01 r.arith r.flag).eval e) q=x q
  rw [hsub, comparator01_frame r.arith r.flag hr e hec q hqf]
  exact (Function.update_of_ne hqf _ _).trans (doubler1_frame _ x q hqt)

private theorem moddoubler01_comparison {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (hn : 0<n) (x : Register m) (hc : x r.arith.carry=false) (hf : x r.flag=false)
    (hx : read r.arith.target x < 2^(n-1)) :
    (comparator01 r.arith r.flag).eval
        (Function.update ((doubler1 r.arith.target).eval x) r.flag
          (!((doubler1 r.arith.target).eval x r.flag))) =
      Function.update ((doubler1 r.arith.target).eval x) r.flag
        (decide (read r.arith.addend x ≤ 2*read r.arith.target x)) := by
  let d := (doubler1 r.arith.target).eval x
  let e := Function.update d r.flag (!(d r.flag))
  have hdc : d r.arith.carry=false := by
    apply Eq.trans (doubler1_frame _ x _ _) hc
    intro i hi
    exact r.arith.carry_not_target (r.arith_valid hr) (List.mem_ofFn.mpr ⟨i, hi.symm⟩)
  have hdf : d r.flag=false :=
    (doubler1_frame _ x _ (r.flag_fresh hr).2.2).trans hf
  have hec : e r.arith.carry=false := by
    rw [show e r.arith.carry=d r.arith.carry from
      Function.update_of_ne (Ne.symm (r.flag_fresh hr).1) _ _, hdc]
  have hef : e r.flag=true := by simp [e, hdf]
  have hmod : read r.arith.addend e = read r.arith.addend x := by
    rw [show e=Function.update d r.flag (!(d r.flag)) from rfl,
      read_update_fresh _ _ _ _ (r.flag_fresh hr).2.1]
    apply read_eq_of_coords
    intro i
    apply doubler1_frame
    intro j hj
    exact List.disjoint_left.mp (r.arith.disjoint_words (r.arith_valid hr))
      (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,hj.symm⟩)
  have hval : read r.arith.target e = 2*read r.arith.target x := by
    rw [show e=Function.update d r.flag (!(d r.flag)) from rfl,
      read_update_fresh _ _ _ _ (r.flag_fresh hr).2.2]
    exact doubler1_value _ (r.target_injective hr) hn x hx
  change (comparator01 r.arith r.flag).eval e = _
  rw [comparator01_eval r.arith r.flag hr e hec, hef, hmod, hval]
  have hb : (true ^^ decide (read r.arith.addend x > 2*read r.arith.target x)) =
      decide (read r.arith.addend x ≤ 2*read r.arith.target x) := by
    by_cases hle : read r.arith.addend x ≤ 2*read r.arith.target x
    · have hgt : ¬read r.arith.addend x > 2*read r.arith.target x := by omega
      simp [hle, hgt]
    · have hgt : read r.arith.addend x > 2*read r.arith.target x := by omega
      simp [hle, hgt]
  rw [hb]
  exact Function.update_idem _ _ _

/-- Source modular-doubling contract, including the retained reduction history. -/
theorem moddoubler01_correct {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (hn : 0<n) (x : Register m) (hc : x r.arith.carry=false) (hf : x r.flag=false)
    (hx : read r.arith.target x < read r.arith.addend x)
    (hM : read r.arith.addend x < 2^(n-1)) :
    (∀ q, (∀ i, q ≠ r.arith.target i) → q ≠ r.flag → (moddoubler01 r).eval x q=x q) ∧
      read r.arith.target ((moddoubler01 r).eval x) =
        (2*read r.arith.target x)%read r.arith.addend x ∧
      (moddoubler01 r).eval x r.flag =
        decide (read r.arith.addend x ≤ 2*read r.arith.target x) := by
  let A := read r.arith.target x
  let M := read r.arith.addend x
  let d := (doubler1 r.arith.target).eval x
  let s := Function.update d r.flag (decide (M ≤ 2*A))
  have hstage : (moddoubler01 r).eval x =
      (Reversible.Circuit.controlled r.flag (subtractor01 r.arith)).eval s := by
    change (Reversible.Circuit.controlled r.flag (subtractor01 r.arith)).eval
      ((comparator01 r.arith r.flag).eval (Function.update d r.flag (!(d r.flag)))) = _
    rw [moddoubler01_comparison r hr hn x hc hf (hx.trans hM)]
  have hsc : s r.arith.carry=false := by
    rw [show s r.arith.carry=d r.arith.carry from
      Function.update_of_ne (Ne.symm (r.flag_fresh hr).1) _ _]
    apply Eq.trans (doubler1_frame _ x _ _) hc
    intro i hi
    exact r.arith.carry_not_target (r.arith_valid hr) (List.mem_ofFn.mpr ⟨i, hi.symm⟩)
  have hsf : s r.flag=decide (M≤2*A) := Function.update_self _ _ _
  have hsM : read r.arith.addend s=M := by
    rw [show s=Function.update d r.flag (decide (M≤2*A)) from rfl,
      read_update_fresh _ _ _ _ (r.flag_fresh hr).2.1]
    apply read_eq_of_coords
    intro i
    apply doubler1_frame
    intro j hj
    exact List.disjoint_left.mp (r.arith.disjoint_words (r.arith_valid hr))
      (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,hj.symm⟩)
  have hsA : read r.arith.target s=2*A := by
    rw [show s=Function.update d r.flag (decide (M≤2*A)) from rfl,
      read_update_fresh _ _ _ _ (r.flag_fresh hr).2.2]
    exact doubler1_value _ (r.target_injective hr) hn x (hx.trans hM)
  have hpow : 2^n=2*2^(n-1) := by
    have hn' : n-1+1=n := by omega
    conv_lhs => rw [← hn', Nat.pow_succ]
    omega
  have hbound : 2*A<2^n := by dsimp [A]; rw [hpow]; omega
  refine ⟨moddoubler01_frame r hr x hc, ?_, ?_⟩
  · rw [hstage]
    change read r.arith.target (if s r.flag then (subtractor01 r.arith).eval s else s)=_
    by_cases hle : M≤2*A
    · rw [hsf, ite_eq_left (by simp [hle]), subtractor01_value r.arith (r.arith_valid hr) s hsc,
        hsA, hsM]
      have hrem : (2*A)%M=2*A-M := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by dsimp [A,M] at *; omega)]
      rw [hrem]
      have he : 2*A+2^n-M=(2*A-M)+2^n := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hsf, ite_eq_right (by simp [hle]), hsA, Nat.mod_eq_of_lt (by omega)]
  · rw [hstage]
    change (if s r.flag then (subtractor01 r.arith).eval s else s) r.flag=_
    have hsub : (subtractor01 r.arith).eval s r.flag=s r.flag :=
      subtractor01_frame r.arith (r.arith_valid hr) s _ (r.flag_fresh hr).2.2
    have hout : (if s r.flag then (subtractor01 r.arith).eval s else s) r.flag=s r.flag := by
      cases hb : s r.flag <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true, hsub]
    exact hout.trans hsf

theorem moddoubler01_value {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (hn : 0<n) (x : Register m) (hc : x r.arith.carry=false) (hf : x r.flag=false)
    (hx : read r.arith.target x < read r.arith.addend x)
    (hM : read r.arith.addend x < 2^(n-1)) :
    read r.arith.target ((moddoubler01 r).eval x) =
      (2*read r.arith.target x)%read r.arith.addend x :=
  (moddoubler01_correct r hr hn x hc hf hx hM).2.1

theorem moddoubler01_flag {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (hn : 0<n) (x : Register m) (hc : x r.arith.carry=false) (hf : x r.flag=false)
    (hx : read r.arith.target x < read r.arith.addend x)
    (hM : read r.arith.addend x < 2^(n-1)) :
    (moddoubler01 r).eval x r.flag = decide (read r.arith.addend x ≤ 2*read r.arith.target x) :=
  (moddoubler01_correct r hr hn x hc hf hx hM).2.2

/-- The carry and complete modulus word are restored even when reduction occurs. -/
theorem moddoubler01_inputs {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (x : Register m) (hc : x r.arith.carry=false) :
    (moddoubler01 r).eval x r.arith.carry=false ∧
      read r.arith.addend ((moddoubler01 r).eval x)=read r.arith.addend x := by
  constructor
  · refine (moddoubler01_frame r hr x hc _ ?_ (Ne.symm (r.flag_fresh hr).1)).trans hc
    intro i hi
    exact r.arith.carry_not_target (r.arith_valid hr) (List.mem_ofFn.mpr ⟨i,hi.symm⟩)
  · apply read_eq_of_coords
    intro i
    apply moddoubler01_frame r hr x hc
    · intro j hj
      exact List.disjoint_left.mp (r.arith.disjoint_words (r.arith_valid hr))
        (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,hj.symm⟩)
    · exact Ne.symm ((r.flag_fresh hr).2.1 i)

theorem moddoubler01_fresh {m n : Nat} (r : DoublingLayout m n) (q : Fin m)
    (hq : r.arith.Fresh q) (hqf : q ≠ r.flag) : q ∉ (moddoubler01 r).support := by
  have hd := doubler1_fresh r.arith.target q hq.2.2
  have hsub : q ∉ (subtractor01 r.arith).support :=
    Compare.subtractor_fresh _ _ _ hq.1 (r.arith.fresh_not_wires q hq)
  have hcmp : q ∉ (comparator01 r.arith r.flag).support := by
    simp only [comparator01, Reversible.Circuit.support, Finset.mem_union,
      Finset.mem_singleton, not_or]
    exact ⟨Compare.comparator_fresh _ _ _ _ hq.1 hqf (r.arith.fresh_not_wires q hq), hqf⟩
  simpa only [moddoubler01, Reversible.Circuit.support, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, not_or] using
    And.intro hd (And.intro hqf (And.intro hcmp (And.intro hqf hsub)))

def moddoubler01Native {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid) :
    SymbolicNative.Circuit m :=
  (moddoubler01 r).compileSymbolicOptimized (moddoubler01_valid r hr)

theorem moddoubler01Native_basis {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid)
    (x : Register m) :
    (moddoubler01Native r hr).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((moddoubler01 r).eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis _ _ _

/-- Every SWAP, comparator and coherent subtraction is included in the native bound. -/
theorem moddoubler01Native_length_le {m n : Nat} (r : DoublingLayout m n) (hr : r.Valid) :
    (moddoubler01Native r hr).length ≤ 3*(n-1)+8192*n+49 := by
  have hh := Reversible.Circuit.compileSymbolicOptimized_length_le
    (moddoubler01 r) (moddoubler01_valid r hr)
  have hb : (moddoubler01 r).nativeBound=3*(n-1)+8192*n+49 := by
    simp only [moddoubler01, comparator01, subtractor01, Reversible.Circuit.nativeBound,
      doubler1_nativeBound, Compare.nativeBound_comparator, Compare.nativeBound_subtractor,
      r.arith.pairs_length]
    omega
  simpa only [moddoubler01Native, hb] using hh

end VQO.CLArith
