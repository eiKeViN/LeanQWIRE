/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.CLArith.Adder

/-! # Classical products by shifted ripple additions

The source's shifted adder reads the low `n-shift` addend bits and writes the
target suffix starting at `shift`. No high bits outside that suffix are
allocated. Constant and variable products retain the source's quadratic
schoolbook construction and its little-endian wire convention.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
set_option backward.isDefEq.respectTransparency false

private theorem wires_nodup_iff {m : Nat} (ps : List (Fin m × Fin m)) :
    (Ripple.wires ps).Nodup ↔
      (ps.map Prod.fst).Nodup ∧ (ps.map Prod.snd).Nodup ∧
        List.Disjoint (ps.map Prod.fst) (ps.map Prod.snd) := by
  induction ps with
  | nil => simp [Ripple.wires]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [Ripple.wires, List.map_cons, List.nodup_cons,
      List.mem_cons, Ripple.mem_wires, ih,
      List.disjoint_cons_left, List.disjoint_cons_right]
    tauto

namespace AdderLayout

/-- Source `adder_i`: low addend coordinates paired with the shifted target suffix. -/
def shift {m n : Nat} (r : AdderLayout m n) (offset : Nat) : AdderLayout m (n-offset) where
  carry := r.carry
  addend i := r.addend ⟨i.val, by omega⟩
  target i := r.target ⟨offset+i.val, by omega⟩

theorem shift_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid) (offset : Nat) :
    (r.shift offset).Valid := by
  have hA : Function.Injective r.addend := List.nodup_ofFn.mp (r.addend_nodup h)
  have hB : Function.Injective r.target := List.nodup_ofFn.mp (by
    simpa using h.tail.sublist (WordOps.snd_sublist_wires r.pairs))
  have hAn : (List.ofFn (r.shift offset).addend).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    have hh : i.val = j.val := congrArg (fun z : Fin n => z.val) (hA hij)
    exact Fin.ext hh
  have hBn : (List.ofFn (r.shift offset).target).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    have hh := congrArg Fin.val (hB hij)
    apply Fin.ext
    dsimp [shift] at hh
    omega
  have hd : List.Disjoint (List.ofFn (r.shift offset).addend)
      (List.ofFn (r.shift offset).target) := by
    apply List.disjoint_left.mpr
    intro q ha hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hb
    apply List.disjoint_left.mp (r.disjoint_words h)
      (List.mem_ofFn.mpr ⟨⟨i.val, by omega⟩, rfl⟩)
    exact List.mem_ofFn.mpr ⟨⟨offset+j.val, by omega⟩, hj⟩
  change ((r.shift offset).carry :: Ripple.wires (r.shift offset).pairs).Nodup
  rw [List.nodup_cons]
  constructor
  · intro hc
    rcases (Ripple.mem_wires _ _).mp hc with ha | hb
    · rw [(r.shift offset).pairs_fst] at ha
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
      exact r.carry_not_addend h (List.mem_ofFn.mpr ⟨⟨i.val, by omega⟩, hi⟩)
    · rw [(r.shift offset).pairs_snd] at hb
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
      exact r.carry_not_target h
        (List.mem_ofFn.mpr ⟨⟨offset+i.val, by omega⟩, hi⟩)
  · apply (wires_nodup_iff _).mpr
    simpa only [(r.shift offset).pairs_fst, (r.shift offset).pairs_snd] using
      And.intro hAn (And.intro hBn hd)

theorem shift_fresh {m n : Nat} (r : AdderLayout m n) (q : Fin m)
    (hq : r.Fresh q) (offset : Nat) : (r.shift offset).Fresh q :=
  ⟨hq.1, fun _i => hq.2.1 _, fun _i => hq.2.2 _⟩

end AdderLayout

def adder_i {m n : Nat} (r : AdderLayout m n) (offset : Nat) : Reversible.Circuit m :=
  adder01 (r.shift offset)

theorem adder_i_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid) (offset : Nat) :
    (adder_i r offset).Valid := adder01_valid _ (r.shift_valid h offset)

theorem adder_i_value {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (offset : Nat) (x : Register m) (hc : x r.carry=false) :
    read (r.shift offset).target ((adder_i r offset).eval x) =
      (read (r.shift offset).addend x + read (r.shift offset).target x) % 2^(n-offset) :=
  adder01_value_carry0 _ (r.shift_valid h offset) x hc

theorem adder_i_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (offset : Nat) (x : Register m) (q : Fin m) (hq : ∀ i, q≠r.target i) :
    (adder_i r offset).eval x q=x q :=
  adder01_frame _ (r.shift_valid h offset) x q (fun _i => hq _)

/-- The first `k` source constant-product additions, in increasing bit significance. -/
def natMultPrefix {m n : Nat} (r : AdderLayout m n) (C : Nat) :
    (k : Nat) → k ≤ n → Reversible.Circuit m
  | 0, _ => .skip
  | k+1, hk => .seq (natMultPrefix r C k (by omega))
      (if C.testBit k then adder_i r k else .skip)

/-- Source natural constant multiplication, added into the target modulo its width. -/
def cl_nat_mult {m n : Nat} (r : AdderLayout m n) (C : Nat) : Reversible.Circuit m :=
  natMultPrefix r C n (Nat.le_refl _)

theorem natMultPrefix_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (C k : Nat) (hk : k≤n) : (natMultPrefix r C k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact ⟨ih (by omega), by
      split
      · exact adder_i_valid r h k
      · trivial⟩

theorem cl_nat_mult_valid {m n : Nat} (r : AdderLayout m n) (h : r.Valid) (C : Nat) :
    (cl_nat_mult r C).Valid := natMultPrefix_valid r h C n (Nat.le_refl _)

theorem natMultPrefix_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (C k : Nat) (hk : k≤n) (x : Register m) (q : Fin m) (hq : ∀ i, q≠r.target i) :
    (natMultPrefix r C k hk).eval x q=x q := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [natMultPrefix, Reversible.Circuit.eval]
    split
    · exact (adder_i_frame r h k _ q hq).trans (ih (by omega) x)
    · exact ih (by omega) x

theorem cl_nat_mult_frame {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (C : Nat) (x : Register m) (q : Fin m) (hq : ∀ i, q≠r.target i) :
    (cl_nat_mult r C).eval x q=x q := natMultPrefix_frame r h C n (Nat.le_refl _) x q hq

@[simp] theorem adder_i_bound {m n : Nat} (r : AdderLayout m n) (offset : Nat) :
    (adder_i r offset).nativeBound=510*(n-offset) := by
  simp only [adder_i,adder01,Ripple.nativeBound_adder,(r.shift offset).pairs_length]

theorem natMultPrefix_bound {m n : Nat} (r : AdderLayout m n) (C k : Nat) (hk : k≤n) :
    (natMultPrefix r C k hk).nativeBound≤510*n*k := by
  induction k with
  | zero => simp [natMultPrefix,Reversible.Circuit.nativeBound]
  | succ k ih =>
    simp only [natMultPrefix,Reversible.Circuit.nativeBound]
    split
    · have hs : 510*(n-k)≤510*n := Nat.mul_le_mul_left 510 (Nat.sub_le _ _)
      rw [adder_i_bound]
      nlinarith [ih (by omega)]
    · simp only [Reversible.Circuit.nativeBound]
      nlinarith [ih (by omega)]

theorem cl_nat_mult_bound {m n : Nat} (r : AdderLayout m n) (C : Nat) :
    (cl_nat_mult r C).nativeBound≤510*n*n := natMultPrefix_bound r C n (Nat.le_refl _)

/-- Source variable multiplication preserves both input words. -/
structure MultiplyLayout (m n : Nat) where
  adder : AdderLayout m n
  multiplier : Fin n → Fin m

namespace MultiplyLayout

def Valid {m n : Nat} (r : MultiplyLayout m n) : Prop :=
  r.adder.Valid ∧ ∀ i, r.adder.Fresh (r.multiplier i)

instance {m n : Nat} (r : MultiplyLayout m n) : Decidable r.Valid := by
  unfold Valid
  infer_instance

def swapInputs {m n : Nat} (r : MultiplyLayout m n) : MultiplyLayout m n :=
  ⟨⟨r.adder.carry,r.multiplier,r.adder.target⟩,r.adder.addend⟩

end MultiplyLayout

def fullMultPrefix {m n : Nat} (r : MultiplyLayout m n) :
    (k : Nat) → k ≤ n → Reversible.Circuit m
  | 0, _ => .skip
  | k+1, hk => .seq (fullMultPrefix r k (by omega))
      (controlledAdder (r.adder.shift k) (r.multiplier ⟨k, by omega⟩))

def cl_full_mult {m n : Nat} (r : MultiplyLayout m n) : Reversible.Circuit m :=
  fullMultPrefix r n (Nat.le_refl _)

theorem fullMultPrefix_valid {m n : Nat} (r : MultiplyLayout m n) (h : r.Valid)
    (k : Nat) (hk : k≤n) : (fullMultPrefix r k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact ⟨ih (by omega), controlledAdder_valid _ (r.adder.shift_valid h.1 k) _
      (r.adder.shift_fresh _ (h.2 _) k)⟩

theorem cl_full_mult_valid {m n : Nat} (r : MultiplyLayout m n) (h : r.Valid) :
    (cl_full_mult r).Valid := fullMultPrefix_valid r h n (Nat.le_refl _)

theorem fullMultPrefix_bound {m n : Nat} (r : MultiplyLayout m n) (k : Nat) (hk : k≤n) :
    (fullMultPrefix r k hk).nativeBound≤7650*n*k := by
  induction k with
  | zero => simp [fullMultPrefix,Reversible.Circuit.nativeBound]
  | succ k ih =>
    simp only [fullMultPrefix,controlledAdder,Reversible.Circuit.nativeBound,
      adder01,Ripple.nativeBound_adder,(r.adder.shift k).pairs_length]
    have hs : 510*(n-k)≤510*n := Nat.mul_le_mul_left 510 (Nat.sub_le _ _)
    nlinarith [ih (by omega)]

theorem cl_full_mult_bound {m n : Nat} (r : MultiplyLayout m n) :
    (cl_full_mult r).nativeBound≤7650*n*n := fullMultPrefix_bound r n (Nat.le_refl _)

theorem fullMultPrefix_frame {m n : Nat} (r : MultiplyLayout m n) (h : r.Valid)
    (k : Nat) (hk : k≤n) (x : Register m) (q : Fin m)
    (hq : ∀ i, q≠r.adder.target i) : (fullMultPrefix r k hk).eval x q=x q := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fullMultPrefix, Reversible.Circuit.eval]
    exact (controlledAdder_frame _ (r.adder.shift_valid h.1 k) _ _ q
      (fun i => hq _)).trans (ih (by omega) x)

theorem cl_full_mult_frame {m n : Nat} (r : MultiplyLayout m n) (h : r.Valid)
    (x : Register m) (q : Fin m) (hq : ∀ i, q≠r.adder.target i) :
    (cl_full_mult r).eval x q=x q := fullMultPrefix_frame r h n (Nat.le_refl _) x q hq

theorem cl_full_mult_inputs {m n : Nat} (r : MultiplyLayout m n) (h : r.Valid)
    (x : Register m) :
    read r.adder.addend ((cl_full_mult r).eval x) = read r.adder.addend x ∧
      read r.multiplier ((cl_full_mult r).eval x) = read r.multiplier x := by
  constructor <;> rw [read_eq_value, read_eq_value] <;> apply Ripple.value_congr
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    apply cl_full_mult_frame r h x
    intro j hj
    exact List.disjoint_left.mp (r.adder.disjoint_words h.1)
      (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,hj.symm⟩)
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact cl_full_mult_frame r h x _ (h.2 i).2.2

/-- Source halving truncates to the finite workword after every division by two. -/
def fixedConstant (width C : Nat) : Nat → Nat
  | 0 => C
  | k+1 => (fixedConstant width C k / 2) % 2^width

/-- Fixed-point products use the successively halved constant from the source. -/
def fixedMultPrefix {m n : Nat} (r : AdderLayout m n) (control : Fin n → Fin m)
    (C : Nat) : (k : Nat) → k≤n → Reversible.Circuit m
  | 0, _ => .skip
  | k+1, hk => .seq (fixedMultPrefix r control C k (by omega))
      (one_cl_cu_adder r (control ⟨k,by omega⟩) (fixedConstant n C k))

def cl_flt_mult {m n : Nat} (r : AdderLayout m n) (control : Fin n → Fin m)
    (C : Nat) : Reversible.Circuit m := fixedMultPrefix r control C n (Nat.le_refl _)

theorem fixedMultPrefix_valid {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (control : Fin n → Fin m) (hf : ∀ i, r.Fresh (control i)) (C k : Nat) (hk : k≤n) :
    (fixedMultPrefix r control C k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih (by omega), one_cl_cu_adder_valid r hr _ (hf _) _⟩

theorem cl_flt_mult_valid {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (control : Fin n → Fin m) (hf : ∀ i, r.Fresh (control i)) (C : Nat) :
    (cl_flt_mult r control C).Valid := fixedMultPrefix_valid r hr control hf C n (Nat.le_refl _)

theorem fixedMultPrefix_frame {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (control : Fin n → Fin m) (C k : Nat) (hk : k≤n) (x : Register m)
    (q : Fin m) (hq : ∀ i, q≠r.target i) :
    (fixedMultPrefix r control C k hk).eval x q=x q := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    exact (one_cl_cu_adder_frame r hr _ _ _ q hq).trans (ih (by omega) x)

/-- Independent natural-number account of the source fixed-point rounding at each bit. -/
def fixedContribution {m n : Nat} (control : Fin n → Fin m) (C : Nat) (x : Register m) :
    (k : Nat) → k≤n → Nat
  | 0, _ => 0
  | k+1, hk => fixedContribution control C x k (by omega) +
      if x (control ⟨k,by omega⟩) then fixedConstant n C k else 0

/-- The full fixed-point circuit accumulates precisely its independently computed weights. -/
theorem fixedMultPrefix_value {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (control : Fin n → Fin m) (hf : ∀ i, r.Fresh (control i)) (C k : Nat) (hk : k≤n)
    (x : Register m) (hc : x r.carry=false) (ha : ∀ i, x (r.addend i)=false) :
    read r.target ((fixedMultPrefix r control C k hk).eval x) =
      (read r.target x + fixedContribution control C x k hk)%2^n := by
  induction k with
  | zero => simp [fixedMultPrefix, fixedContribution, Reversible.Circuit.eval,
      Nat.mod_eq_of_lt (read_lt r.target x)]
  | succ k ih =>
    let y := (fixedMultPrefix r control C k (by omega)).eval x
    have hyc : y r.carry=false := by
      exact (fixedMultPrefix_frame r hr control C k (by omega) x r.carry
        (fun i hi => r.carry_not_target hr (List.mem_ofFn.mpr ⟨i,hi.symm⟩))).trans hc
    have hya : ∀ i, y (r.addend i)=false := by
      intro i
      refine (fixedMultPrefix_frame r hr control C k (by omega) x _ ?_).trans (ha i)
      intro j hj
      exact List.disjoint_left.mp (r.disjoint_words hr)
        (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,hj.symm⟩)
    have hycontrol : y (control ⟨k,by omega⟩)=x (control ⟨k,by omega⟩) :=
      fixedMultPrefix_frame r hr control C k (by omega) x _ (hf _).2.2
    have hyv := ih (by omega)
    change read r.target ((one_cl_cu_adder r (control ⟨k,by omega⟩)
      (fixedConstant n C k)).eval y)=_
    rw [one_cl_cu_adder_value r hr _ _ y hyc hya, hycontrol]
    simp only [fixedContribution]
    cases hb : x (control ⟨k,by omega⟩)
    · simpa only [hb, Bool.false_eq_true, ite_false, Nat.add_zero] using hyv
    · simp only [ite_true]
      rw [hyv, Nat.add_mod, Nat.mod_mod, ←Nat.add_mod]
      congr 1
      omega

theorem cl_flt_mult_value {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (control : Fin n → Fin m) (hf : ∀ i, r.Fresh (control i)) (C : Nat)
    (x : Register m) (hc : x r.carry=false) (ha : ∀ i, x (r.addend i)=false) :
    read r.target ((cl_flt_mult r control C).eval x) =
      (read r.target x + fixedContribution control C x n (Nat.le_refl _))%2^n :=
  fixedMultPrefix_value r hr control hf C n (Nat.le_refl _) x hc ha

/-- Bitwise XOR copying, consisting only of actual controlled-X instructions. -/
def copyWord {m n : Nat} (source target : Fin n → Fin m) : Reversible.Circuit m :=
  (List.finRange n).foldr (fun i rest => .seq (.cnot (source i) (target i)) rest) .skip

theorem copyWord_valid {m n : Nat} (source target : Fin n → Fin m)
    (h : ∀ i, source i≠target i) : (copyWord source target).Valid := by
  have aux (is : List (Fin n)) :
      (is.foldr (fun i rest => Reversible.Circuit.seq (.cnot (source i) (target i)) rest)
        .skip).Valid := by
    induction is with
    | nil => trivial
    | cons i is ih => exact ⟨(Reversible.Circuit.valid_cnot _ _).mpr (h i), ih⟩
  exact aux _

theorem copyWord_fresh {m n : Nat} (source target : Fin n → Fin m) (q : Fin m)
    (hs : ∀ i, q≠source i) (ht : ∀ i, q≠target i) : q∉(copyWord source target).support := by
  have aux (is : List (Fin n)) :
      q∉(is.foldr (fun i rest => Reversible.Circuit.seq (.cnot (source i) (target i)) rest)
        .skip).support := by
    induction is with
    | nil => simp [Reversible.Circuit.support]
    | cons i is ih =>
      simp only [List.foldr_cons, Reversible.Circuit.support, Reversible.Circuit.cnot,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨hs i,ht i⟩,ih⟩
  exact aux _

/-- Source out-of-place multiplication uses a copied addend for each controlled bit. -/
def cl_full_mult_out_place {m n : Nat} (r : MultiplyLayout m n)
    (extra : Fin n → Fin m) : Reversible.Circuit m :=
  (List.finRange n).foldr (fun i rest =>
    let copy := Reversible.Circuit.controlled (r.multiplier i)
      (copyWord (r.adder.shift i.val).addend
        (fun j => extra ⟨j.val, by omega⟩))
    let a : AdderLayout m (n-i.val) :=
      ⟨r.adder.carry, (fun j => extra ⟨j.val,by omega⟩), (r.adder.shift i.val).target⟩
    .seq copy (.seq (adder01 a) (.seq copy rest))) .skip

theorem cl_full_mult_out_place_valid {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid)
    (extra : Fin n → Fin m)
    (he : (AdderLayout.mk r.adder.carry extra r.adder.target).Valid)
    (hcross : ∀ i j, r.adder.addend i≠extra j)
    (hcontrol : ∀ i j, r.multiplier i≠extra j) :
    (cl_full_mult_out_place r extra).Valid := by
  let e : AdderLayout m n := ⟨r.adder.carry,extra,r.adder.target⟩
  have aux (is : List (Fin n)) :
      (is.foldr (fun i rest =>
        let copy := Reversible.Circuit.controlled (r.multiplier i)
          (copyWord (r.adder.shift i.val).addend
            (fun j => extra ⟨j.val, by omega⟩))
        Reversible.Circuit.seq copy (.seq (adder01 (e.shift i.val)) (.seq copy rest)))
        .skip).Valid := by
    induction is with
    | nil => trivial
    | cons i is ih =>
      have hcopy : (Reversible.Circuit.controlled (r.multiplier i)
          (copyWord (r.adder.shift i.val).addend
            (fun j => extra ⟨j.val,by omega⟩))).Valid := by
        exact ⟨copyWord_fresh _ _ _ (fun j => (hr.2 i).2.1 _) (fun j => hcontrol i _),
          copyWord_valid _ _ (fun j => hcross _ _)⟩
      exact ⟨hcopy, adder01_valid _ (e.shift_valid he _),hcopy,ih⟩
  exact aux _

/-- Actual cyclic right shift of the source word, by adjacent SWAPs. -/
def rightShiftWires {m : Nat} : List (Fin m) → Reversible.Circuit m
  | [] | [_] => .skip
  | a::b::qs => .seq (.swap a b) (rightShiftWires (b::qs))

theorem rightShiftWires_valid {m : Nat} (qs : List (Fin m)) :
    (rightShiftWires qs).Valid := by
  induction qs using List.twoStepInduction with
  | nil => trivial
  | singleton => trivial
  | cons_cons a b qs _ ih => exact ⟨trivial, ih b⟩

/-- Source fixed-point variable-product loop and its complete high-word cleanup. -/
def clf_full_mult {m n : Nat} (r : MultiplyLayout m n) (extra : Fin n → Fin m) :
    Reversible.Circuit m :=
  let shift := rightShiftWires (List.ofFn r.adder.addend)
  let cleanup : Reversible.Circuit m := (List.finRange n).foldr (fun i rest =>
    if h : 0<n then .seq (.swap (r.adder.addend ⟨0,h⟩) (extra i)) (.seq shift rest)
    else rest) .skip
  let body : Reversible.Circuit m := (List.finRange n).foldr (fun i rest =>
    if h : 0<n then .seq (controlledAdder r.adder (r.multiplier i))
      (.seq (.swap (r.adder.addend ⟨0,h⟩) (extra i)) (.seq shift rest))
    else rest) .skip
  .seq body cleanup.inverse

theorem clf_full_mult_valid {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid)
    (extra : Fin n → Fin m) : (clf_full_mult r extra).Valid := by
  let shift := rightShiftWires (List.ofFn r.adder.addend)
  have hshift : shift.Valid := rightShiftWires_valid _
  have hcleanup (is : List (Fin n)) :
      (is.foldr (fun i rest =>
        if h : 0<n then Reversible.Circuit.seq (.swap (r.adder.addend ⟨0,h⟩) (extra i))
          (.seq shift rest) else rest) .skip).Valid := by
    induction is with
    | nil => trivial
    | cons i is ih =>
      simp only [List.foldr_cons]
      by_cases hn : 0<n
      · simp only [dite_eq_left hn] at ih ⊢
        exact ⟨trivial,hshift,ih⟩
      · simpa only [dite_eq_right hn] using ih
  have hbody (is : List (Fin n)) :
      (is.foldr (fun i rest =>
        if h : 0<n then Reversible.Circuit.seq (controlledAdder r.adder (r.multiplier i))
          (.seq (.swap (r.adder.addend ⟨0,h⟩) (extra i)) (.seq shift rest))
        else rest) .skip).Valid := by
    induction is with
    | nil => trivial
    | cons i is ih =>
      simp only [List.foldr_cons]
      by_cases hn : 0<n
      · simp only [dite_eq_left hn] at ih ⊢
        exact ⟨controlledAdder_valid _ hr.1 _ (hr.2 i),trivial,hshift,ih⟩
      · simpa only [dite_eq_right hn] using ih
  exact ⟨hbody _,(Reversible.Circuit.valid_inverse _).mpr (hcleanup _)⟩

/-- A classical multiply/add block; the source benchmark repeats this three times. -/
def cl_nat_con_add_mult {m n : Nat} (r : MultiplyLayout m n) : Reversible.Circuit m :=
  let swapped := r.swapInputs
  let block := Reversible.Circuit.seq (adder01 r.adder)
    (.seq (cl_full_mult r) (.seq (adder01 swapped.adder) (cl_full_mult swapped)))
  .seq block (.seq block block)

theorem cl_nat_con_add_mult_valid {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid)
    (hs : r.swapInputs.Valid) : (cl_nat_con_add_mult r).Valid := by
  have hb : (Reversible.Circuit.seq (adder01 r.adder)
      (.seq (cl_full_mult r) (.seq (adder01 r.swapInputs.adder)
        (cl_full_mult r.swapInputs)))).Valid :=
    ⟨adder01_valid _ hr.1,cl_full_mult_valid _ hr,adder01_valid _ hs.1,
      cl_full_mult_valid _ hs⟩
  exact ⟨hb,hb,hb⟩

/-- Exact-angle export for every structurally valid classical product. -/
def productNative {m : Nat} (p : Reversible.Circuit m) (hp : p.Valid) :
    SymbolicNative.Circuit m := p.compileSymbolicOptimized hp

theorem productNative_basis {m : Nat} (p : Reversible.Circuit m) (hp : p.Valid)
    (x : Register m) :
    (productNative p hp).realize.matrix.val.mulVec (Pi.single x 1) = Pi.single (p.eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis p hp x

def cl_nat_multNative {m n : Nat} (r : AdderLayout m n) (hr : r.Valid) (C : Nat) :
    SymbolicNative.Circuit m := productNative (cl_nat_mult r C) (cl_nat_mult_valid r hr C)

def cl_full_multNative {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid) :
    SymbolicNative.Circuit m := productNative (cl_full_mult r) (cl_full_mult_valid r hr)

def cl_flt_multNative {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (control : Fin n → Fin m) (hf : ∀ i, r.Fresh (control i)) (C : Nat) :
    SymbolicNative.Circuit m := productNative _ (cl_flt_mult_valid r hr control hf C)

def cl_full_mult_out_placeNative {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid)
    (extra : Fin n → Fin m)
    (he : (AdderLayout.mk r.adder.carry extra r.adder.target).Valid)
    (hcross : ∀ i j, r.adder.addend i≠extra j)
    (hcontrol : ∀ i j, r.multiplier i≠extra j) : SymbolicNative.Circuit m :=
  productNative _ (cl_full_mult_out_place_valid r hr extra he hcross hcontrol)

def clf_full_multNative {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid)
    (extra : Fin n → Fin m) : SymbolicNative.Circuit m :=
  productNative _ (clf_full_mult_valid r hr extra)

def cl_nat_con_add_multNative {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid)
    (hs : r.swapInputs.Valid) : SymbolicNative.Circuit m :=
  productNative _ (cl_nat_con_add_mult_valid r hr hs)

theorem cl_nat_multNative_length {m n : Nat} (r : AdderLayout m n) (hr : r.Valid) (C : Nat) :
    (cl_nat_multNative r hr C).length≤510*n*n :=
  (Reversible.Circuit.compileSymbolicOptimized_length_le _ _).trans (cl_nat_mult_bound r C)

theorem cl_full_multNative_length {m n : Nat} (r : MultiplyLayout m n) (hr : r.Valid) :
    (cl_full_multNative r hr).length≤7650*n*n :=
  (Reversible.Circuit.compileSymbolicOptimized_length_le _ _).trans (cl_full_mult_bound r)

end VQO.CLArith
