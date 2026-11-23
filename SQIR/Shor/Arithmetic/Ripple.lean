/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ReversibleSyntax
public import SQIR.Shor.Registers
public import Mathlib.Tactic

/-! # Cuccaro majority/unmajority ripple arithmetic

The circuit is built recursively from CNOT and Toffoli gates on an arbitrary
ordered list of disjoint physical wire pairs. Pairs are least significant first.
The first word and incoming carry are restored; only the second word is updated.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Ripple
open Reversible
set_option backward.isDefEq.respectTransparency false

/-- A little-endian read view of selected physical wires. -/
def value {m : Nat} (qs : List (Fin m)) (x : Register m) : Nat :=
  match qs with
  | [] => 0
  | q::qs => (x q).toNat + 2*value qs x

@[simp] theorem value_nil {m : Nat} (x : Register m) : value [] x = 0 := rfl
@[simp] theorem value_cons {m : Nat} (q : Fin m) (qs : List (Fin m)) (x : Register m) :
    value (q::qs) x = (x q).toNat+2*value qs x := rfl

/-- The read view is exactly the existing core little-endian bitvector conversion. -/
theorem value_eq_bitVec {m : Nat} (qs : List (Fin m)) (x : Register m) :
    value qs x = (BitVec.ofBoolListLE (qs.map x)).toNat := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (x q).toNat+2*value qs x = (BitVec.concat (BitVec.ofBoolListLE (qs.map x)) (x q)).toNat
    rw [BitVec.toNat_concat,ih]
    omega

theorem value_congr {m : Nat} (qs : List (Fin m)) {x y : Register m}
    (h : ∀ q ∈ qs, x q = y q) : value qs x = value qs y := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [value]; rw [h q (by simp), ih (by aesop)]

theorem value_lt {m : Nat} (qs : List (Fin m)) (x : Register m) :
    value qs x < 2^qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [value, List.length_cons, Nat.pow_succ]
    cases h : x q <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Physical support of a list of addend/target pairs. -/
def wires {m : Nat} : List (Fin m × Fin m) → List (Fin m)
  | [] => []
  | (a,b)::ps => a::b::wires ps

/-- Carry recurrence for a full binary adder. -/
def majority (a b c : Bool) : Bool := (a && b) ^^ (b && c) ^^ (a && c)

/-- Logical sum bits of the two selected words. -/
def sumBits {m : Nat} (c : Bool) (ps : List (Fin m × Fin m)) (x : Register m) : List Bool :=
  match ps with
  | [] => []
  | (a,b)::ps => (x a ^^ x b ^^ c) :: sumBits (majority (x a) (x b) c) ps x

/-- Logical outgoing carry of the two selected words. -/
def carryOut {m : Nat} (c : Bool) (ps : List (Fin m × Fin m)) (x : Register m) : Bool :=
  match ps with
  | [] => c
  | (a,b)::ps => carryOut (majority (x a) (x b) c) ps x

/-- Numeric value of logical bit lists, linked below to core bitvectors. -/
def bitsValue : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*bitsValue bs

theorem bitsValue_eq_bitVec (bs : List Bool) :
    bitsValue bs = (BitVec.ofBoolListLE bs).toNat := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [bitsValue, BitVec.ofBoolListLE, ih, Nat.mul_comm, Nat.add_comm]

@[simp] theorem bitsValue_map {m : Nat} (qs : List (Fin m)) (x : Register m) :
    bitsValue (qs.map x) = value qs x := by induction qs <;> simp [value, bitsValue, *]

@[simp] theorem length_sumBits {m : Nat} (c : Bool) (ps : List (Fin m × Fin m)) (x : Register m) :
    (sumBits c ps x).length = ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => cases p; simp [sumBits,ih]

theorem bitsValue_lt (bs : List Bool) : bitsValue bs < 2^bs.length := by
  rw [bitsValue_eq_bitVec]
  exact BitVec.isLt _

private theorem fullAdder_identity (a b c : Bool) :
    a.toNat+b.toNat+c.toNat = (a ^^ b ^^ c).toNat+2*(majority a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact sum/carry partition, including empty words and arbitrary incoming carry. -/
theorem sum_carry_partition {m : Nat} (c : Bool) (ps : List (Fin m × Fin m)) (x : Register m) :
    bitsValue (sumBits c ps x)+2^ps.length*(carryOut c ps x).toNat =
      value (ps.map Prod.fst) x+value (ps.map Prod.snd) x+c.toNat := by
  induction ps generalizing c with
  | nil => simp [sumBits,carryOut,bitsValue]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hi := ih (majority (x a) (x b) c)
    have hl := fullAdder_identity (x a) (x b) c
    simp only [sumBits,carryOut,bitsValue,List.length_cons,List.map_cons,value,Nat.pow_succ]
    nlinarith

/-- The logical sum bits denote addition modulo the word size. -/
theorem sumBits_value {m : Nat} (c : Bool) (ps : List (Fin m × Fin m)) (x : Register m) :
    bitsValue (sumBits c ps x) =
      (value (ps.map Prod.fst) x+value (ps.map Prod.snd) x+c.toNat)%2^ps.length := by
  rw [← sum_carry_partition]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
    (by simpa using bitsValue_lt (sumBits c ps x))]

/-- The outgoing carry is the actual natural quotient, not a separate arithmetic oracle. -/
theorem carryOut_value {m : Nat} (c : Bool) (ps : List (Fin m × Fin m)) (x : Register m) :
    (carryOut c ps x).toNat =
      (value (ps.map Prod.fst) x+value (ps.map Prod.snd) x+c.toNat)/2^ps.length := by
  rw [← sum_carry_partition]
  have hlt : bitsValue (sumBits c ps x)<2^ps.length := by
    simpa using bitsValue_lt (sumBits c ps x)
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Source MAJ, with argument order incoming carry, target bit, addend bit. -/
def maj {m : Nat} (c b a : Fin m) : Reversible.Circuit m :=
  .seq (.cnot a b) (.seq (.cnot a c) (.toffoli c b a))

/-- Source UMA restores the addend/carry and writes the sum bit. -/
def uma {m : Nat} (c b a : Fin m) : Reversible.Circuit m :=
  .seq (.toffoli c b a) (.seq (.cnot a c) (.cnot c b))

/-- Efficient ripple adder: linear many MAJ/UMA blocks, no truth-table synthesis. -/
def adder {m : Nat} (c : Fin m) : List (Fin m × Fin m) → Reversible.Circuit m
  | [] => .skip
  | (a,b)::ps => .seq (maj c b a) (.seq (adder a ps) (uma c b a))

@[simp] theorem support_maj {m : Nat} (a b c : Fin m) :
    (maj c b a).support = {a,b,c} := by ext q; simp [maj,Reversible.Circuit.support,Reversible.Circuit.cnot,Reversible.Circuit.toffoli]
@[simp] theorem support_uma {m : Nat} (a b c : Fin m) :
    (uma c b a).support = {a,b,c} := by ext q; simp [uma,Reversible.Circuit.support,Reversible.Circuit.cnot,Reversible.Circuit.toffoli]; tauto

theorem valid_maj {m : Nat} {a b c : Fin m} (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (maj c b a).Valid := by simp [maj,Reversible.Circuit.Valid,hab,hac,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
theorem valid_uma {m : Nat} {a b c : Fin m} (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (uma c b a).Valid := by simp [uma,Reversible.Circuit.Valid,hac,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

/-- MAJ's actual Boolean action; the exact native interpretation follows from compilation. -/
theorem maj_eval {m : Nat} {a b c : Fin m} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (x : Register m) :
    (maj c b a).eval x =
      Function.update (Function.update (Function.update x a (majority (x a) (x b) (x c)))
        b (x b ^^ x a)) c (x c ^^ x a) := by
  funext q
  by_cases hqa : q=a <;> by_cases hqb : q=b <;> by_cases hqc : q=c <;>
    cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    simp_all [maj,majority,Reversible.Circuit.eval,Reversible.Circuit.cnot,Reversible.Circuit.toffoli,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

/-- UMA reverses MAJ's local carry encoding while writing a full-adder sum bit. -/
theorem uma_decode {m : Nat} {a b c : Fin m} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (x : Register m) (A B C : Bool)
    (ha : x a=majority A B C) (hb : x b=(B^^A)) (hc : x c=(C^^A)) :
    (uma c b a).eval x = Function.update (Function.update (Function.update x a A)
      b (A^^B^^C)) c C := by
  funext q
  by_cases hqa : q=a <;> by_cases hqb : q=b <;> by_cases hqc : q=c <;>
    cases A <;> cases B <;> cases C <;>
    simp_all [uma,majority,Reversible.Circuit.eval,Reversible.Circuit.cnot,Reversible.Circuit.toffoli,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

@[simp] theorem mem_wires {m : Nat} (q : Fin m) (ps : List (Fin m×Fin m)) :
    q∈wires ps ↔ q∈ps.map Prod.fst ∨ q∈ps.map Prod.snd := by
  induction ps with
  | nil => simp [wires]
  | cons p ps ih => cases p; simp only [wires,List.map_cons,List.mem_cons,ih]; tauto

/-- The arithmetic circuit only accesses its explicit incoming carry and wire pairs. -/
theorem adder_fresh {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) (q : Fin m)
    (hc : q≠c) (hq : q∉wires ps) : q∉(adder c ps).support := by
  induction ps generalizing c with
  | nil => simp [adder,Reversible.Circuit.support]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hqa : q≠a := by intro h; apply hq; simp [wires,h]
    have hqb : q≠b := by intro h; apply hq; simp [wires,h]
    have ht : q∉wires ps := by intro h; apply hq; simp [wires,h]
    simp only [adder,Reversible.Circuit.support,support_maj,support_uma,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨⟨hqa,hqb,hc⟩,ih a hqa ht,⟨hqa,hqb,hc⟩⟩

/-- Fresh wires are spectators of a local MAJ. -/
theorem maj_fresh {m : Nat} (c b a q : Fin m) (x : Register m)
    (hqa : q≠a) (hqb : q≠b) (hqc : q≠c) : (maj c b a).eval x q=x q :=
  Reversible.Circuit.eval_fresh _ _ _ (by simp [hqa,hqb,hqc])

theorem sumBits_congr {m : Nat} (c : Bool) (ps : List (Fin m×Fin m))
    {x y : Register m} (h : ∀q∈wires ps,x q=y q) : sumBits c ps x=sumBits c ps y := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have ha := h a (by simp [wires])
    have hb := h b (by simp [wires])
    simp only [sumBits,ha,hb]
    rw [ih _ (by intro q hq; exact h q (by simp [wires,hq]))]

theorem carryOut_congr {m : Nat} (c : Bool) (ps : List (Fin m×Fin m))
    {x y : Register m} (h : ∀q∈wires ps,x q=y q) : carryOut c ps x=carryOut c ps y := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have ha := h a (by simp [wires])
    have hb := h b (by simp [wires])
    simp only [carryOut,ha,hb]
    exact ih _ (by intro q hq; exact h q (by simp [wires,hq]))

/-- Disjoint wires guarantee every actual CNOT/Toffoli instruction is well formed. -/
theorem valid_adder {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) : (adder c ps).Valid := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hd : c≠a ∧ c≠b ∧ a≠b := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have ht : (a::wires ps).Nodup := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h ⊢; aesop
    exact ⟨valid_maj hd.2.2 hd.1.symm hd.2.1.symm,ih a ht,
      valid_uma hd.2.2 hd.1.symm hd.2.1.symm⟩

/-- Forward majority chain used to expose a carry before uncomputation. -/
def majorities {m : Nat} (c : Fin m) : List (Fin m×Fin m) → Reversible.Circuit m
  | [] => .skip
  | (a,b)::ps => .seq (maj c b a) (majorities a ps)

/-- Wire containing the final carry after the majority chain. -/
def lastCarry {m : Nat} (c : Fin m) : List (Fin m×Fin m) → Fin m
  | [] => c
  | (a,_)::ps => lastCarry a ps

/-- Carry compute-copy-uncompute, retaining all words and the original incoming carry. -/
def carryOracle {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m)) : Reversible.Circuit m :=
  .seq (majorities c ps) (.seq (.cnot (lastCarry c ps) flag) (majorities c ps).inverse)

/-- The selected physical target word is the logical ripple sum; every other wire
is restored, including the incoming carry and all addend wires. -/
theorem adder_correct {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) :
    (∀ q, q∉ps.map Prod.snd → (adder c ps).eval x q=x q) ∧
      (ps.map Prod.snd).map ((adder c ps).eval x)=sumBits (x c) ps x := by
  induction ps generalizing c x with
  | nil => simp [adder,Reversible.Circuit.eval,sumBits]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hca : c≠a := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hcb : c≠b := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hab : a≠b := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have haW : a∉wires ps := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hbW : b∉wires ps := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hcW : c∉wires ps := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have ht : (a::wires ps).Nodup := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h ⊢; aesop
    let z := (maj c b a).eval x
    let y := (adder a ps).eval z
    let out := (adder c ((a,b)::ps)).eval x
    have hz := maj_eval hab hca.symm hcb.symm x
    have hza : z a=majority (x a) (x b) (x c) := by
      change (maj c b a).eval x a = _
      rw [hz]
      simp only [Function.update_of_ne hca.symm,Function.update_of_ne hab,Function.update_self]
    have hzb : z b=(x b^^x a) := by
      change (maj c b a).eval x b = _
      rw [hz]
      simp only [Function.update_of_ne hcb.symm,Function.update_self]
    have hzc : z c=(x c^^x a) := by
      change (maj c b a).eval x c = _
      rw [hz]
      simp only [Function.update_self]
    have hzW : ∀ q∈wires ps,z q=x q := by
      intro q hq
      apply maj_fresh
      · intro he; subst q; exact haW hq
      · intro he; subst q; exact hbW hq
      · intro he; subst q; exact hcW hq
    have hm := ih a ht z
    have hya : y a=majority (x a) (x b) (x c) := by
      exact (hm.1 a (fun ha => haW ((mem_wires a ps).mpr (Or.inr ha)))).trans hza
    have hyb : y b=(x b^^x a) := by
      have he := Reversible.Circuit.eval_fresh (adder a ps) z b (adder_fresh a ps b hab.symm hbW)
      exact he.trans hzb
    have hyc : y c=(x c^^x a) := by
      have he := Reversible.Circuit.eval_fresh (adder a ps) z c (adder_fresh a ps c hca hcW)
      exact he.trans hzc
    have hout : out=Function.update (Function.update (Function.update y a (x a))
        b (x a^^x b^^x c)) c (x c) :=
      uma_decode hab hca.symm hcb.symm y (x a) (x b) (x c) hya hyb hyc
    have houtW : ∀ q∈wires ps,out q=y q := by
      intro q hq
      have hqa : q≠a := by intro he; subst q; exact haW hq
      have hqb : q≠b := by intro he; subst q; exact hbW hq
      have hqc : q≠c := by intro he; subst q; exact hcW hq
      rw [hout]
      simp only [Function.update_of_ne hqa,Function.update_of_ne hqb,Function.update_of_ne hqc]
    constructor
    · intro q hq
      change out q=x q
      by_cases hqa : q=a
      · subst q; rw [hout]; simp only [Function.update_of_ne hca.symm,Function.update_of_ne hab,Function.update_self]
      by_cases hqc : q=c
      · subst q; rw [hout]; simp
      have hqb : q≠b := by intro he; apply hq; simp [he]
      have hqTail : q∉ps.map Prod.snd := by intro hh; apply hq; simp [hh]
      rw [hout]
      simp only [Function.update_of_ne hqa,Function.update_of_ne hqb,Function.update_of_ne hqc]
      exact (hm.1 q hqTail).trans (maj_fresh c b a q x hqa hqb hqc)
    · change out b::(ps.map Prod.snd).map out = _
      have hob : out b=(x a^^x b^^x c) := by rw [hout]; simp only [Function.update_of_ne hcb.symm,Function.update_self]
      have htail : (ps.map Prod.snd).map out=(ps.map Prod.snd).map y := by
        apply List.map_congr_left
        intro q hq
        exact houtW q ((mem_wires q ps).mpr (Or.inr hq))
      have hsum : sumBits (z a) ps z=sumBits (majority (x a) (x b) (x c)) ps x := by
        rw [hza]
        exact sumBits_congr _ _ hzW
      rw [hob,htail,hm.2,hsum]
      rfl

/-- Application-facing numeric contract of the actual reversible adder. -/
theorem adder_value {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) :
    value (ps.map Prod.snd) ((adder c ps).eval x)=
      (value (ps.map Prod.fst) x+value (ps.map Prod.snd) x+(x c).toNat)%2^ps.length := by
  rw [←bitsValue_map,(adder_correct c ps h x).2,sumBits_value]

/-- The complete restoration frame of the actual adder. -/
theorem adder_frame {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) (q : Fin m) (hq : q∉ps.map Prod.snd) :
    (adder c ps).eval x q=x q := (adder_correct c ps h x).1 q hq

/-- Arbitrary wire slices use the established little-endian register interpreter. -/
theorem value_ofFn {m k : Nat} (f : Fin k→Fin m) (x : Register m) :
    value (List.ofFn f) x=(Register.toBitVecLE (x∘f)).toNat := by
  rw [Register.toBitVecLE_toNat]
  induction k with
  | zero => simp [Examples.QFT.reverseValue]
  | succ k ih =>
    rw [List.ofFn_succ,value]
    rw [ih]
    change (x (f 0)).toNat+2*Examples.QFT.reverseValue (fun i : Fin k=>x (f i.succ)) = _
    simp only [Examples.QFT.reverseValue,Function.comp_apply]
    have hb (b : Bool) : b.toNat=(if b then 1 else 0) := by cases b <;> rfl
    rw [hb]

theorem valid_majorities {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) : (majorities c ps).Valid := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hd : c≠a ∧ c≠b ∧ a≠b := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have ht : (a::wires ps).Nodup := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h ⊢; aesop
    exact ⟨valid_maj hd.2.2 hd.1.symm hd.2.1.symm,ih a ht⟩

theorem majorities_fresh {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) (q : Fin m)
    (hc : q≠c) (hq : q∉wires ps) : q∉(majorities c ps).support := by
  induction ps generalizing c with
  | nil => simp [majorities,Reversible.Circuit.support]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hqa : q≠a := by intro h; apply hq; simp [wires,h]
    have hqb : q≠b := by intro h; apply hq; simp [wires,h]
    have ht : q∉wires ps := by intro h; apply hq; simp [wires,h]
    simp only [majorities,Reversible.Circuit.support,support_maj,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨⟨hqa,hqb,hc⟩,ih a hqa ht⟩

theorem lastCarry_mem {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) :
    lastCarry c ps∈c::wires ps := by
  induction ps generalizing c with
  | nil => simp [lastCarry]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hh := ih a
    simp only [List.mem_cons] at hh
    simp only [lastCarry,wires,List.mem_cons]
    tauto

/-- The actual forward circuit exposes the final arithmetic carry. -/
theorem majorities_carry {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) :
    (majorities c ps).eval x (lastCarry c ps)=carryOut (x c) ps x := by
  induction ps generalizing c x with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hca : c≠a := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hcb : c≠b := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hab : a≠b := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have haW : a∉wires ps := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hbW : b∉wires ps := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have hcW : c∉wires ps := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h; aesop
    have ht : (a::wires ps).Nodup := by simp only [wires,List.nodup_cons,List.mem_cons,not_or] at h ⊢; aesop
    let z := (maj c b a).eval x
    have hza : z a=majority (x a) (x b) (x c) := by
      change (maj c b a).eval x a = _
      rw [maj_eval hab hca.symm hcb.symm x]
      simp only [Function.update_of_ne hca.symm,Function.update_of_ne hab,Function.update_self]
    change (majorities a ps).eval z (lastCarry a ps)=_
    rw [ih a ht z,hza]
    apply carryOut_congr
    intro q hq
    apply maj_fresh
    · intro he; subst q; exact haW hq
    · intro he; subst q; exact hbW hq
    · intro he; subst q; exact hcW hq

/-- The carry oracle returns the actual overflow bit and uncomputes every temporary bit. -/
theorem carryOracle_eval {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) (x : Register m) :
    (carryOracle c flag ps).eval x=
      Function.update x flag (x flag ^^ carryOut (x c) ps x) := by
  have hp : (c::wires ps).Nodup := h.tail
  have hf : flag∉(majorities c ps).support := by
    apply majorities_fresh
    · simp only [List.nodup_cons,List.mem_cons,not_or] at h; aesop
    · simp only [List.nodup_cons,List.mem_cons,not_or] at h; aesop
  have hsf : lastCarry c ps≠flag := by
    intro he
    have hm := lastCarry_mem c ps
    rw [he] at hm
    exact (List.nodup_cons.mp h).1 hm
  rw [carryOracle,Reversible.Circuit.compute_copy_uncompute _ (valid_majorities c ps hp) _ _ hf hsf x,
    majorities_carry c ps hp x]

theorem valid_carryOracle {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) : (carryOracle c flag ps).Valid := by
  have hp := valid_majorities c ps h.tail
  have hsf : lastCarry c ps≠flag := by
    intro he
    have hm := lastCarry_mem c ps
    rw [he] at hm
    exact (List.nodup_cons.mp h).1 hm
  exact ⟨hp,(Reversible.Circuit.valid_cnot _ _).mpr hsf,(Reversible.Circuit.valid_inverse _).mpr hp⟩

/-- All nonflag physical wires are restored by carry extraction. -/
theorem carryOracle_frame {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) (x : Register m) (q : Fin m) (hq : q≠flag) :
    (carryOracle c flag ps).eval x q=x q := by
  rw [carryOracle_eval c flag ps h x,Function.update_of_ne hq]

/-- Static frame needed when controlling a complete arithmetic construction. -/
theorem carryOracle_fresh {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m)) (q : Fin m)
    (hqc : q≠c) (hqflag : q≠flag) (hqw : q∉wires ps) :
    q∉(carryOracle c flag ps).support := by
  have hp := majorities_fresh c ps q hqc hqw
  have hqlast : q≠lastCarry c ps := by
    intro he
    have hm := lastCarry_mem c ps
    rw [←he] at hm
    rcases List.mem_cons.mp hm with hc | hw
    · exact hqc hc
    · exact hqw hw
  simp only [carryOracle,Reversible.Circuit.support,Reversible.Circuit.support_inverse,
    Reversible.Circuit.cnot,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨hp,⟨hqlast,hqflag⟩,hp⟩

end SQIR.Shor.Arithmetic.Ripple
