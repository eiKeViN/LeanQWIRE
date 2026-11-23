/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.Compare
public import ForMathlib.Data.Nat.ModEqArithmetic
public import SQIR.Shor.Arithmetic.ModularWires

/-! # Clean reversible modular addition

The addend and modulus have arbitrary disjoint views of the same accumulator.
The overflow flag is erased by comparison with the preserved addend. This is
the source modular-adder argument without physically swapping whole words.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.ModularAdd
open Ripple WordOps Compare
set_option backward.isDefEq.respectTransparency false

def circuit {m : Nat} (c flag : Fin m) (addPairs modulusPairs : List (Fin m×Fin m)) :
    Reversible.Circuit m :=
  .seq (adder c addPairs)
    (.seq (comparator c flag modulusPairs)
      (.seq (.controlled flag (subtractor c modulusPairs))
        (.seq (.x flag) (comparator c flag addPairs))))

theorem valid {m : Nat} (c flag : Fin m) (ps pm : List (Fin m×Fin m))
    (hs : (flag::c::wires ps).Nodup) (hm : (flag::c::wires pm).Nodup) :
    (circuit c flag ps pm).Valid := by
  have hf : flag∉(subtractor c pm).support :=
    subtractor_fresh c pm flag (by
      have := (List.nodup_cons.mp hm).1
      aesop) (by have := (List.nodup_cons.mp hm).1; aesop)
  exact ⟨valid_adder c ps hs.tail, valid_comparator c flag pm hm,
    ⟨hf,valid_subtractor c pm hm.tail⟩, trivial, valid_comparator c flag ps hs⟩

theorem fresh {m : Nat} (c flag : Fin m) (ps pm : List (Fin m×Fin m)) (q : Fin m)
    (hqc : q≠c) (hqf : q≠flag) (hqs : q∉wires ps) (hqm : q∉wires pm) :
    q∉(circuit c flag ps pm).support := by
  simp only [circuit, Reversible.Circuit.support, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨adder_fresh c ps q hqc hqs,
    comparator_fresh c flag pm q hqc hqf hqm,
    ⟨hqf,subtractor_fresh c pm q hqc hqm⟩, hqf,
    comparator_fresh c flag ps q hqc hqf hqs⟩

private theorem flag_not_fst {m : Nat} {c flag : Fin m} {ps : List (Fin m×Fin m)}
    (h : (flag::c::wires ps).Nodup) : flag∉ps.map Prod.fst := by
  intro hh
  exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ ((fst_sublist_wires ps).subset hh))

private theorem flag_not_snd {m : Nat} {c flag : Fin m} {ps : List (Fin m×Fin m)}
    (h : (flag::c::wires ps).Nodup) : flag∉ps.map Prod.snd := by
  intro hh
  exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ ((snd_sublist_wires ps).subset hh))

private theorem carry_not_snd {m : Nat} {c flag : Fin m} {ps : List (Fin m×Fin m)}
    (h : (flag::c::wires ps).Nodup) : c∉ps.map Prod.snd := by
  intro hh
  exact (List.nodup_cons.mp h.tail).1 ((snd_sublist_wires ps).subset hh)

/-- Complete clean modular-add contract for the actual gate program. -/
theorem correct {m : Nat} (c flag : Fin m) (ps pm : List (Fin m×Fin m))
    (hs : (flag::c::wires ps).Nodup) (hm : (flag::c::wires pm).Nodup)
    (ht : pm.map Prod.snd=ps.map Prod.snd) (x : Register m)
    (hc : x c=false) (hf : x flag=false)
    (ha : value (ps.map Prod.fst) x < value (pm.map Prod.fst) x)
    (hb : value (ps.map Prod.snd) x < value (pm.map Prod.fst) x)
    (hfit : 2*value (pm.map Prod.fst) x ≤ 2^ps.length) :
    (∀ q, q∉ps.map Prod.snd → (circuit c flag ps pm).eval x q=x q) ∧
      value (ps.map Prod.snd) ((circuit c flag ps pm).eval x)=
        (value (ps.map Prod.fst) x+value (ps.map Prod.snd) x)%value (pm.map Prod.fst) x := by
  let A := value (ps.map Prod.fst) x
  let B := value (ps.map Prod.snd) x
  let M := value (pm.map Prod.fst) x
  let S := A+B
  let R := S%M
  have hM : 0<M := by dsimp [M]; omega
  have hS : S<2^ps.length := by dsimp [S,A,B,M] at *; omega
  have hlen : pm.length=ps.length := by
    have := congrArg List.length ht
    simpa only [List.length_map] using this
  have hcf : c≠flag := by
    have := (List.nodup_cons.mp hs).1
    aesop
  have hcs := carry_not_snd hs
  have hfs := flag_not_snd hs
  have hfa := flag_not_fst hs
  have hfm := flag_not_fst hm
  have hdS := disjoint_fst_snd ps (List.nodup_cons.mp hs.tail).2
  have hdM := disjoint_fst_snd pm (List.nodup_cons.mp hm.tail).2
  let s1 := (adder c ps).eval x
  have hframe1 : ∀ q, q∉ps.map Prod.snd → s1 q=x q := adder_frame c ps hs.tail x
  have hc1 : s1 c=false := (hframe1 c hcs).trans hc
  have hf1 : s1 flag=false := (hframe1 flag hfs).trans hf
  have hA1 : value (ps.map Prod.fst) s1=A := by
    apply value_congr
    intro q hq
    exact hframe1 q (fun hqt => List.disjoint_left.mp hdS hq hqt)
  have hM1 : value (pm.map Prod.fst) s1=M := by
    apply value_congr
    intro q hq
    exact hframe1 q (fun hqt => List.disjoint_left.mp hdM hq (ht ▸ hqt))
  have hS1 : value (ps.map Prod.snd) s1=S := by
    dsimp [s1]
    rw [adder_value c ps hs.tail x, hc, Bool.toNat_false, Nat.add_zero,
      Nat.mod_eq_of_lt hS]
  let s2 := (comparator c flag pm).eval s1
  have h2 : s2=Function.update s1 flag (decide (M≤S)) := by
    change (comparator c flag pm).eval s1=_
    rw [comparator_eval c flag pm hm s1 hc1, hf1, hM1, ht, hS1]
    simp only [Bool.false_xor]
  have hc2 : s2 c=false := by rw [h2, Function.update_of_ne hcf]; exact hc1
  have hf2 : s2 flag=decide (M≤S) := by rw [h2, Function.update_self]
  have hA2 : value (ps.map Prod.fst) s2=A := by
    rw [h2, value_update_fresh _ _ flag _ hfa, hA1]
  have hM2 : value (pm.map Prod.fst) s2=M := by
    rw [h2, value_update_fresh _ _ flag _ hfm, hM1]
  have hS2 : value (ps.map Prod.snd) s2=S := by
    rw [h2, value_update_fresh _ _ flag _ hfs, hS1]
  let s3 := (Reversible.Circuit.controlled flag (subtractor c pm)).eval s2
  have hframe3 : ∀ q, q∉ps.map Prod.snd → s3 q=s2 q := by
    intro q hq
    dsimp [s3, Reversible.Circuit.eval]
    split
    · exact subtractor_frame c pm hm.tail s2 q (ht ▸ hq)
    · rfl
  have hR3 : value (ps.map Prod.snd) s3=R := by
    by_cases hMS : M≤S
    · have hbtrue : s2 flag=true := by simp only [hf2, hMS, decide_true]
      change value (ps.map Prod.snd) (if s2 flag then (subtractor c pm).eval s2 else s2)=R
      simp only [hbtrue, ite_true]
      rw [← ht, subtractor_value c pm hm.tail s2 hc2, ht, hS2, hM2, hlen]
      have hRM : R=S-M := by
        dsimp [R]
        rw [Nat.mod_eq_sub_mod hMS, Nat.mod_eq_of_lt (by dsimp [S,A,B,M] at *; omega)]
      rw [hRM]
      have he : S+2^ps.length-M=(S-M)+2^ps.length := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hbfalse : s2 flag=false := by simp only [hf2, hMS, decide_false]
      change value (ps.map Prod.snd) (if s2 flag then (subtractor c pm).eval s2 else s2)=R
      simp only [hbfalse, ite_eq_right (by decide : ¬false = true)]
      rw [hS2]
      exact (Nat.mod_eq_of_lt (by omega : S<M)).symm
  have hc3 : s3 c=false := (hframe3 c hcs).trans hc2
  have hf3 : s3 flag=decide (M≤S) := (hframe3 flag hfs).trans hf2
  have hA3 : value (ps.map Prod.fst) s3=A := by
    rw [← hA2]
    exact value_congr _ (fun q hq => hframe3 q (fun ht => List.disjoint_left.mp hdS hq ht))
  let s4 := Function.update s3 flag (!(s3 flag))
  have hc4 : s4 c=false := by change Function.update _ _ _ c=_; rw [Function.update_of_ne hcf,hc3]
  have hf4 : s4 flag=!(decide (M≤S)) := by simp only [s4,Function.update_self,hf3]
  have hA4 : value (ps.map Prod.fst) s4=A := by
    change value _ (Function.update s3 flag (!(s3 flag)))=A
    rw [value_update_fresh _ _ flag _ hfa,hA3]
  have hR4 : value (ps.map Prod.snd) s4=R := by
    change value _ (Function.update s3 flag (!(s3 flag)))=R
    rw [value_update_fresh _ _ flag _ hfs,hR3]
  have hcleanup : (!(decide (M≤S)))=decide (A≤R) :=
    Nat.not_decide_le_add_eq_decide_le_add_mod ha hb
  have hout : (circuit c flag ps pm).eval x=Function.update s3 flag false := by
    change (comparator c flag ps).eval s4=_
    rw [comparator_eval c flag ps hs s4 hc4, hf4, hA4, hR4, hcleanup]
    simp only [Bool.xor_self, s4]
    funext q
    by_cases hq : q=flag <;> simp [hq]
  constructor
  · intro q hq
    rw [hout]
    by_cases hqf : q=flag
    · subst q; simp only [Function.update_self,hf]
    · rw [Function.update_of_ne hqf,hframe3 q hq,h2,Function.update_of_ne hqf,hframe1 q hq]
  · rw [hout,value_update_fresh _ _ flag _ hfs,hR3]

end SQIR.Shor.Arithmetic.ModularAdd

namespace SQIR.Shor.Arithmetic.Modular
open Ripple WordOps
set_option backward.isDefEq.respectTransparency false

/-- Concrete source-style arithmetic layout, without redundant whole-word swaps. -/
def modAdder (n : Nat) : Reversible.Circuit (total n) :=
  ModularAdd.circuit (carryWire n) (flagWire n) (addPairs n) (modulusPairs n)

@[simp] theorem valid_modAdder (n : Nat) : (modAdder n).Valid :=
  ModularAdd.valid _ _ _ _ (nodup_addPairs n) (nodup_modulusPairs n)

theorem modAdder_fresh (n : Nat) (i : Fin n) : dataWire n i∉(modAdder n).support := by
  apply ModularAdd.fresh
  · apply Fin.ne_of_val_ne
    have hi := i.isLt
    dsimp only [dataWire,carryWire,Fin.val_castAdd]
    omega
  · apply Fin.ne_of_val_ne
    have hi := i.isLt
    dsimp only [dataWire,flagWire,Fin.val_castAdd]
    omega
  · apply not_mem_addPairs_wires_of_lt
    have hi := i.isLt
    dsimp only [dataWire,Fin.val_castAdd,modulusStart]
    omega
  · apply not_mem_modulusPairs_wires_of_lt
    have hi := i.isLt
    dsimp only [dataWire,Fin.val_castAdd,modulusStart]
    omega

private theorem not_mem_accumulator_of_lt {n : Nat} (q : Fin (total n))
    (hq : q.val<accumulatorStart n) : q∉accumulatorWires n := by
  intro h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  have hv := congrArg Fin.val hi
  dsimp only [accumulatorWire] at hv
  omega

private theorem not_mem_accumulator_of_ge {n : Nat} (q : Fin (total n))
    (hq : constantStart n≤q.val) : q∉accumulatorWires n := by
  intro h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  have hv := congrArg Fin.val hi
  have hil := i.isLt
  dsimp only [accumulatorWire,constantStart,accumulatorStart] at *
  omega

/-- Full physical state contract for the modular addition used in multiplication. -/
theorem eval_modAdder {n x M y k : Nat}
    (hx : x<2^n) (hM0 : 0<M) (hM : M<2^n) (hy : y<M) (hk : k<M) :
    (modAdder n).eval (workingState n false false x M y k) =
      workingState n false false x M ((k+y)%M) k := by
  have hpow : 2^(width n)=4*2^n := by simp [width,Nat.pow_add]; omega
  have hMw : M<2^(width n) := by omega
  have hyw : y<2^(width n) := hy.trans hMw
  have hkw : k<2^(width n) := hk.trans hMw
  let s := workingState n false false x M y k
  have hvM : value (modulusWires n) s=M := by
    simp only [s,value_modulus_workingState,Nat.mod_eq_of_lt hMw]
  have hvk : value (constantWires n) s=k := by
    simp only [s,value_constant_workingState,Nat.mod_eq_of_lt hkw]
  have hvy : value (accumulatorWires n) s=y := by
    simp only [s,value_accumulator_workingState,Nat.mod_eq_of_lt hyw]
  have hh := ModularAdd.correct (carryWire n) (flagWire n) (addPairs n) (modulusPairs n)
    (nodup_addPairs n) (nodup_modulusPairs n) (by simp) s
    (by simp [s]) (by simp [s])
    (by simpa only [addPairs_fst,modulusPairs_fst,hvk,hvM] using hk)
    (by simpa only [addPairs_snd,modulusPairs_fst,hvy,hvM] using hy)
    (by simp only [modulusPairs_fst,length_addPairs,hvM]; omega)
  simp only [addPairs_snd] at hh
  have hf : ∀ q, q∉accumulatorWires n → (modAdder n).eval s q=s q := hh.1
  change (modAdder n).eval s = workingState n false false x M ((k+y)%M) k
  apply workingState_ext_values hx hMw ((Nat.mod_lt _ hM0).trans hMw) hkw
  · have he : value (dataWires n) ((modAdder n).eval s)=value (dataWires n) s := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hf
      apply not_mem_accumulator_of_lt
      have hi := i.isLt
      dsimp only [dataWire,Fin.val_castAdd,accumulatorStart,width]
      omega
    exact he.trans (by simp [s,Nat.mod_eq_of_lt hx])
  · rw [hf]
    · simp [s]
    · apply not_mem_accumulator_of_lt
      dsimp only [carryWire,accumulatorStart,width]
      omega
  · rw [hf]
    · simp [s]
    · apply not_mem_accumulator_of_lt
      dsimp only [flagWire,accumulatorStart,width]
      omega
  · have he : value (modulusWires n) ((modAdder n).eval s)=value (modulusWires n) s := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hf
      apply not_mem_accumulator_of_lt
      have hi := i.isLt
      dsimp only [modulusWire,modulusStart,accumulatorStart]
      omega
    exact he.trans hvM
  · change value (accumulatorWires n)
      ((ModularAdd.circuit (carryWire n) (flagWire n) (addPairs n) (modulusPairs n)).eval s)=_
    simpa only [addPairs_fst,modulusPairs_fst,hvk,hvy,hvM] using hh.2
  · have he : value (constantWires n) ((modAdder n).eval s)=value (constantWires n) s := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hf
      apply not_mem_accumulator_of_ge
      simp only [constantWire]
      omega
    exact he.trans hvk

end SQIR.Shor.Arithmetic.Modular
