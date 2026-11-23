/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularWires
public import SQIR.Shor.Arithmetic.ModularAdd
public import ForMathlib.Data.Nat.ModEqArithmetic

/-! # Controlled constant modular-add loops

Each input bit controls one actual modular addition of a precomputed residue.
The constant word is prepared and unprepared around that addition. The input
word remains unchanged, and all arithmetic scratch returns to zero.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
open Ripple WordOps
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Prepare a known residue in the initially zero constant word. -/
def prepareConstant (n K : Nat) : Reversible.Circuit (total n) :=
  prepare (constantWires n) K

@[simp] theorem valid_prepareConstant (n K : Nat) : (prepareConstant n K).Valid := valid_prepare _ _

theorem prepareConstant_fresh {n : Nat} (K : Nat) (q : Fin (total n))
    (hq : q.val<constantStart n) : q∉(prepareConstant n K).support := by
  intro h
  have hm : q∈constantWires n := by
    simpa only [prepareConstant,List.mem_toFinset] using support_prepare (constantWires n) K h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  have hv := congrArg Fin.val hi
  dsimp only [constantWire] at hv
  omega

/-- The constant load is a real gate computation on the complete physical state. -/
theorem eval_prepareConstant {n x M y K : Nat} (c f : Bool)
    (hx : x<2^n) (hM : M<2^(width n)) (hy : y<2^(width n)) (hK : K<2^(width n)) :
    (prepareConstant n K).eval (workingState n c f x M y 0)=workingState n c f x M y K := by
  let z := workingState n c f x M y 0
  have hframe (q : Fin (total n)) (hq : q.val<constantStart n) :
      (prepareConstant n K).eval z q=z q :=
    Reversible.Circuit.eval_fresh _ _ _ (prepareConstant_fresh K q hq)
  apply workingState_ext_values hx hM hy hK
  · have he : value (dataWires n) ((prepareConstant n K).eval z)=value (dataWires n) z := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hframe
      have := i.isLt
      dsimp only [dataWire,Fin.val_castAdd,constantStart,width] at *
      omega
    exact he.trans (by simp only [z,value_data_workingState,Nat.mod_eq_of_lt hx])
  · exact (hframe (carryWire n) (by dsimp only [carryWire,constantStart,width]; omega)).trans
      (by simp only [z,workingState_carry])
  · exact (hframe (flagWire n) (by dsimp only [flagWire,constantStart,width]; omega)).trans
      (by simp only [z,workingState_flag])
  · have he : value (modulusWires n) ((prepareConstant n K).eval z)=value (modulusWires n) z := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hframe
      have := i.isLt
      dsimp only [modulusWire,constantStart,modulusStart,width] at *
      omega
    exact he.trans (by simp only [z,value_modulus_workingState,Nat.mod_eq_of_lt hM])
  · have he : value (accumulatorWires n) ((prepareConstant n K).eval z)=value (accumulatorWires n) z := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hframe
      have := i.isLt
      dsimp only [accumulatorWire,constantStart,accumulatorStart,width] at *
      omega
    exact he.trans (by simp only [z,value_accumulator_workingState,Nat.mod_eq_of_lt hy])
  · change value (constantWires n) ((prepare (constantWires n) K).eval z)=K
    rw [value_prepare_zero (constantWires n) (nodup_constantWires n) z]
    · simpa only [constantWires,List.length_ofFn] using Nat.mod_eq_of_lt hK
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      simp only [z,workingState_constant,Nat.zero_testBit]

/-- Unpreparing the actual loader restores the zero word even after accumulator changes. -/
theorem eval_unprepareConstant {n x M y K : Nat} (c f : Bool)
    (hx : x<2^n) (hM : M<2^(width n)) (hy : y<2^(width n)) (hK : K<2^(width n)) :
    (prepareConstant n K).inverse.eval (workingState n c f x M y K)=workingState n c f x M y 0 := by
  rw [←eval_prepareConstant c f hx hM hy hK,
    Reversible.Circuit.eval_inverse _ (valid_prepareConstant n K)]

/-- Prepare the fixed modulus in its initially zero physical word. -/
def prepareModulus (n M : Nat) : Reversible.Circuit (total n) := prepare (modulusWires n) M

@[simp] theorem valid_prepareModulus (n M : Nat) : (prepareModulus n M).Valid := valid_prepare _ _

theorem prepareModulus_fresh {n : Nat} (M : Nat) (q : Fin (total n))
    (hq : q.val<modulusStart n ∨ accumulatorStart n≤q.val) :
    q∉(prepareModulus n M).support := by
  intro h
  have hm : q∈modulusWires n := by
    simpa only [prepareModulus,List.mem_toFinset] using support_prepare (modulusWires n) M h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  have hv := congrArg Fin.val hi
  have hil := i.isLt
  dsimp only [modulusWire,modulusStart,accumulatorStart,width] at *
  omega

theorem eval_prepareModulus {n x M y : Nat} (c f : Bool)
    (hx : x<2^n) (hM : M<2^(width n)) (hy : y<2^(width n)) :
    (prepareModulus n M).eval (workingState n c f x 0 y 0)=workingState n c f x M y 0 := by
  let z := workingState n c f x 0 y 0
  have hframe (q : Fin (total n)) (hq : q.val<modulusStart n ∨ accumulatorStart n≤q.val) :
      (prepareModulus n M).eval z q=z q :=
    Reversible.Circuit.eval_fresh _ _ _ (prepareModulus_fresh M q hq)
  apply workingState_ext_values hx hM hy (by positivity)
  · have he : value (dataWires n) ((prepareModulus n M).eval z)=value (dataWires n) z := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hframe
      left
      have hi := i.isLt
      dsimp only [dataWire,Fin.val_castAdd,modulusStart]
      omega
    exact he.trans (by simp only [z,value_data_workingState,Nat.mod_eq_of_lt hx])
  · exact (hframe (carryWire n) (by left; dsimp only [carryWire,modulusStart]; omega)).trans
      (by simp only [z,workingState_carry])
  · exact (hframe (flagWire n) (by left; dsimp only [flagWire,modulusStart]; omega)).trans
      (by simp only [z,workingState_flag])
  · change value (modulusWires n) ((prepare (modulusWires n) M).eval z)=M
    rw [value_prepare_zero (modulusWires n) (nodup_modulusWires n) z]
    · simpa only [modulusWires,List.length_ofFn] using Nat.mod_eq_of_lt hM
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      simp only [z,workingState_modulus,Nat.zero_testBit]
  · have he : value (accumulatorWires n) ((prepareModulus n M).eval z)=value (accumulatorWires n) z := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hframe
      right
      dsimp only [accumulatorWire]
      omega
    exact he.trans (by simp only [z,value_accumulator_workingState,Nat.mod_eq_of_lt hy])
  · have he : value (constantWires n) ((prepareModulus n M).eval z)=value (constantWires n) z := by
      apply value_congr
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply hframe
      right
      dsimp only [constantWire,constantStart,accumulatorStart]
      omega
    exact he.trans (by simp only [z,value_constant_workingState,Nat.zero_mod])

theorem eval_unprepareModulus {n x M y : Nat} (c f : Bool)
    (hx : x<2^n) (hM : M<2^(width n)) (hy : y<2^(width n)) :
    (prepareModulus n M).inverse.eval (workingState n c f x M y 0)=workingState n c f x 0 y 0 := by
  rw [←eval_prepareModulus c f hx hM hy,
    Reversible.Circuit.eval_inverse _ (valid_prepareModulus n M)]

/-- One classical input bit controls one addition of its precomputed modular weight. -/
def weightedStep (n M C : Nat) (i : Fin n) : Reversible.Circuit (total n) :=
  let p := prepareConstant n ((C*2^i.val)%M)
  .seq p (.seq (.controlled (dataWire n i) (modAdder n)) p.inverse)

@[simp] theorem valid_weightedStep (n M C : Nat) (i : Fin n) : (weightedStep n M C i).Valid :=
  ⟨valid_prepareConstant _ _,⟨modAdder_fresh n i,valid_modAdder n⟩,
    (Reversible.Circuit.valid_inverse _).mpr (valid_prepareConstant _ _)⟩

/-- Every controlled weight addition restores its prepared constant and all flags. -/
theorem eval_weightedStep {n M C x y : Nat} (i : Fin n)
    (hx : x<2^n) (hM0 : 0<M) (hM : M<2^n) (hy : y<M) :
    (weightedStep n M C i).eval (workingState n false false x M y 0)=
      workingState n false false x M
        (if x.testBit i.val then (((C*2^i.val)%M)+y)%M else y) 0 := by
  have hMw : M<2^(width n) := by
    have hp : 2^n≤2^(width n) := Nat.pow_le_pow_right (by decide) (by dsimp only [width]; omega)
    exact hM.trans_le hp
  have hK : (C*2^i.val)%M<M := Nat.mod_lt _ hM0
  have hKw := hK.trans hMw
  have hyw := hy.trans hMw
  change (prepareConstant n ((C*2^i.val)%M)).inverse.eval
    ((Reversible.Circuit.controlled (dataWire n i) (modAdder n)).eval
      ((prepareConstant n ((C*2^i.val)%M)).eval (workingState n false false x M y 0)))=_
  rw [eval_prepareConstant false false hx hMw hyw hKw]
  simp only [Reversible.Circuit.eval,workingState_data]
  cases hbit : x.testBit i.val with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact eval_unprepareConstant false false hx hMw hyw hKw
  | true =>
    simp only [ite_true]
    rw [eval_modAdder hx hM0 hM hy hK]
    exact eval_unprepareConstant false false hx hMw ((Nat.mod_lt _ hM0).trans hMw) hKw

/-- The first k physical controlled additions, in increasing bit significance. -/
def summerPrefix (n M C : Nat) : (k : Nat)→k≤n→Reversible.Circuit (total n)
  | 0,_ => .skip
  | k+1,hk => .seq (summerPrefix n M C k (by omega))
      (weightedStep n M C ⟨k,by omega⟩)

@[simp] theorem valid_summerPrefix (n M C k : Nat) (hk : k≤n) :
    (summerPrefix n M C k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih (by omega),valid_weightedStep n M C _⟩

private theorem add_mod_acc (N K y S : Nat) :
    (K+(y+S)%N)%N=(y+(S+K))%N := by
  rw [Nat.add_mod,Nat.mod_mod,←Nat.add_mod]
  congr 1
  omega

/-- Loop invariant on the actual complete arithmetic state. -/
theorem eval_summerPrefix {n M C x y : Nat} (k : Nat) (hk : k≤n)
    (hx : x<2^n) (hM0 : 0<M) (hM : M<2^n) (hy : y<M) :
    (summerPrefix n M C k hk).eval (workingState n false false x M y 0)=
      workingState n false false x M
        ((y+∑ i∈Finset.range k,if x.testBit i then (C*2^i)%M else 0)%M) 0 := by
  induction k with
  | zero => simp [summerPrefix,Reversible.Circuit.eval,Nat.mod_eq_of_lt hy]
  | succ k ih =>
    have hk' : k≤n := by omega
    rw [summerPrefix,Reversible.Circuit.eval,ih hk',
      eval_weightedStep _ hx hM0 hM (Nat.mod_lt _ hM0),Finset.sum_range_succ]
    cases hbit : x.testBit k with
    | false => simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
    | true =>
      simp only [ite_true]
      rw [add_mod_acc]

/-- The multiplier half: prepare M, run linear many controlled residue additions,
then unprepare M. All arithmetic workspace returns to zero. -/
def modularSummer (n M C : Nat) : Reversible.Circuit (total n) :=
  .seq (prepareModulus n M) (.seq (summerPrefix n M C n (Nat.le_refl _))
    (prepareModulus n M).inverse)

@[simp] theorem valid_modularSummer (n M C : Nat) : (modularSummer n M C).Valid :=
  ⟨valid_prepareModulus _ _,valid_summerPrefix n M C n (Nat.le_refl _),
    (Reversible.Circuit.valid_inverse _).mpr (valid_prepareModulus _ _)⟩

/-- The actual efficient half multiplier computes C*x mod M with clean scratch. -/
theorem eval_modularSummer {n M C x : Nat} (hx : x<2^n) (hM0 : 0<M) (hM : M<2^n) :
    (modularSummer n M C).eval (halfState n x 0)=halfState n x ((C*x)%M) := by
  have hMw : M<2^(width n) := by
    exact hM.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [width]; omega))
  rw [halfState_eq_workingState,halfState_eq_workingState]
  change (prepareModulus n M).inverse.eval
    ((summerPrefix n M C n (Nat.le_refl _)).eval
      ((prepareModulus n M).eval (workingState n false false x 0 0 0)))=_
  rw [eval_prepareModulus false false hx hMw (by positivity),
    eval_summerPrefix n (Nat.le_refl _) hx hM0 hM hM0]
  simp only [Nat.zero_add]
  have hsum : (∑ i∈Finset.range n,if x.testBit i then (C*2^i)%M else 0)%M=(C*x)%M := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Nat.sum_modular_bit_weights hx
  rw [hsum,eval_unprepareModulus false false hx hMw ((Nat.mod_lt _ hM0).trans hMw)]

end SQIR.Shor.Arithmetic.Modular
