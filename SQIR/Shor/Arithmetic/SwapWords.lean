/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularLayout
public import SQIR.Shor.RCIR.Native

/-! # Linear-size physical exchange of data and accumulator words -/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

/-- Exchange the first k pairs of disjoint data/accumulator wires. -/
def swapDataPrefix (n : Nat) : (k : Nat) → k ≤ n → Reversible.Circuit (total n)
  | 0, _ => .skip
  | k+1, hk => .seq (swapDataPrefix n k (by omega))
      (.swap (dataWire n ⟨k,by omega⟩)
        (accumulatorWire n ⟨k,by dsimp only [width]; omega⟩))

/-- Simultaneous state specification for the partial physical swap. -/
def exchangedPrefix (n k : Nat) (hk : k ≤ n) (z : Register (total n)) : Register (total n) :=
  fun q =>
    if h : q.val < k then z (accumulatorWire n ⟨q.val,by dsimp only [width]; omega⟩)
    else if h : accumulatorStart n ≤ q.val ∧ q.val < accumulatorStart n+k then
      z (dataWire n ⟨q.val-accumulatorStart n,by omega⟩)
    else z q

theorem valid_swapDataPrefix (n k : Nat) (hk : k ≤ n) : (swapDataPrefix n k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih (by omega), trivial⟩

theorem eval_swapDataPrefix (n k : Nat) : ∀ (hk : k ≤ n) (z : Register (total n)),
    (swapDataPrefix n k hk).eval z = exchangedPrefix n k hk z := by
  induction k with
  | zero =>
    intro hk z
    funext q
    simp only [swapDataPrefix,exchangedPrefix,Reversible.Circuit.eval, Nat.not_lt_zero,
      dite_false, Nat.add_zero]
    have h : ¬(accumulatorStart n ≤ q.val ∧ q.val < accumulatorStart n) := by omega
    rw [dite_eq_right h]
  | succ k ih =>
    intro hk z
    have hk' : k ≤ n := by omega
    let d : Fin (total n) := dataWire n ⟨k,by omega⟩
    let a : Fin (total n) := accumulatorWire n ⟨k,by dsimp only [width]; omega⟩
    change (Reversible.Circuit.swap d a).eval ((swapDataPrefix n k hk').eval z) = _
    rw [ih hk' z]
    funext q
    dsimp only [Reversible.Circuit.eval]
    have hdv : d.val = k := rfl
    have hav : a.val = accumulatorStart n+k := rfl
    have hkacc : k < accumulatorStart n := by dsimp only [accumulatorStart,width]; omega
    by_cases hqd : q=d
    · subst q
      simp only [ite_true]
      have haold : exchangedPrefix n k hk' z a = z a := by
        rw [exchangedPrefix, dite_eq_right (by rw [hav]; omega),
          dite_eq_right (by rw [hav]; omega)]
      have hdnew : exchangedPrefix n (k+1) hk z d = z a := by
        rw [exchangedPrefix, dite_eq_left (by rw [hdv]; omega)]
        congr 1
      rw [haold,hdnew]
    · by_cases hqa : q=a
      · subst q
        simp only [hqd,ite_false,ite_true]
        have hdold : exchangedPrefix n k hk' z d = z d := by
          rw [exchangedPrefix, dite_eq_right (by rw [hdv]; omega),
            dite_eq_right (by rw [hdv]; omega)]
        have hanew : exchangedPrefix n (k+1) hk z a = z d := by
          rw [exchangedPrefix, dite_eq_right (by rw [hav]; omega),
            dite_eq_left (by rw [hav]; omega)]
          congr 1
          apply Fin.ext
          change a.val-accumulatorStart n = d.val
          rw [hav,hdv]
          omega
        rw [hdold,hanew]
      · have hd : q.val ≠ k := by
          intro he
          apply hqd
          apply Fin.ext
          exact he
        have ha : q.val ≠ accumulatorStart n+k := by
          intro he
          apply hqa
          apply Fin.ext
          exact he
        have hc : q.val < k+1 ↔ q.val < k := by omega
        have hc' : q.val < accumulatorStart n+(k+1) ↔
            q.val < accumulatorStart n+k := by omega
        simp only [hqd,hqa,ite_false,exchangedPrefix,hc,hc']

def swapData (n : Nat) : Reversible.Circuit (total n) := swapDataPrefix n n (by omega)

@[simp] theorem valid_swapData (n : Nat) : (swapData n).Valid := valid_swapDataPrefix _ _ _

@[simp] theorem nativeBound_swapDataPrefix (n k : Nat) (hk : k ≤ n) :
    (swapDataPrefix n k hk).nativeBound = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [swapDataPrefix,Reversible.Circuit.nativeBound,ih]; omega

@[simp] theorem nativeBound_swapData (n : Nat) : (swapData n).nativeBound = 3*n :=
  nativeBound_swapDataPrefix _ _ _

@[simp] theorem eval_swapData_data (n : Nat) (z : Register (total n)) (i : Fin n) :
    (swapData n).eval z (dataWire n i) =
      z (accumulatorWire n ⟨i.val,by have := i.isLt; dsimp only [width]; omega⟩) := by
  rw [swapData,eval_swapDataPrefix,exchangedPrefix,
    dite_eq_left (show (dataWire n i).val<n from i.isLt)]
  rfl

theorem eval_swapData_accumulator_low (n : Nat) (z : Register (total n)) (i : Fin n) :
    (swapData n).eval z
      (accumulatorWire n ⟨i.val,by have := i.isLt; dsimp only [width]; omega⟩) = z (dataWire n i) := by
  rw [swapData,eval_swapDataPrefix,exchangedPrefix,
    dite_eq_right (by dsimp only [accumulatorWire,accumulatorStart,width]; omega),
    dite_eq_left (by have := i.isLt; dsimp only [accumulatorWire]; omega)]
  congr 1
  apply Fin.ext
  simp only [accumulatorWire,dataWire,Fin.val_mk,Fin.val_castAdd,Nat.add_sub_cancel_left]

/-- Every wire outside the two exchanged prefixes is an actual spectator. -/
theorem eval_swapData_outside {n : Nat} (z : Register (total n)) (q : Fin (total n))
    (hd : n ≤ q.val) (ha : q.val < accumulatorStart n ∨ accumulatorStart n+n ≤ q.val) :
    (swapData n).eval z q = z q := by
  rw [swapData,eval_swapDataPrefix,exchangedPrefix,dite_eq_right (by omega),
    dite_eq_right (by omega)]

/-- Padding bits remain zero, so exchanging only n physical pairs swaps full values. -/
theorem eval_swapData_halfState {n x y : Nat} (hx : x<2^n) (hy : y<2^n) :
    (swapData n).eval (halfState n x y) = halfState n y x := by
  rw [halfState_eq_workingState n y x]
  apply workingState_ext
  · intro i
    rw [eval_swapData_data,halfState_accumulator]
  · rw [eval_swapData_outside]
    · exact halfState_carry n x y
    · dsimp only [carryWire]; omega
    · left; dsimp only [carryWire,accumulatorStart,width]; omega
  · rw [eval_swapData_outside]
    · exact halfState_flag n x y
    · dsimp only [flagWire]; omega
    · left; dsimp only [flagWire,accumulatorStart,width]; omega
  · intro i
    rw [eval_swapData_outside]
    · simpa only [Nat.zero_testBit] using halfState_modulus n x y i
    · dsimp only [modulusWire,modulusStart]; omega
    · left
      have := i.isLt
      dsimp only [modulusWire,modulusStart,accumulatorStart]
      omega
  · intro i
    by_cases hi : i.val<n
    · let j : Fin n := ⟨i.val,hi⟩
      have he : accumulatorWire n i =
          accumulatorWire n ⟨j.val,by have := j.isLt; dsimp only [width]; omega⟩ := rfl
      rw [he,eval_swapData_accumulator_low,halfState_data]
    · rw [eval_swapData_outside]
      · rw [halfState_accumulator]
        have hni : n ≤ i.val := by omega
        have hpow : 2^n ≤ 2^i.val := Nat.pow_le_pow_right (by decide) hni
        rw [Nat.testBit_lt_two_pow (hy.trans_le hpow),Nat.testBit_lt_two_pow (hx.trans_le hpow)]
      · dsimp only [accumulatorWire,accumulatorStart,width]; omega
      · right; dsimp only [accumulatorWire]; omega
  · intro i
    rw [eval_swapData_outside]
    · simpa only [Nat.zero_testBit] using halfState_constant n x y i
    · dsimp only [constantWire,constantStart]; omega
    · right; dsimp only [constantWire,constantStart,accumulatorStart,width]; omega

end SQIR.Shor.Arithmetic.Modular
