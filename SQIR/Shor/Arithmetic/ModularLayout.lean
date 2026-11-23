/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.WordSemantics
public import SQIR.Shor.ReversibleSyntax
public import SQIR.Shor.Arithmetic.WordOps

/-! # Physical words for clean constant modular multiplication

The external data prefix has n wires. Arithmetic uses two flag wires and three
words of width n+2: modulus, accumulator and a prepared classical constant. The
two padding bits make every modular-add comparison independent of overflow.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

def width (n : Nat) : Nat := n+2
def workspace (n : Nat) : Nat := 2+3*width n
def total (n : Nat) : Nat := n+workspace n
def modulusStart (n : Nat) : Nat := n+2
def accumulatorStart (n : Nat) : Nat := n+2+width n
def constantStart (n : Nat) : Nat := n+2+2*width n

@[simp] theorem workspace_eq (n : Nat) : workspace n = 3*n+8 := by dsimp only [workspace,width]; omega
@[simp] theorem total_eq (n : Nat) : total n = 4*n+8 := by simp only [total,workspace_eq]; omega

def dataWire (n : Nat) (i : Fin n) : Fin (total n) := i.castAdd (workspace n)
def carryWire (n : Nat) : Fin (total n) := ⟨n, by dsimp only [total,workspace,width]; omega⟩
def flagWire (n : Nat) : Fin (total n) := ⟨n+1, by dsimp only [total,workspace,width]; omega⟩
def modulusWire (n : Nat) (i : Fin (width n)) : Fin (total n) :=
  ⟨modulusStart n+i.val, by have := i.isLt; simp only [total,workspace,modulusStart,width] at *; omega⟩
def accumulatorWire (n : Nat) (i : Fin (width n)) : Fin (total n) :=
  ⟨accumulatorStart n+i.val, by have := i.isLt; simp only [total,workspace,accumulatorStart,width] at *; omega⟩
def constantWire (n : Nat) (i : Fin (width n)) : Fin (total n) :=
  ⟨constantStart n+i.val, by have := i.isLt; simp only [total,workspace,constantStart,width] at *; omega⟩

def dataWires (n : Nat) : List (Fin (total n)) := List.ofFn (dataWire n)
def modulusWires (n : Nat) : List (Fin (total n)) := List.ofFn (modulusWire n)
def accumulatorWires (n : Nat) : List (Fin (total n)) := List.ofFn (accumulatorWire n)
def constantWires (n : Nat) : List (Fin (total n)) := List.ofFn (constantWire n)

/-- All arithmetic working registers, with arbitrary (possibly dirty) values. -/
def workingState (n : Nat) (carry flag : Bool) (x M y k : Nat) : Register (total n) := fun q =>
  if q.val < n then x.testBit q.val
  else if q.val = n then carry
  else if q.val = n+1 then flag
  else if modulusStart n ≤ q.val ∧ q.val < accumulatorStart n then
    M.testBit (q.val-modulusStart n)
  else if accumulatorStart n ≤ q.val ∧ q.val < constantStart n then
    y.testBit (q.val-accumulatorStart n)
  else if constantStart n ≤ q.val then k.testBit (q.val-constantStart n)
  else false

@[simp] theorem workingState_data (n : Nat) (c f : Bool) (x M y k : Nat) (i : Fin n) :
    workingState n c f x M y k (dataWire n i) = x.testBit i.val := by
  simp [workingState,dataWire,i.isLt]

@[simp] theorem workingState_carry (n : Nat) (c f : Bool) (x M y k : Nat) :
    workingState n c f x M y k (carryWire n) = c := by
  simp [workingState,carryWire]

@[simp] theorem workingState_flag (n : Nat) (c f : Bool) (x M y k : Nat) :
    workingState n c f x M y k (flagWire n) = f := by
  simp [workingState,flagWire]

@[simp] theorem workingState_modulus (n : Nat) (c f : Bool) (x M y k : Nat)
    (i : Fin (width n)) : workingState n c f x M y k (modulusWire n i) = M.testBit i.val := by
  have hi := i.isLt
  have hd : ¬ modulusStart n+i.val < n := by dsimp only [modulusStart]; omega
  have hc : modulusStart n+i.val ≠ n := by dsimp only [modulusStart]; omega
  have hf : modulusStart n+i.val ≠ n+1 := by dsimp only [modulusStart]; omega
  have hm : modulusStart n ≤ modulusStart n+i.val ∧
      modulusStart n+i.val < accumulatorStart n := by
    simp only [modulusStart,accumulatorStart] at *
    omega
  simp [workingState,modulusWire,hd,hc,hf,hm]

@[simp] theorem workingState_accumulator (n : Nat) (c f : Bool) (x M y k : Nat)
    (i : Fin (width n)) : workingState n c f x M y k (accumulatorWire n i) = y.testBit i.val := by
  have hi := i.isLt
  have hd : ¬ accumulatorStart n+i.val < n := by dsimp only [accumulatorStart,width]; omega
  have hc : accumulatorStart n+i.val ≠ n := by dsimp only [accumulatorStart,width]; omega
  have hf : accumulatorStart n+i.val ≠ n+1 := by dsimp only [accumulatorStart,width]; omega
  have hm : ¬ accumulatorStart n+i.val < accumulatorStart n := by omega
  have ha : accumulatorStart n ≤ accumulatorStart n+i.val ∧
      accumulatorStart n+i.val < constantStart n := by
    simp only [accumulatorStart,constantStart] at *
    omega
  simp [workingState,accumulatorWire,hd,hc,hf,hm,ha]

@[simp] theorem workingState_constant (n : Nat) (c f : Bool) (x M y k : Nat)
    (i : Fin (width n)) : workingState n c f x M y k (constantWire n i) = k.testBit i.val := by
  have hd : ¬ constantStart n+i.val < n := by dsimp only [constantStart,width]; omega
  have hc : constantStart n+i.val ≠ n := by dsimp only [constantStart,width]; omega
  have hf : constantStart n+i.val ≠ n+1 := by dsimp only [constantStart,width]; omega
  have hm : ¬ constantStart n+i.val < accumulatorStart n := by
    simp [constantStart,accumulatorStart,width]; omega
  have ha : ¬ constantStart n+i.val < constantStart n := by omega
  simp [workingState,constantWire,hd,hc,hf,hm,ha]

/-- Pointwise views of the six disjoint blocks determine the complete physical state. -/
theorem workingState_ext {n : Nat} {c f : Bool} {x M y k : Nat} {z : Register (total n)}
    (hd : ∀ i, z (dataWire n i) = x.testBit i.val)
    (hc : z (carryWire n) = c) (hf : z (flagWire n) = f)
    (hm : ∀ i, z (modulusWire n i) = M.testBit i.val)
    (ha : ∀ i, z (accumulatorWire n i) = y.testBit i.val)
    (hk : ∀ i, z (constantWire n i) = k.testBit i.val) :
    z = workingState n c f x M y k := by
  funext q
  by_cases hdata : q.val < n
  · let i : Fin n := ⟨q.val,hdata⟩
    have hq : q = dataWire n i := Fin.ext rfl
    rw [hq,workingState_data]
    exact hd i
  by_cases hcarry : q.val = n
  · have hq : q = carryWire n := Fin.ext hcarry
    rw [hq,workingState_carry]
    exact hc
  by_cases hflag : q.val = n+1
  · have hq : q = flagWire n := Fin.ext hflag
    rw [hq,workingState_flag]
    exact hf
  by_cases hmod : q.val < accumulatorStart n
  · have hl : modulusStart n ≤ q.val := by dsimp only [modulusStart]; omega
    let i : Fin (width n) := ⟨q.val-modulusStart n, by
      simp only [accumulatorStart,modulusStart] at *; omega⟩
    have hq : q = modulusWire n i := by apply Fin.ext; dsimp [modulusWire,i]; omega
    rw [hq,workingState_modulus]
    exact hm i
  by_cases hacc : q.val < constantStart n
  · have hl : accumulatorStart n ≤ q.val := by omega
    let i : Fin (width n) := ⟨q.val-accumulatorStart n, by
      simp only [constantStart,accumulatorStart] at *; omega⟩
    have hq : q = accumulatorWire n i := by apply Fin.ext; dsimp [accumulatorWire,i]; omega
    rw [hq,workingState_accumulator]
    exact ha i
  · have hl : constantStart n ≤ q.val := by omega
    have hlt := q.isLt
    let i : Fin (width n) := ⟨q.val-constantStart n, by
      simp only [total,workspace,constantStart] at *; omega⟩
    have hq : q = constantWire n i := by apply Fin.ext; dsimp [constantWire,i]; omega
    rw [hq,workingState_constant]
    exact hk i

/-- Canonical state of the two live values; every arithmetic flag/constant is zero. -/
def halfState (n x y : Nat) : Register (total n) := fun q =>
  if q.val < n then x.testBit q.val
  else if accumulatorStart n ≤ q.val ∧ q.val < accumulatorStart n+width n then
    y.testBit (q.val-accumulatorStart n)
  else false

@[simp] theorem halfState_data (n x y : Nat) (i : Fin n) :
    halfState n x y (dataWire n i) = x.testBit i.val := by
  simp [halfState,dataWire,i.isLt]

@[simp] theorem halfState_accumulator (n x y : Nat) (i : Fin (width n)) :
    halfState n x y (accumulatorWire n i) = y.testBit i.val := by
  have hi := i.isLt
  simp only [halfState, accumulatorWire]
  have hn : ¬ accumulatorStart n+i.val < n := by dsimp only [accumulatorStart,width]; omega
  simp [hn, hi]

@[simp] theorem halfState_carry (n x y : Nat) : halfState n x y (carryWire n) = false := by
  have ha : ¬ accumulatorStart n ≤ n := by dsimp only [accumulatorStart,width]; omega
  simp [halfState,carryWire,ha]

@[simp] theorem halfState_flag (n x y : Nat) : halfState n x y (flagWire n) = false := by
  have ha : ¬ accumulatorStart n ≤ n+1 := by dsimp only [accumulatorStart,width]; omega
  simp [halfState,flagWire,ha]

@[simp] theorem halfState_modulus (n x y : Nat) (i : Fin (width n)) :
    halfState n x y (modulusWire n i) = false := by
  have hi := i.isLt
  simp only [halfState,modulusWire]
  have hn : ¬ modulusStart n+i.val < n := by dsimp only [modulusStart]; omega
  have ha : ¬ accumulatorStart n ≤ modulusStart n+i.val := by
    simp only [accumulatorStart,modulusStart] at *
    omega
  simp [hn,ha]

@[simp] theorem halfState_constant (n x y : Nat) (i : Fin (width n)) :
    halfState n x y (constantWire n i) = false := by
  have hi := i.isLt
  simp only [halfState,constantWire]
  have hn : ¬ constantStart n+i.val < n := by dsimp only [constantStart,width]; omega
  have ha : ¬ constantStart n+i.val < accumulatorStart n+width n := by
    simp only [constantStart,accumulatorStart]
    omega
  simp [hn,ha]

/-- The half multiplier's normal form is a working state with zero temporary values. -/
theorem halfState_eq_workingState (n x y : Nat) :
    halfState n x y = workingState n false false x 0 y 0 := by
  apply workingState_ext <;> simp

/-- The clean internal input is exactly the existing LE data encoding plus zero scratch. -/
theorem halfState_zero (n x : Nat) :
    halfState n x 0 = (Register.splitAdd n (workspace n)).symm
      (Register.ofNatLE n x, fun _ => false) := by
  apply (Register.splitAdd n (workspace n)).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rw [Register.splitAdd_left]
    change halfState n x 0 (dataWire n i) = Register.ofNatLE n x i
    simp
  · funext i
    rw [Register.splitAdd_right]
    change halfState n x 0 (i.natAdd n) = false
    simp [halfState]

@[simp] theorem value_data_workingState (n : Nat) (c f : Bool) (x M y k : Nat) :
    Ripple.value (dataWires n) (workingState n c f x M y k) = x%2^n := by
  rw [dataWires,Ripple.value_ofFn]
  have h : workingState n c f x M y k ∘ dataWire n = Register.ofNatLE n x := by
    funext i
    simp [Function.comp_apply]
  rw [h,Register.toBitVecLE_ofNatLE]

@[simp] theorem value_modulus_workingState (n : Nat) (c f : Bool) (x M y k : Nat) :
    Ripple.value (modulusWires n) (workingState n c f x M y k) = M%2^(width n) := by
  rw [modulusWires,Ripple.value_ofFn]
  have h : workingState n c f x M y k ∘ modulusWire n = Register.ofNatLE (width n) M := by
    funext i
    simp [Function.comp_apply]
  rw [h,Register.toBitVecLE_ofNatLE]

@[simp] theorem value_accumulator_workingState (n : Nat) (c f : Bool) (x M y k : Nat) :
    Ripple.value (accumulatorWires n) (workingState n c f x M y k) = y%2^(width n) := by
  rw [accumulatorWires,Ripple.value_ofFn]
  have h : workingState n c f x M y k ∘ accumulatorWire n = Register.ofNatLE (width n) y := by
    funext i
    simp [Function.comp_apply]
  rw [h,Register.toBitVecLE_ofNatLE]

@[simp] theorem value_constant_workingState (n : Nat) (c f : Bool) (x M y k : Nat) :
    Ripple.value (constantWires n) (workingState n c f x M y k) = k%2^(width n) := by
  rw [constantWires,Ripple.value_ofFn]
  have h : workingState n c f x M y k ∘ constantWire n = Register.ofNatLE (width n) k := by
    funext i
    simp [Function.comp_apply]
  rw [h,Register.toBitVecLE_ofNatLE]

/-- Integer views and flag coordinates are a complete arithmetic state interface. -/
theorem workingState_ext_values {n : Nat} {c f : Bool} {x M y k : Nat} {z : Register (total n)}
    (hx : x<2^n) (hM : M<2^(width n)) (hy : y<2^(width n)) (hk : k<2^(width n))
    (hd : Ripple.value (dataWires n) z = x)
    (hc : z (carryWire n) = c) (hf : z (flagWire n) = f)
    (hm : Ripple.value (modulusWires n) z = M)
    (ha : Ripple.value (accumulatorWires n) z = y)
    (hconst : Ripple.value (constantWires n) z = k) : z = workingState n c f x M y k := by
  apply workingState_ext
  · intro i
    have he : Ripple.value (dataWires n) z =
        Ripple.value (dataWires n) (workingState n c f x M y k) := by
      rw [value_data_workingState,Nat.mod_eq_of_lt hx,hd]
    have h := (WordOps.value_eq_iff _ _ _).mp he (dataWire n i) (by apply List.mem_ofFn.mpr; exact ⟨i,rfl⟩)
    simpa only [workingState_data] using h
  · exact hc
  · exact hf
  · intro i
    have he : Ripple.value (modulusWires n) z =
        Ripple.value (modulusWires n) (workingState n c f x M y k) := by
      rw [value_modulus_workingState,Nat.mod_eq_of_lt hM,hm]
    have h := (WordOps.value_eq_iff _ _ _).mp he (modulusWire n i) (by apply List.mem_ofFn.mpr; exact ⟨i,rfl⟩)
    simpa only [workingState_modulus] using h
  · intro i
    have he : Ripple.value (accumulatorWires n) z =
        Ripple.value (accumulatorWires n) (workingState n c f x M y k) := by
      rw [value_accumulator_workingState,Nat.mod_eq_of_lt hy,ha]
    have h := (WordOps.value_eq_iff _ _ _).mp he (accumulatorWire n i) (by apply List.mem_ofFn.mpr; exact ⟨i,rfl⟩)
    simpa only [workingState_accumulator] using h
  · intro i
    have he : Ripple.value (constantWires n) z =
        Ripple.value (constantWires n) (workingState n c f x M y k) := by
      rw [value_constant_workingState,Nat.mod_eq_of_lt hk,hconst]
    have h := (WordOps.value_eq_iff _ _ _).mp he (constantWire n i) (by apply List.mem_ofFn.mpr; exact ⟨i,rfl⟩)
    simpa only [workingState_constant] using h

end SQIR.Shor.Arithmetic.Modular
