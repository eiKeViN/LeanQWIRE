/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ExtrShor.SymbolicNative
public import SQIR.Shor.Resources

/-! # Executable exact-angle Fourier and variable-power QPE circuits

The generator manipulates only natural operands and rational multiples of pi.
Its realization is connected to the existing physical QFT/QPE semantics.
-/

@[expose] public section
namespace SQIR.Shor.SymbolicQPE
open Examples
set_option backward.isDefEq.respectTransparency false

private theorem lower_cast {m n : Nat} (h : m=n) (p : UnitaryProgram m) :
    (p.cast h).lower = h ▸ p.lower := by subst n; rfl

def hadamard {n : Nat} (q : Fin n) : SymbolicNative.Gate n := .single q (1/2) 0 1

def controlledPhase {n : Nat} (r : ℚ) (a b : Fin n) (hab : a ≠ b) : SymbolicNative.Circuit n :=
  [.single a 0 0 (r/2), .single b 0 0 (r/2), .cnot a b hab,
   .single b 0 0 (-r/2), .cnot a b hab]

theorem controlledPhase_realize {n : Nat} (r : ℚ) (a b : Fin n) (hab : a ≠ b) :
    (controlledPhase r a b hab).realize = Decompositions.CU1 (SymbolicNative.angle r) a b hab := by
  simp [controlledPhase, SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
    Decompositions.CU1, neg_div]

private theorem angle_inv_pow_two (k : Nat) :
    SymbolicNative.angle (1/(2^k : ℚ)) = Real.pi/(2^k : ℝ) := by
  simp [SymbolicNative.angle, div_eq_mul_inv, mul_comm]

def rotations (n : Nat) : SymbolicNative.Circuit (n+1) :=
  (List.finRange n).flatMap (fun q => controlledPhase (1/(2^(q.val+1) : ℚ))
    q.succ 0 (Fin.succ_ne_zero q))

theorem rotations_realize (n : Nat) : (rotations n).realize = (QFT.rotations n).lower := by
  have h (qs : List (Fin n)) :
      SymbolicNative.Circuit.realize (qs.flatMap (fun q : Fin n =>
        controlledPhase (1/(2^(q.val+1) : ℚ)) q.succ 0 (Fin.succ_ne_zero q))) =
      (qs.foldr (fun q rest => UnitaryProgram.seq
        (Decompositions.CU1 (Real.pi/2^(q.val+1)) q.succ 0 (Fin.succ_ne_zero q)).toProgram
        rest) (.skip (n+1))).lower := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.flatMap_cons, List.foldr_cons, SymbolicNative.Circuit.realize_append,
        controlledPhase_realize, angle_inv_pow_two, UnitaryProgram.lower,
        NativeCircuit.lower_toProgram, ih]
  exact h (List.finRange n)

/-- The recursive physical Fourier core, retaining every controlled phase. -/
def fourierCore : (n : Nat) → SymbolicNative.Circuit n
  | 0 => []
  | n+1 => [hadamard 0] ++ rotations n ++
      (SymbolicNative.Circuit.map (Fin.natAddEmb 1) (fourierCore n)).cast (by omega)

theorem fourierCore_realize (n : Nat) :
    (fourierCore n).realize = (QFT.circuit n).lower := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fourierCore, SymbolicNative.Circuit.realize_append, SymbolicNative.Circuit.realize_cons,
      SymbolicNative.Circuit.realize_nil, SymbolicNative.Gate.realize, hadamard, SymbolicNative.angle_half, SymbolicNative.angle_one,
      SymbolicNative.angle_zero, SymbolicNative.Circuit.realize_cast, SymbolicNative.Circuit.realize_map, ih,
      QFT.circuit, UnitaryProgram.lower, UnitaryProgram.H, QFT.tailProgram,
      lower_cast, rotations_realize]
    simp only [NativeCircuit.map, List.map_nil, List.nil_append, List.append_assoc]

/-- The same covered coordinate-permutation algorithm, now on executable rational gates. -/
def permutationNetwork {n : Nat} : (qs : List (Fin n)) → (p : Equiv.Perm (Fin n)) →
    (∀ {x}, p x ≠ x → x ∈ qs) → SymbolicNative.Circuit n
  | [], _, _ => []
  | q::qs, p, h =>
    if hq : q = p q then
      permutationNetwork qs p (fun {x} hx =>
        List.mem_of_ne_of_mem (fun he : x=q => by simp [he,hq.symm] at hx) (h hx))
    else permutationNetwork qs (Equiv.swap q (p q)*p) (fun {x} hx =>
      List.mem_of_ne_of_mem (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).2
        (h (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).1)) ++
      [.cnot q (p q) hq, .cnot (p q) q (Ne.symm hq), .cnot q (p q) hq]

theorem permutationNetwork_realize {n : Nat} (qs : List (Fin n))
    (p : Equiv.Perm (Fin n)) (h : ∀ {x}, p x ≠ x → x ∈ qs) :
    (permutationNetwork qs p h).realize = (QFT.permutationNetwork qs p h).lower := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [permutationNetwork, QFT.permutationNetwork]
    split
    · rename_i hq
      exact ih p (fun {x} hx =>
        List.mem_of_ne_of_mem (fun he : x=q => by simp [he,hq.symm] at hx) (h hx))
    · have hc : ∀ {x}, (Equiv.swap q (p q)*p) x ≠ x → x ∈ qs := fun {x} hx =>
        List.mem_of_ne_of_mem (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).2
          (h (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).1)
      simp only [SymbolicNative.Circuit.realize_append, ih _ hc, UnitaryProgram.lower,
        UnitaryProgram.SWAP, SQIR.Circuit.toProgram, NativeCircuit.lower_toProgram,
        SymbolicNative.Circuit.realize_cons, SymbolicNative.Circuit.realize_nil, SymbolicNative.Gate.realize,
        SQIR.Circuit.toNative, nativeGateOfGate, List.map_cons, List.map_nil]

def reversal (n : Nat) : SymbolicNative.Circuit n :=
  permutationNetwork (List.finRange n) (QFT.reversePositions n)
    (fun {_} _ => List.mem_finRange _)

@[simp] theorem reversal_realize (n : Nat) :
    (reversal n).realize = (QFT.reversal n).lower := permutationNetwork_realize _ _ _

def fourier (n : Nat) : SymbolicNative.Circuit n := fourierCore n ++ reversal n

@[simp] theorem fourier_realize (n : Nat) :
    (fourier n).realize = (QFT.fourier n).lower := by
  simp only [fourier, SymbolicNative.Circuit.realize_append, fourierCore_realize, reversal_realize,
    QFT.fourier, UnitaryProgram.lower]

def inverseFourier (n : Nat) : SymbolicNative.Circuit n := (fourier n).dagger

/-- The executable inverse list is exactly the inverse Fourier operator, with full phase. -/
theorem inverseFourier_matrix (n : Nat) :
    (inverseFourier n).realize.matrix = (QFT.inverse n).matrix := by
  rw [inverseFourier, SymbolicNative.Circuit.dagger_matrix, fourier_realize,
    UnitaryProgram.lower_correct, QFT.inverse, UnitaryProgram.matrix_dagger]

def hadamards (n : Nat) : SymbolicNative.Circuit n := (List.finRange n).map hadamard

theorem hadamards_realize (n : Nat) :
    (hadamards n).realize = (BernsteinVazirani.hadamards n).lower := by
  have hhalf : SymbolicNative.angle (2 : ℚ)⁻¹ = Real.pi/2 := by
    simpa only [one_div] using (SymbolicNative.angle_half 1).trans (by simp)
  simp [hadamards, SymbolicNative.Circuit.realize, hadamard, SymbolicNative.Gate.realize,
    BernsteinVazirani.hadamards, Extraction.Checked.npar,
    Extraction.Checked.lower_parallelList, Extraction.singleNative,
    List.map_map, Function.comp_def, hhalf]

theorem paddedFresh {m n : Nat} (W : SymbolicNative.Circuit n) (q : Fin m) :
    (SymbolicNative.Circuit.map (Fin.natAddEmb m) W).Fresh (q.castAdd n) := by
  intro g hg
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  have hne (t : Fin n) : q.castAdd n ≠ t.natAdd m := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  cases g <;> simp [SymbolicNative.Gate.Fresh, SymbolicNative.Gate.support,
    SymbolicNative.Gate.map, hne]

def controlledTarget {m n : Nat} (W : SymbolicNative.Circuit n) (q : Fin m) :
    SymbolicNative.Circuit (m+n) :=
  (SymbolicNative.Circuit.map (Fin.natAddEmb m) W).controlAt
    (q.castAdd n) (paddedFresh W q)

theorem controlledTarget_realize {m n : Nat} (W : SymbolicNative.Circuit n) (q : Fin m) :
    (controlledTarget W q).realize = (QPE.controlledTarget W.realize.toProgram q).lower := by
  rw [controlledTarget, SymbolicNative.Circuit.realize_controlAt,
    QPE.controlledTarget, UnitaryProgram.lower_controlAt]
  simp only [SymbolicNative.Circuit.realize_map, UnitaryProgram.lower,
    NativeCircuit.lower_toProgram, NativeCircuit.map_nil, List.nil_append]

def variablePowersList {m n : Nat} (W : Fin m → SymbolicNative.Circuit n) :
    List (Fin m) → SymbolicNative.Circuit (m+n)
  | [] => []
  | q::qs => controlledTarget (W q) q ++ variablePowersList W qs

theorem variablePowersList_realize {m n : Nat} (W : Fin m → SymbolicNative.Circuit n)
    (qs : List (Fin m)) : (variablePowersList W qs).realize =
      (QPE.variablePowersList (fun q => (W q).realize.toProgram) qs).lower := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [variablePowersList, SymbolicNative.Circuit.realize_append,
      controlledTarget_realize, QPE.variablePowersList, UnitaryProgram.lower, ih]

/-- The executable exact-angle QPE list for supplied executable modular powers. -/
def circuit {m n : Nat} (W : Fin m → SymbolicNative.Circuit n) :
    SymbolicNative.Circuit (m+n) :=
  SymbolicNative.Circuit.map (Fin.castAddEmb n) (hadamards m) ++
    variablePowersList W (List.finRange m) ++
    SymbolicNative.Circuit.map (Fin.castAddEmb n) (inverseFourier m)

/-- Every exact-angle instruction is connected to the already verified physical QPE. -/
theorem circuit_matrix {m n : Nat} (W : Fin m → SymbolicNative.Circuit n) :
    (circuit W).realize.matrix =
      (QPE.variableCircuit (fun q => (W q).realize.toProgram)).matrix := by
  have hfirst : (SymbolicNative.Circuit.map (Fin.castAddEmb n) (hadamards m)).realize.matrix =
      (UnitaryProgram.par (BernsteinVazirani.hadamards m) (.skip n)).matrix := by
    rw [SymbolicNative.Circuit.realize_map, NativeCircuit.matrix_map_left, hadamards_realize,
      UnitaryProgram.lower_correct]
    rfl
  have hlast : (SymbolicNative.Circuit.map (Fin.castAddEmb n) (inverseFourier m)).realize.matrix =
      (UnitaryProgram.par (QFT.inverse m) (.skip n)).matrix := by
    rw [SymbolicNative.Circuit.realize_map, NativeCircuit.matrix_map_left, inverseFourier_matrix]
    rfl
  simp only [circuit, SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
    hfirst, hlast, variablePowersList_realize, UnitaryProgram.lower_correct,
    QPE.variableCircuit, QPE.variablePowers, UnitaryProgram.matrix, mul_assoc]

theorem inverseFourier_length_le (n : Nat) :
    (inverseFourier n).length ≤ 3*n^2+3*n := by
  rw [inverseFourier, SymbolicNative.Circuit.length_dagger,
    ← SymbolicNative.Circuit.length_realize, fourier_realize]
  rw [QFT.fourier, UnitaryProgram.lower_length_seq]
  exact Nat.add_le_add (QFT.circuit_length_le n) (QFT.reversal_length_le n)

theorem controlledTarget_length_le {m n : Nat} (W : SymbolicNative.Circuit n) (q : Fin m) :
    (controlledTarget W q).length ≤ 15*W.length := by
  rw [← SymbolicNative.Circuit.length_realize, controlledTarget_realize]
  simpa only [NativeCircuit.lower_toProgram, SymbolicNative.Circuit.length_realize] using
    (QPE.controlledTarget_length_le W.realize.toProgram q)

theorem variablePowersList_length_le {m n : Nat} (W : Fin m → SymbolicNative.Circuit n)
    (qs : List (Fin m)) : (variablePowersList W qs).length ≤
      15*(qs.map (fun q => (W q).length)).sum := by
  induction qs with
  | nil => simp [variablePowersList]
  | cons q qs ih =>
    simp only [variablePowersList, List.length_append, List.map_cons, List.sum_cons]
    have h := controlledTarget_length_le (W q) q
    omega

/-- Count the actual executable emitted list, rather than transferring cost by semantic equality. -/
theorem circuit_length_le {m n : Nat} (W : Fin m → SymbolicNative.Circuit n) :
    (circuit W).length ≤
      15*((List.finRange m).map (fun q => (W q).length)).sum+3*m^2+4*m := by
  have hW := variablePowersList_length_le W (List.finRange m)
  have hQ := inverseFourier_length_le m
  simp only [circuit, List.length_append, SymbolicNative.Circuit.length_map,
    hadamards, List.length_map, List.length_finRange]
  omega

theorem circuit_length_le_of_multiplier_bound {m n : Nat}
    (W : Fin m → SymbolicNative.Circuit n) (B : Nat) (hB : ∀ q, (W q).length ≤ B) :
    (circuit W).length ≤ 15*m*B+3*m^2+4*m := by
  have hsum : ((List.finRange m).map (fun q => (W q).length)).sum ≤ m*B := by
    calc
      _ ≤ ((List.finRange m).map (fun _ => B)).sum := List.sum_le_sum (fun q _ => hB q)
      _ = _ := by simp
  exact (circuit_length_le W).trans (by nlinarith)

end SQIR.Shor.SymbolicQPE
