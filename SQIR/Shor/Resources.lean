/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.Basic
public import SQIR.UnitaryOps.NativeControlAt

/-! # Resource bounds for the actual emitted native circuits

Counts refer to U3/CNOT instructions after structural lowering. In particular,
source extraction-gate constants are not treated as native instruction counts.
-/

@[expose] public section
namespace SQIR
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Number of actual one-qubit U3 leaves. -/
def NativeCircuit.singleCount {n : Nat} (c : NativeCircuit n) : Nat :=
  (List.map (fun g => match g with | .single .. => 1 | .cnot .. => 0) c).sum

/-- Number of actual CNOT leaves. -/
def NativeCircuit.cnotCount {n : Nat} (c : NativeCircuit n) : Nat :=
  (List.map (fun g => match g with | .single .. => 0 | .cnot .. => 1) c).sum

@[simp] theorem NativeCircuit.singleCount_nil {n : Nat} :
    singleCount ([] : NativeCircuit n) = 0 := rfl
@[simp] theorem NativeCircuit.cnotCount_nil {n : Nat} :
    cnotCount ([] : NativeCircuit n) = 0 := rfl
@[simp] theorem NativeCircuit.singleCount_single_cons {n : Nat} (q : Fin n)
    (θ φ lam : ℝ) (c : NativeCircuit n) :
    singleCount (.single q θ φ lam :: c) = 1 + singleCount c := rfl
@[simp] theorem NativeCircuit.singleCount_cnot_cons {n : Nat} (q t : Fin n)
    (h : q ≠ t) (c : NativeCircuit n) :
    singleCount (.cnot q t h :: c) = singleCount c := by simp [singleCount]
@[simp] theorem NativeCircuit.cnotCount_single_cons {n : Nat} (q : Fin n)
    (θ φ lam : ℝ) (c : NativeCircuit n) :
    cnotCount (.single q θ φ lam :: c) = cnotCount c := by simp [cnotCount]
@[simp] theorem NativeCircuit.cnotCount_cnot_cons {n : Nat} (q t : Fin n)
    (h : q ≠ t) (c : NativeCircuit n) :
    cnotCount (.cnot q t h :: c) = 1 + cnotCount c := rfl

@[simp] theorem NativeCircuit.singleCount_append {n : Nat} (c d : NativeCircuit n) :
    (c ++ d).singleCount = c.singleCount + d.singleCount := by
  simp [singleCount]
@[simp] theorem NativeCircuit.cnotCount_append {n : Nat} (c d : NativeCircuit n) :
    (c ++ d).cnotCount = c.cnotCount + d.cnotCount := by
  simp [cnotCount]

/-- All native instructions are counted exactly once. -/
theorem NativeCircuit.length_eq_counts {n : Nat} (c : NativeCircuit n) :
    c.length = c.singleCount + c.cnotCount := by
  induction c with
  | nil => rfl
  | cons g c ih => cases g <;> simp [ih] <;> omega

theorem NativeCircuit.cnotCount_le_length {n : Nat} (c : NativeCircuit n) :
    c.cnotCount ≤ c.length := by rw [length_eq_counts]; omega

@[simp] theorem NativeCircuit.singleCount_map {m n : Nat} (e : Fin m ↪ Fin n)
    (c : NativeCircuit m) : (map e c).singleCount = c.singleCount := by
  induction c with
  | nil => rfl
  | cons g c ih => cases g <;> simp [map_cons, NativeGate.map, ih]
@[simp] theorem NativeCircuit.cnotCount_map {m n : Nat} (e : Fin m ↪ Fin n)
    (c : NativeCircuit m) : (map e c).cnotCount = c.cnotCount := by
  induction c with
  | nil => rfl
  | cons g c ih => cases g <;> simp [map_cons, NativeGate.map, ih]

private theorem singleCount_control_gate {n : Nat} (g : NativeGate n) :
    (g.control).singleCount = match g with | .single .. => 4 | .cnot .. => 9 := by
  cases g <;> simp [NativeGate.control, nativeCU, nativeToffoli, toffoliMiddle,
    Circuit.toNative, nativeGateOfGate, NativeCircuit.singleCount]

private theorem cnotCount_control_gate {n : Nat} (g : NativeGate n) :
    (g.control).cnotCount = match g with | .single .. => 2 | .cnot .. => 6 := by
  cases g <;> simp [NativeGate.control, nativeCU, nativeToffoli, toffoliMiddle,
    Circuit.toNative, nativeGateOfGate, NativeCircuit.cnotCount]

@[simp] theorem NativeCircuit.singleCount_control {n : Nat} (c : NativeCircuit n) :
    c.control.singleCount = 4*c.singleCount + 9*c.cnotCount := by
  induction c with
  | nil => simp [control]
  | cons g c ih =>
    change NativeCircuit.singleCount (g.control ++ NativeCircuit.control c) = _
    rw [singleCount_append, ih, singleCount_control_gate]
    cases g <;> simp <;> omega

@[simp] theorem NativeCircuit.cnotCount_control {n : Nat} (c : NativeCircuit n) :
    c.control.cnotCount = 2*c.singleCount + 6*c.cnotCount := by
  induction c with
  | nil => simp [control]
  | cons g c ih =>
    change NativeCircuit.cnotCount (g.control ++ NativeCircuit.control c) = _
    rw [cnotCount_append, ih, cnotCount_control_gate]
    cases g <;> simp <;> omega

/-- A fresh coherent control really expands six instructions per U3 and fifteen per CNOT. -/
theorem NativeCircuit.length_control {n : Nat} (c : NativeCircuit n) :
    c.control.length = 6*c.singleCount + 15*c.cnotCount := by
  rw [length_eq_counts, singleCount_control, cnotCount_control]
  omega

theorem NativeCircuit.length_control_le {n : Nat} (c : NativeCircuit n) :
    c.control.length ≤ 15*c.length := by
  rw [length_control, length_eq_counts]
  omega

/-- The same bound applies to an existing fresh control wire. -/
theorem NativeCircuit.controlAt_length_le {n : Nat} (q : Fin n) (c : NativeCircuit n)
    (hq : c.Fresh q) : (c.controlAt q hq).length ≤ 15*c.length := by
  rw [controlAt_length]
  have hcost (cs : NativeCircuit n) :
      (List.map NativeGate.controlCost cs).sum ≤ 15*cs.length := by
    induction cs with
    | nil => simp
    | cons g cs ih =>
      cases g <;> simp only [List.map_cons, List.sum_cons, List.length_cons,
        NativeGate.controlCost] <;> omega
  exact hcost c

/-- Exact structural U3/CNOT counts, before building any matrix. -/
def UnitaryProgram.resourceProfile : {n : Nat} → UnitaryProgram n → Nat × Nat
  | _, .skip _ => (0,0)
  | _, .single .. => (1,0)
  | _, .cnot .. => (0,1)
  | _, .seq p q | _, .par p q =>
      (p.resourceProfile.1+q.resourceProfile.1, p.resourceProfile.2+q.resourceProfile.2)
  | _, .controlled p =>
      (4*p.resourceProfile.1+9*p.resourceProfile.2, 2*p.resourceProfile.1+6*p.resourceProfile.2)
  | _, .rename _ p => p.resourceProfile

theorem UnitaryProgram.lower_counts {n : Nat} (p : UnitaryProgram n) :
    (p.lower.singleCount, p.lower.cnotCount) = p.resourceProfile := by
  induction p with
  | skip => simp [lower, resourceProfile]
  | single => simp [lower, resourceProfile]
  | cnot => simp [lower, resourceProfile]
  | seq p q ih jh =>
    simp only [lower, NativeCircuit.singleCount_append, NativeCircuit.cnotCount_append,
      resourceProfile]
    rw [← ih, ← jh]
  | par p q ih jh =>
    simp only [lower, NativeCircuit.singleCount_append, NativeCircuit.cnotCount_append,
      NativeCircuit.singleCount_map, NativeCircuit.cnotCount_map, resourceProfile]
    rw [← ih, ← jh]
  | controlled p ih =>
    simp only [lower, NativeCircuit.singleCount_control, NativeCircuit.cnotCount_control,
      resourceProfile]
    rw [← ih]
  | rename e p ih => simp [lower, resourceProfile, ← ih]

@[simp] theorem UnitaryProgram.profile_dagger {n : Nat} (p : UnitaryProgram n) :
    p.dagger.resourceProfile = p.resourceProfile := by
  induction p <;> simp [dagger, resourceProfile, *, Nat.add_comm]

/-- Taking the actual structural adjoint preserves every native instruction count. -/
theorem UnitaryProgram.lower_length_dagger {n : Nat} (p : UnitaryProgram n) :
    p.dagger.lower.length = p.lower.length := by
  have h := (p.dagger.lower_counts).trans ((profile_dagger p).trans p.lower_counts.symm)
  rw [NativeCircuit.length_eq_counts, NativeCircuit.length_eq_counts]
  exact congrArg (fun c : Nat × Nat => c.1+c.2) h

@[simp] theorem UnitaryProgram.lower_length_cast {m n : Nat} (h : m=n)
    (p : UnitaryProgram m) : (p.cast h).lower.length = p.lower.length := by subst n; rfl

@[simp] theorem UnitaryProgram.lower_length_seq {n : Nat} (p q : UnitaryProgram n) :
    (p.seq q).lower.length = p.lower.length+q.lower.length := by simp [lower]

@[simp] theorem UnitaryProgram.lower_length_par {m n : Nat}
    (p : UnitaryProgram m) (q : UnitaryProgram n) :
    (p.par q).lower.length = p.lower.length+q.lower.length := by simp [lower]

@[simp] theorem UnitaryProgram.lower_length_skip (n : Nat) :
    (UnitaryProgram.skip n).lower.length = 0 := rfl

namespace Examples.QFT

theorem rotations_length (n : Nat) : (rotations n).lower.length = 5*n := by
  have h (qs : List (Fin n)) :
      (qs.foldr (fun q rest => UnitaryProgram.seq
        (Decompositions.CU1 (Real.pi/2^(q.val+1)) q.succ 0 (Fin.succ_ne_zero q)).toProgram rest)
        (.skip (n+1))).lower.length = 5*qs.length := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [ih, Nat.add_mul, Nat.mul_comm, Nat.add_comm]
  simpa only [rotations, List.length_finRange] using h (List.finRange n)

@[simp] theorem tailProgram_length {n : Nat} (p : UnitaryProgram n) :
    (tailProgram p).lower.length = p.lower.length := by
  simp [tailProgram, UnitaryProgram.lower]

/-- The emitted recursive Fourier core has quadratic native size. -/
theorem circuit_length_le (n : Nat) : (circuit n).lower.length ≤ 3*n^2 := by
  induction n with
  | zero => simp [circuit, UnitaryProgram.lower]
  | succ n ih =>
    simp only [circuit, UnitaryProgram.lower_length_seq, tailProgram_length,
      rotations_length]
    have hH : (UnitaryProgram.H (0 : Fin (n+1))).lower.length = 1 := rfl
    rw [hH]
    nlinarith

theorem permutationNetwork_length_le {n : Nat} (qs : List (Fin n))
    (p : Equiv.Perm (Fin n)) (h : ∀ {x}, p x ≠ x → x ∈ qs) :
    (permutationNetwork qs p h).lower.length ≤ 3*qs.length := by
  induction qs generalizing p with
  | nil => simp [permutationNetwork, UnitaryProgram.lower]
  | cons q qs ih =>
    simp only [permutationNetwork]
    split
    · have hi := ih p (fun {x} hx =>
        List.mem_of_ne_of_mem (fun he : x=q => by simp [he, ‹q=p q›.symm] at hx) (h hx))
      exact hi.trans (by simp)
    · rename_i hq
      rw [UnitaryProgram.lower_length_seq]
      have hc : ∀ {x}, (Equiv.swap q (p q)*p) x ≠ x → x ∈ qs := fun {x} hx =>
        List.mem_of_ne_of_mem (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).2
          (h (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).1)
      have hi := ih (Equiv.swap q (p q)*p) hc
      have hs : (UnitaryProgram.SWAP q (p q) hq).lower.length = 3 := by
        simp [UnitaryProgram.SWAP, SQIR.Circuit.toProgram]
      rw [hs]
      simp only [List.length_cons]
      omega

theorem reversal_length_le (n : Nat) : (reversal n).lower.length ≤ 3*n := by
  simpa only [reversal, List.length_finRange] using
    permutationNetwork_length_le (List.finRange n) (reversePositions n)
      (fun {_} _ => List.mem_finRange _)

/-- This includes physical bit reversal and the true structural adjoint. -/
theorem inverse_length_le (n : Nat) : (inverse n).lower.length ≤ 3*n^2+3*n := by
  rw [inverse, UnitaryProgram.lower_length_dagger, fourier,
    UnitaryProgram.lower_length_seq]
  exact Nat.add_le_add (circuit_length_le n) (reversal_length_le n)

end Examples.QFT

namespace Examples.QPE

theorem controlledTarget_length_le {m n : Nat} (W : UnitaryProgram n) (q : Fin m) :
    (controlledTarget W q).lower.length ≤ 15*W.lower.length := by
  rw [controlledTarget, UnitaryProgram.lower_controlAt]
  have h := NativeCircuit.controlAt_length_le (q.castAdd n)
    (UnitaryProgram.par (.skip m) W).lower (padded_fresh W q)
  simpa only [UnitaryProgram.lower, NativeCircuit.length_map, List.length_append,
    List.length_nil, zero_add] using h

theorem variablePowersList_length_le {m n : Nat} (W : Fin m → UnitaryProgram n)
    (qs : List (Fin m)) :
    (variablePowersList W qs).lower.length ≤
      15*(qs.map (fun q => (W q).lower.length)).sum := by
  induction qs with
  | nil => simp [variablePowersList, UnitaryProgram.lower]
  | cons q qs ih =>
    simp only [variablePowersList, UnitaryProgram.lower_length_seq, List.map_cons,
      List.sum_cons]
    have h := controlledTarget_length_le (W q) q
    omega

/-- Actual variable-power QPE has a native size bound linear in its supplied
multiplier costs and quadratic in the estimator width. -/
theorem variableCircuit_length_le {m n : Nat} (W : Fin m → UnitaryProgram n) :
    (variableCircuit W).lower.length ≤
      15*((List.finRange m).map (fun q => (W q).lower.length)).sum + 3*m^2+4*m := by
  have hW := variablePowersList_length_le W (List.finRange m)
  have hQ := QFT.inverse_length_le m
  have hH : (BernsteinVazirani.hadamards m).lower.length = m := by
    simp only [BernsteinVazirani.hadamards, NativeCircuit.lower_toProgram]
    exact Extraction.Checked.npar_native_count m .h
  simp only [variableCircuit, UnitaryProgram.lower_length_seq,
    UnitaryProgram.lower_length_par, hH, UnitaryProgram.lower_length_skip, add_zero]
  change m+((variablePowersList W (List.finRange m)).lower.length+
    (QFT.inverse m).lower.length) ≤ _
  omega

theorem variableCircuit_length_le_of_multiplier_bound {m n : Nat}
    (W : Fin m → UnitaryProgram n) (B : Nat) (hB : ∀ q, (W q).lower.length ≤ B) :
    (variableCircuit W).lower.length ≤ 15*m*B+3*m^2+4*m := by
  have hsum : ((List.finRange m).map (fun q => (W q).lower.length)).sum ≤ m*B := by
    calc
      _ ≤ ((List.finRange m).map (fun _ => B)).sum :=
        List.sum_le_sum (fun q _ => hB q)
      _ = _ := by simp
  exact (variableCircuit_length_le W).trans (by nlinarith)

end Examples.QPE

end SQIR
