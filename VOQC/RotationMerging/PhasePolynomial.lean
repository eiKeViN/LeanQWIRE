/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! # Affine Boolean parities and exact phase-polynomial transport

Parity coefficients live in GF(2), with an explicit affine offset for X. Unknown rows are tracked
separately: H invalidates only its own wire, and CNOT propagates unknown control dependence.
Known rows constrain every nonzero matrix coefficient, including prefixes containing H gates.
-/

@[expose] public section
namespace VOQC.PhasePolynomial
open SQIR
set_option backward.isDefEq.respectTransparency false

abbrev Bit := ZMod 2

def bit (z : Bit) : Bool := decide (z=1)
def ofBool (b : Bool) : Bit := if b then 1 else 0

@[simp] theorem bit_ofBool (b : Bool) : bit (ofBool b) = b := by cases b <;> rfl

theorem bit_add (z w : Bit) : bit (z+w) = (bit z ^^ bit w) := by
  fin_cases z <;> fin_cases w <;> decide

structure Affine (n : Nat) where
  coefficient : Fin n → Bit
  offset : Bit

/-- Avoid transporting computational data along function-extensional equality proofs. -/
instance {n : Nat} : DecidableEq (Affine n) := fun a b =>
  if hc : a.coefficient = b.coefficient then
    if ho : a.offset = b.offset then
      isTrue (by cases a;cases b;congr)
    else isFalse (fun h => ho (congrArg Affine.offset h))
  else isFalse (fun h => hc (congrArg Affine.coefficient h))

def Affine.variable {n : Nat} (q : Fin n) : Affine n :=
  ⟨fun i => if q=i then 1 else 0,0⟩

def Affine.add {n : Nat} (p r : Affine n) : Affine n :=
  ⟨fun i => p.coefficient i + r.coefficient i,p.offset+r.offset⟩

def Affine.toggle {n : Nat} (p : Affine n) : Affine n :=
  ⟨p.coefficient,p.offset+1⟩

def Affine.evalZ {n : Nat} (p : Affine n) (x : Register n) : Bit :=
  p.offset + ∑ i, p.coefficient i * ofBool (x i)

def Affine.eval {n : Nat} (p : Affine n) (x : Register n) : Bool := bit (p.evalZ x)

@[simp] theorem Affine.eval_variable {n : Nat} (q : Fin n) (x : Register n) :
    (Affine.variable q).eval x = x q := by
  simp [Affine.eval,Affine.evalZ,Affine.variable]

theorem Affine.eval_add {n : Nat} (p r : Affine n) (x : Register n) :
    (p.add r).eval x = (p.eval x ^^ r.eval x) := by
  have hz : (p.add r).evalZ x = p.evalZ x + r.evalZ x := by
    simp only [evalZ,add,add_mul,Finset.sum_add_distrib]
    ring
  simp only [eval,hz,bit_add]

@[simp] theorem Affine.eval_toggle {n : Nat} (p : Affine n) (x : Register n) :
    p.toggle.eval x = Bool.not (p.eval x) := by
  have hz : p.toggle.evalZ x = p.evalZ x + 1 := by simp only [evalZ,toggle]; ring
  simp only [eval,hz,bit_add]
  cases bit (p.evalZ x) <;> rfl

abbrev State (n : Nat) := Fin n → Option (Affine n)

def initial (n : Nat) : State n := fun q => some (Affine.variable q)

def combine {n : Nat} (p r : Option (Affine n)) : Option (Affine n) := do
  let p ← p
  let r ← r
  pure (p.add r)

def step {n : Nat} (s : State n) : Gate n → State n
  | .h q => Function.update s q none
  | .x q => Function.update s q ((s q).map Affine.toggle)
  | .phase .. | .z _ => s
  | .cx c t _ => Function.update s t (combine (s c) (s t))

def track {n : Nat} (s : State n) (c : Circuit n) : State n := c.foldl step s

/-- The independently interpreted parity of every known output row. -/
def Known {n : Nat} (M : Matrix (Register n) (Register n) ℂ) (s : State n) : Prop :=
  ∀ q p, s q = some p → ∀ a b, a q ≠ p.eval b → M a b = 0

noncomputable def E (angle : ℚ) : ℂ :=
  Complex.exp ((((angle : ℝ)*Real.pi : ℝ) : ℂ)*Complex.I)

@[simp] theorem E_zero : E 0 = 1 := by simp [E]
theorem E_add (a b : ℚ) : E (a+b) = E a * E b := by
  simp [E,Rat.cast_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_mul_apply {n : Nat} (angle : ℚ) (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Gate.phase angle q).matrix.val * M) a b = E (if a q then angle else 0) * M a b := by
  rw [Gate.phase_matrix_diagonal,Matrix.diagonal_mul]
  cases h : a q <;> simp [qubitUnitary,Qubit.phaseQ,Qubit.phase,finTwoEquiv,E]

theorem phase_diagonal {n : Nat} (angle : ℚ) (q : Fin n) :
    (Gate.phase angle q).matrix.val =
      Matrix.diagonal (fun a : Register n => E (if a q then angle else 0)) := by
  ext a b
  have h := phase_mul_apply angle q (1 : Matrix (Register n) (Register n) ℂ) a b
  simpa [Matrix.diagonal_apply,Matrix.one_apply] using h

theorem known_one (n : Nat) : Known (1 : Matrix (Register n) (Register n) ℂ) (initial n) := by
  intro q p hp a b hne
  have he : Affine.variable q = p := Option.some.inj hp
  subst p
  have hab : a ≠ b := fun h => hne (by simpa using congrFun h q)
  simp [hab]

theorem Known.phase {n : Nat} {M : Matrix (Register n) (Register n) ℂ} {s : State n}
    (h : Known M s) (angle : ℚ) (q : Fin n) :
    Known ((Gate.phase angle q).matrix.val * M) s := by
  intro r p hr a b hne
  rw [phase_mul_apply,h r p hr a b hne,mul_zero]

theorem Known.hadamard {n : Nat} {M : Matrix (Register n) (Register n) ℂ} {s : State n}
    (h : Known M s) (q : Fin n) :
    Known ((Gate.h q).matrix.val * M) (Function.update s q none) := by
  intro r p hr a b hne
  have hrq : r ≠ q := by intro he; subst r; simp at hr
  have hr' : s r = some p := by simpa [Function.update_of_ne hrq] using hr
  change ((Matrix.unitaryAt q (qubitUnitary Qubit.H)).val * M) a b = 0
  rw [Matrix.unitaryAt_mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  have he : (Function.update a q v) r ≠ p.eval b := by simpa [Function.update_of_ne hrq] using hne
  rw [h r p hr' _ b he,mul_zero]

theorem Known.x {n : Nat} {M : Matrix (Register n) (Register n) ℂ} {s : State n}
    (h : Known M s) (q : Fin n) :
    Known ((Gate.x q).matrix.val * M) (Function.update s q ((s q).map Affine.toggle)) := by
  intro r p hr a b hne
  change ((Matrix.unitaryAt q (qubitUnitary Qubit.X)).val * M) a b = 0
  rw [x_mul_apply]
  by_cases hrq : r = q
  · subst r
    cases hs : s q with
    | none => simp [hs] at hr
    | some p' =>
      have hp : p'.toggle = p := by simpa [hs] using hr
      subst p
      apply h q p' hs
      have he : (Bool.not (a q)) ≠ p'.eval b := by
        intro he
        apply hne
        simp only [Affine.eval_toggle]
        cases ha : a q <;> cases hp : p'.eval b <;> simp_all
      simpa only [Function.update_self] using he
  · apply h r p (by simpa [Function.update_of_ne hrq] using hr)
    simpa [Function.update_of_ne hrq] using hne

theorem Known.cnot {n : Nat} {M : Matrix (Register n) (Register n) ℂ} {s : State n}
    (h : Known M s) (c t : Fin n) (hct : c ≠ t) :
    Known ((Gate.cx c t hct).matrix.val * M)
      (Function.update s t (combine (s c) (s t))) := by
  intro r p hr a b hne
  change ((Matrix.unitaryPerm (Register.cnot c t hct)).val * M) a b = 0
  rw [Matrix.unitaryPerm_mul_apply]
  by_cases hrt : r = t
  · subst r
    cases hc : s c with
    | none => simp [combine,hc] at hr
    | some pc =>
      cases ht : s t with
      | none => simp [combine,hc,ht] at hr
      | some pt =>
        have hp : pc.add pt = p := by simpa [combine,hc,ht] using hr
        subst p
        by_cases hec : ((Register.cnot c t hct).symm a) c = pc.eval b
        · apply h t pt ht
          intro het
          apply hne
          have hh := hec
          simp only [Register.cnot,Equiv.coe_fn_symm_mk,Function.update_of_ne hct] at hh
          have hht := het
          simp only [Register.cnot,Equiv.coe_fn_symm_mk,Function.update_self] at hht
          rw [Affine.eval_add]
          cases ha : a t <;> cases hca : a c <;> cases hp : pc.eval b <;>
            cases hpt : pt.eval b <;> simp_all
        · exact h c pc hc _ b hec
  · apply h r p (by simpa [Function.update_of_ne hrt] using hr)
    simpa [Register.cnot,Function.update_of_ne hrt] using hne

theorem Known.step {n : Nat} {M : Matrix (Register n) (Register n) ℂ} {s : State n}
    (h : Known M s) (g : Gate n) : Known (g.matrix.val * M) (step s g) := by
  cases g with
  | h q => exact h.hadamard q
  | x q => exact h.x q
  | z q => simpa only [PhasePolynomial.step,←Gate.matrix_phase_one] using h.phase 1 q
  | phase a q => exact h.phase a q
  | cx c t hct => exact h.cnot c t hct

theorem Known.track {n : Nat} (c : Circuit n) (s : State n)
    (M : Matrix (Register n) (Register n) ℂ) (h : Known M s) :
    Known (c.matrix.val * M) (track s c) := by
  induction c generalizing s M with
  | nil => simpa [PhasePolynomial.track] using h
  | cons g tail ih =>
    simpa only [Circuit.matrix_cons,Matrix.UnitaryGroup.mul_val,Matrix.mul_assoc,PhasePolynomial.track,
      List.foldl_cons] using ih (PhasePolynomial.step s g) (g.matrix.val * M) (h.step g)

theorem known_circuit {n : Nat} (c : Circuit n) :
    Known c.matrix.val (track (initial n) c) := by
  simpa using Known.track c (initial n) 1 (known_one n)

/-- A known symbolic parity transports a phase through any prefix, even one containing H. -/
theorem phase_transport {n : Nat} {M : Matrix (Register n) (Register n) ℂ} {s : State n}
    (h : Known M s) (q : Fin n) (p : Affine n) (hp : s q = some p) (angle : ℚ) :
    (Gate.phase angle q).matrix.val * M =
      M * Matrix.diagonal (fun b : Register n => E (if p.eval b then angle else 0)) := by
  ext a b
  rw [phase_mul_apply,Matrix.mul_diagonal]
  by_cases hm : M a b = 0
  · simp [hm]
  · have he : a q = p.eval b := by
      by_contra hn
      exact hm (h q p hp a b hn)
    simp [he,mul_comm]

/-- Equal tracked parities justify phase relocation across the actual, arbitrary-width circuit. -/
theorem phase_transport_variable {n : Nat} (c : Circuit n) (q r : Fin n)
    (hp : track (initial n) c r = some (Affine.variable q)) (angle : ℚ) :
    (Gate.phase angle r).matrix * c.matrix = c.matrix * (Gate.phase angle q).matrix := by
  apply Subtype.ext
  simpa only [Matrix.UnitaryGroup.mul_val,Affine.eval_variable,←phase_diagonal] using
    phase_transport (known_circuit c) r (Affine.variable q) hp angle

end VOQC.PhasePolynomial
