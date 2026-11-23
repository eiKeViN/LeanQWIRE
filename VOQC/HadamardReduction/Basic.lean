/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.HadamardReduction.Dnpm
public import VOQC.HadamardReduction.Identities
public import VOQC.GateCancellation.Frontend

/-! # Complete source Hadamard reduction and its direction-changing variant

The four architecture-preserving rules are tried in source order. The optional
variant inserts the source HH–CNOT–HH rule between rules 2 and 3. Both drivers use
the source bound of twice the initial gate count and revisit rewritten prefixes.
-/

@[expose] public section
namespace VOQC.Hadamard
open SQIR
set_option backward.isDefEq.respectTransparency false

def rule1 {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result true input) :=
  rewritePrefix [.h q,.phase (1/2) q,.h q] [.phase (3/2) q,.h q,.phase (3/2) q]
    (VOQC.hsh_phaseEquivalent q) (by simp) (by intro edge; simp [Respects,GateAllowed]) input

def rule2 {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result true input) :=
  rewritePrefix [.h q,.phase (3/2) q,.h q] [.phase (1/2) q,.h q,.phase (1/2) q]
    (VOQC.hsdh_phaseEquivalent q) (by simp) (by intro edge; simp [Respects,GateAllowed]) input

def rule3 {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result true input) :=
  aroundCnot (1/2) (3/2) VOQC.hs_cnot_sdg_h q input

def rule4 {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result true input) :=
  aroundCnot (3/2) (1/2) VOQC.hsdg_cnot_s_h q input

def rules {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result true input) :=
  (rule1 q input).orElse fun _ => (rule2 q input).orElse fun _ =>
    (rule3 q input).orElse fun _ => rule4 q input

def rulesDnpm {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result false input) :=
  ((rule1 q input).map Result.forgetMapping).orElse fun _ =>
    ((rule2 q input).map Result.forgetMapping).orElse fun _ =>
      (dnpm q input).orElse fun _ =>
        ((rule3 q input).map Result.forgetMapping).orElse fun _ =>
          (rule4 q input).map Result.forgetMapping

def Result.refl {n : Nat} (preserve : Bool) (input : Circuit n) : Result preserve input :=
  ⟨input,Circuit.PhaseEquivalent.refl _,Nat.le_refl _,fun _ _ h => h⟩

def Result.trans {n : Nat} {preserve : Bool} {input : Circuit n}
    (r : Result preserve input) (s : Result preserve r.output) : Result preserve input :=
  ⟨s.output,s.correct.trans r.correct,s.length_le.trans r.length_le,
    fun hp edge hi => s.respects hp edge (r.respects hp edge hi)⟩

def Result.cons {n : Nat} {preserve : Bool} {input : Circuit n} (g : Gate n)
    (r : Result preserve input) : Result preserve (g::input) :=
  ⟨g::r.output,by
    simpa only [List.singleton_append] using
      (Circuit.PhaseEquivalent.refl [g]).append r.correct,
    Nat.succ_le_succ r.length_le,
    by intro hp edge hi z hz
       rcases List.mem_cons.mp hz with rfl | ht
       · exact hi z (List.mem_cons_self)
       · exact r.respects hp edge (fun z hz => hi z (List.mem_cons_of_mem g hz)) z ht⟩

def run {n : Nat} {preserve : Bool}
    (rewrite : (q : Fin n) → (input : Circuit n) → Option (Result preserve input)) :
    Nat → (input : Circuit n) → Result preserve input
  | 0,input => Result.refl preserve input
  | _+1,[] => Result.refl preserve []
  | fuel+1,g::tail =>
    match g with
    | .h q =>
      match rewrite q (.h q::tail) with
      | none => Result.cons (.h q) (run rewrite fuel tail)
      | some r => r.trans (run rewrite fuel r.output)
    | g => Result.cons g (run rewrite fuel tail)

end Hadamard
open SQIR

def hadamardReductionResult {n : Nat} (input : Circuit n) : Hadamard.Result true input :=
  Hadamard.run Hadamard.rules (2*input.length) input

/-- The full mapping-preserving source Hadamard pass. -/
def hadamardReduction {n : Nat} (input : Circuit n) : Circuit n :=
  (hadamardReductionResult input).output

def hadamardReductionDnpmResult {n : Nat} (input : Circuit n) : Hadamard.Result false input :=
  Hadamard.run Hadamard.rulesDnpm (2*input.length) input

/-- Source variant which may reverse a CNOT and therefore may change directed connectivity. -/
def hadamardReductionDnpm {n : Nat} (input : Circuit n) : Circuit n :=
  (hadamardReductionDnpmResult input).output

theorem hadamardReduction_phaseEquivalent {n : Nat} (input : Circuit n) :
    Circuit.PhaseEquivalent (hadamardReduction input) input :=
  (hadamardReductionResult input).correct

theorem hadamardReductionDnpm_phaseEquivalent {n : Nat} (input : Circuit n) :
    Circuit.PhaseEquivalent (hadamardReductionDnpm input) input :=
  (hadamardReductionDnpmResult input).correct

theorem hadamardReduction_channel {n : Nat} (input : Circuit n) :
    (hadamardReduction input).channel = input.channel :=
  (hadamardReduction_phaseEquivalent input).channel_eq

theorem hadamardReductionDnpm_channel {n : Nat} (input : Circuit n) :
    (hadamardReductionDnpm input).channel = input.channel :=
  (hadamardReductionDnpm_phaseEquivalent input).channel_eq

theorem hadamardReduction_length_le {n : Nat} (input : Circuit n) :
    (hadamardReduction input).length ≤ input.length := (hadamardReductionResult input).length_le

theorem hadamardReductionDnpm_length_le {n : Nat} (input : Circuit n) :
    (hadamardReductionDnpm input).length ≤ input.length := (hadamardReductionDnpmResult input).length_le

theorem hadamardReduction_respects {n : Nat} (edge : Fin n → Fin n → Prop) (input : Circuit n)
    (h : Respects edge input) : Respects edge (hadamardReduction input) :=
  (hadamardReductionResult input).respects rfl edge h

def hadamardReductionRaw (n : Nat) (input : RawCircuit) : Option RawCircuit :=
  (input.check n).map (fun checked => (hadamardReduction checked).erase)

def hadamardReductionDnpmRaw (n : Nat) (input : RawCircuit) : Option RawCircuit :=
  (input.check n).map (fun checked => (hadamardReductionDnpm checked).erase)

theorem hadamardReductionRaw_isSome_iff (n : Nat) (input : RawCircuit) :
    (hadamardReductionRaw n input).isSome = true ↔ input.WellFormed n := by simp [hadamardReductionRaw]

theorem hadamardReductionDnpmRaw_isSome_iff (n : Nat) (input : RawCircuit) :
    (hadamardReductionDnpmRaw n input).isSome = true ↔ input.WellFormed n := by simp [hadamardReductionDnpmRaw]

@[simp] theorem hadamardReductionRaw_erase {n : Nat} (input : Circuit n) :
    hadamardReductionRaw n input.erase = some (hadamardReduction input).erase := by simp [hadamardReductionRaw]

@[simp] theorem hadamardReductionDnpmRaw_erase {n : Nat} (input : Circuit n) :
    hadamardReductionDnpmRaw n input.erase = some (hadamardReductionDnpm input).erase := by simp [hadamardReductionDnpmRaw]

theorem hadamardReductionRaw_output_wellFormed {n : Nat} {input output : RawCircuit}
    (h : hadamardReductionRaw n input = some output) : output.WellFormed n := by
  cases hc : input.check n with
  | none => simp [hadamardReductionRaw,hc] at h
  | some checked =>
    have ho : (hadamardReduction checked).erase = output := by simpa [hadamardReductionRaw,hc] using h
    rw [← ho]
    exact (RawCircuit.check_isSome_iff n _).mp (by rw [Circuit.check_erase]; rfl)

theorem hadamardReductionDnpmRaw_output_wellFormed {n : Nat} {input output : RawCircuit}
    (h : hadamardReductionDnpmRaw n input = some output) : output.WellFormed n := by
  cases hc : input.check n with
  | none => simp [hadamardReductionDnpmRaw,hc] at h
  | some checked =>
    have ho : (hadamardReductionDnpm checked).erase = output := by simpa [hadamardReductionDnpmRaw,hc] using h
    rw [← ho]
    exact (RawCircuit.check_isSome_iff n _).mp (by rw [Circuit.check_erase]; rfl)

theorem hadamardReductionRaw_respects {n : Nat} {input output : RawCircuit}
    (h : hadamardReductionRaw n input = some output) (edge : Nat → Nat → Prop)
    (allowed : RawRespects edge input) : RawRespects edge output := by
  cases hc : input.check n with
  | none => simp [hadamardReductionRaw,hc] at h
  | some checked =>
    have ho : (hadamardReduction checked).erase = output := by simpa [hadamardReductionRaw,hc] using h
    rw [← ho]
    apply (respects_erase edge _).mp
    apply hadamardReduction_respects
    apply (respects_erase edge checked).mpr
    simpa only [RawCircuit.erase_of_check hc] using allowed

end VOQC
