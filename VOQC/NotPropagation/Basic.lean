/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.NotPropagation.Frame
public import VOQC.GateCancellation.Frontend
public import SQIR.Equivalences.PhaseConjugation

/-! # Full pending-X propagation over rational SQIR circuits

This is the source finite-frame algorithm: X toggles its pending bit, H consumes
that bit by emitting H then Z, phases invert while a bit is pending, and CNOT
XORs its pending control into its pending target.  All scalar phases are retained
in the soundness relation. The result may contain more gates than the input.
-/

@[expose] public section
namespace VOQC.NotPropagation
open SQIR
set_option backward.isDefEq.respectTransparency false

structure Step (n : Nat) where
  emitted : Circuit n
  pending : Finset (Fin n)

def step {n : Nat} (qs : Finset (Fin n)) : Gate n → Step n
  | .x q => ⟨[],toggle q qs⟩
  | .h q => if q ∈ qs then ⟨[.h q,.z q],qs.erase q⟩ else ⟨[.h q],qs⟩
  | .phase a q => ⟨[.phase (if q ∈ qs then 2-a else a) q],qs⟩
  | .z q => ⟨[.phase 1 q],qs⟩
  | .cx c t hct => ⟨[.cx c t hct],if c ∈ qs then toggle t qs else qs⟩

theorem inverse_phase_matrix {n : Nat} (a : ℚ) (q : Fin n) :
    (Gate.phase (2-a) q).matrix = (Gate.phase (-a) q).matrix := by
  simp only [Gate.matrix,sub_eq_add_neg,Qubit.phaseQ_add,Qubit.phaseQ_two,
    one_mul]

theorem x_phase {n : Nat} (a : ℚ) (q : Fin n) :
    Circuit.PhaseEquivalent [.x q,.phase a q] [.phase (2-a) q,.x q] := by
  have h := (Circuit.x_phase_x_phaseEquivalent a q).append
    (Circuit.PhaseEquivalent.refl [.x q])
  have he : Circuit.matrix ([.x q,.phase a q,.x q] ++ [.x q]) =
      Circuit.matrix [.x q,.phase a q] := by
    simp only [List.cons_append,List.nil_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
    rw [Gate.matrix_mul_self (.x q) rfl,one_mul]
  have hf : Circuit.matrix ([.phase (-a) q] ++ [.x q]) =
      Circuit.matrix [.phase (2-a) q,.x q] := by
    simp only [List.cons_append,List.nil_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,
      inverse_phase_matrix]
  exact ((Circuit.PhaseEquivalent.of_matrix_eq he.symm).trans h).trans
    (Circuit.PhaseEquivalent.of_matrix_eq hf)

theorem step_correct {n : Nat} (qs : Finset (Fin n)) (g : Gate n) :
    Circuit.PhaseEquivalent ((step qs g).emitted ++ frame (step qs g).pending)
      (frame qs ++ [g]) := by
  cases g with
  | x q =>
    apply Circuit.PhaseEquivalent.of_matrix_eq
    simp only [step,List.nil_append,Circuit.matrix_append,Circuit.matrix_cons,
      Circuit.matrix_nil,one_mul,frame_toggle]
    exact (frame_x_commute qs q).eq
  | h q =>
    by_cases hq : q ∈ qs
    · apply Circuit.PhaseEquivalent.of_matrix_eq
      simp only [step,hq,↓reduceIte,Circuit.matrix_append,Circuit.matrix_cons,
        Circuit.matrix_nil,one_mul]
      have hh := SQIR.CoreEquivalences.h_z q
      simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul] at hh
      have hf := frame_unary_commute (qs.erase q) q (.h q) rfl (by simp)
      rw [frame_erase q qs hq,hh,← mul_assoc,← mul_assoc,hf.eq]
    · apply Circuit.PhaseEquivalent.of_matrix_eq
      simp only [step,hq,↓reduceIte,Circuit.matrix_append,Circuit.matrix_cons,
        Circuit.matrix_nil,one_mul]
      exact (frame_unary_commute qs q (.h q) rfl hq).eq
  | phase a q =>
    by_cases hq : q ∈ qs
    · have hf := frame_unary_commute (qs.erase q) q (.phase a q) rfl (by simp)
      have hi := frame_unary_commute (qs.erase q) q (.phase (2-a) q) rfl (by simp)
      have he : Circuit.matrix (frame qs ++ [.phase a q]) =
          Circuit.matrix ([.x q,.phase a q] ++ frame (qs.erase q)) := by
        simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
        rw [frame_erase q qs hq,← mul_assoc,hf.symm.eq,mul_assoc]
      have ho : Circuit.matrix ([.phase (2-a) q,.x q] ++ frame (qs.erase q)) =
          Circuit.matrix ((step qs (.phase a q)).emitted ++ frame (step qs (.phase a q)).pending) := by
        simp only [step,hq,↓reduceIte,Circuit.matrix_append,Circuit.matrix_cons,
          Circuit.matrix_nil,one_mul]
        rw [frame_erase q qs hq,mul_assoc]
      exact ((Circuit.PhaseEquivalent.of_matrix_eq he).trans
        ((x_phase a q).append (Circuit.PhaseEquivalent.refl _))).trans
          (Circuit.PhaseEquivalent.of_matrix_eq ho) |>.symm
    · apply Circuit.PhaseEquivalent.of_matrix_eq
      simp only [step,hq,↓reduceIte,Circuit.matrix_append,Circuit.matrix_cons,
        Circuit.matrix_nil,one_mul]
      exact (frame_unary_commute qs q (.phase a q) rfl hq).eq
  | z q =>
    have h := step_correct qs (.phase 1 q)
    have he : Circuit.matrix ((step qs (.phase 1 q)).emitted ++
        frame (step qs (.phase 1 q)).pending) =
        Circuit.matrix ((step qs (.z q)).emitted ++ frame (step qs (.z q)).pending) := by
      by_cases hq : q ∈ qs <;> norm_num [step,hq,Gate.matrix_phase_one]
    have hi : Circuit.matrix (frame qs ++ [.phase 1 q]) =
        Circuit.matrix (frame qs ++ [.z q]) := by
      simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,
        Gate.matrix_phase_one]
    exact ((Circuit.PhaseEquivalent.of_matrix_eq he.symm).trans h).trans
      (Circuit.PhaseEquivalent.of_matrix_eq hi)
  | cx c t hct =>
    apply Circuit.PhaseEquivalent.of_matrix_eq
    by_cases hc : c ∈ qs
    · simp only [step,hc,↓reduceIte,Circuit.matrix_append,Circuit.matrix_cons,
        Circuit.matrix_nil,one_mul]
      exact (frame_cnot_toggle qs c t hct hc).symm
    · simp only [step,hc,↓reduceIte,Circuit.matrix_append,Circuit.matrix_cons,
        Circuit.matrix_nil,one_mul]
      exact (frame_cnot_commute qs c t hct hc).eq
termination_by match g with | .z _ => 1 | _ => 0

/-- Process all input gates and flush each remaining pending X exactly once. -/
def run {n : Nat} : Circuit n → Finset (Fin n) → Circuit n
  | [],qs => frame qs
  | g::tail,qs => let s := step qs g; s.emitted ++ run tail s.pending

theorem run_correct {n : Nat} (input : Circuit n) (qs : Finset (Fin n)) :
    Circuit.PhaseEquivalent (run input qs) (frame qs ++ input) := by
  induction input generalizing qs with
  | nil => simpa [run] using Circuit.PhaseEquivalent.refl (frame qs)
  | cons g tail ih =>
    have h₁ := (Circuit.PhaseEquivalent.refl (step qs g).emitted).append
      (ih (step qs g).pending)
    have h₂ := (step_correct qs g).append (Circuit.PhaseEquivalent.refl tail)
    have h₂' := h₂
    simp only [List.append_assoc] at h₂'
    simpa only [run,List.append_assoc,List.singleton_append] using h₁.trans h₂'

theorem frame_respects {n : Nat} (edge : Fin n → Fin n → Prop) (qs : Finset (Fin n)) :
    Respects edge (frame qs) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨q,_,rfl⟩
  trivial

theorem step_respects {n : Nat} (edge : Fin n → Fin n → Prop)
    (qs : Finset (Fin n)) (g : Gate n) (h : GateAllowed edge g) :
    Respects edge (step qs g).emitted := by
  cases g <;> simp_all [step,Respects,GateAllowed]
  split <;> simp

theorem run_respects {n : Nat} (edge : Fin n → Fin n → Prop) (input : Circuit n)
    (qs : Finset (Fin n)) (h : Respects edge input) : Respects edge (run input qs) := by
  induction input generalizing qs with
  | nil => exact frame_respects edge qs
  | cons g tail ih =>
    intro z hz
    rcases List.mem_append.mp hz with he | ht
    · exact step_respects edge qs g (h g (List.mem_cons_self)) z he
    · exact ih (step qs g).pending (fun z hz => h z (List.mem_cons_of_mem g hz)) z ht

end NotPropagation

open SQIR

/-- Complete source NOT propagation, with an initially empty pending frame. -/
def notPropagation {n : Nat} (input : Circuit n) : Circuit n := NotPropagation.run input ∅

theorem notPropagation_phaseEquivalent {n : Nat} (input : Circuit n) :
    Circuit.PhaseEquivalent (notPropagation input) input := by
  simpa [notPropagation] using NotPropagation.run_correct input ∅

theorem notPropagation_channel {n : Nat} (input : Circuit n) :
    (notPropagation input).channel = input.channel := (notPropagation_phaseEquivalent input).channel_eq

theorem notPropagation_respects {n : Nat} (edge : Fin n → Fin n → Prop) (input : Circuit n)
    (h : Respects edge input) : Respects edge (notPropagation input) :=
  NotPropagation.run_respects edge input ∅ h

def notPropagationRaw (n : Nat) (input : RawCircuit) : Option RawCircuit :=
  (input.check n).map (fun checked => (notPropagation checked).erase)

theorem notPropagationRaw_isSome_iff (n : Nat) (input : RawCircuit) :
    (notPropagationRaw n input).isSome = true ↔ input.WellFormed n := by
  simp [notPropagationRaw]

@[simp] theorem notPropagationRaw_erase {n : Nat} (input : Circuit n) :
    notPropagationRaw n input.erase = some (notPropagation input).erase := by
  simp [notPropagationRaw]

theorem notPropagationRaw_output_wellFormed {n : Nat} {input output : RawCircuit}
    (h : notPropagationRaw n input = some output) : output.WellFormed n := by
  cases hc : input.check n with
  | none => simp [notPropagationRaw,hc] at h
  | some checked =>
    have ho : (notPropagation checked).erase = output := by simpa [notPropagationRaw,hc] using h
    rw [← ho]
    exact (RawCircuit.check_isSome_iff n _).mp (by rw [Circuit.check_erase]; rfl)

theorem notPropagationRaw_respects {n : Nat} {input output : RawCircuit}
    (h : notPropagationRaw n input = some output) (edge : Nat → Nat → Prop)
    (allowed : RawRespects edge input) : RawRespects edge output := by
  cases hc : input.check n with
  | none => simp [notPropagationRaw,hc] at h
  | some checked =>
    have ho : (notPropagation checked).erase = output := by simpa [notPropagationRaw,hc] using h
    rw [← ho]
    apply (respects_erase edge _).mp
    apply notPropagation_respects
    apply (respects_erase edge checked).mpr
    simpa only [RawCircuit.erase_of_check hc] using allowed

end VOQC
