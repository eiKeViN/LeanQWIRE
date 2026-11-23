/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.HadamardReduction.Matching
public import SQIR.Equivalences.HadamardDuality

/-! # Certified gapped Hadamard rule construction -/

@[expose] public section
namespace VOQC.Hadamard
open SQIR
set_option backward.isDefEq.respectTransparency false

structure Result {n : Nat} (preserveMapping : Bool) (input : Circuit n) where
  output : Circuit n
  correct : Circuit.PhaseEquivalent output input
  length_le : output.length ≤ input.length
  respects : preserveMapping = true → ∀ edge, Respects edge input → Respects edge output

def Result.forgetMapping {n : Nat} {input : Circuit n} (r : Result true input) :
    Result false input := ⟨r.output,r.correct,r.length_le,by simp⟩

@[simp] theorem respects_append {n : Nat} (edge : Fin n → Fin n → Prop) (l r : Circuit n) :
    Respects edge (l ++ r) ↔ Respects edge l ∧ Respects edge r := by
  simp [Respects,or_imp,forall_and]

def rewritePrefix {n : Nat} (pattern replacement : Circuit n)
    (h : Circuit.PhaseEquivalent pattern replacement)
    (hlen : replacement.length ≤ pattern.length)
    (hrep : ∀ edge, Respects edge replacement) (input : Circuit n) :
    Option (Result true input) := do
  let r ← removePrefix pattern input
  some ⟨replacement ++ r.rest,
    ((h.symm.append (Circuit.PhaseEquivalent.refl r.rest)).trans
      (Circuit.PhaseEquivalent.of_matrix_eq r.correct.symm)),
    by have hr := r.length; simp only [List.length_append]; omega,
    by intro _ edge hi; exact (respects_append _ _ _).mpr
        ⟨hrep edge,respects_sublist edge r.sublist hi⟩⟩

theorem prefix_gap {n : Nat} (pre gap tail : Circuit n)
    (hc : Commute (Circuit.matrix pre) (Circuit.matrix gap)) :
    Circuit.matrix (pre ++ gap ++ tail) = Circuit.matrix (gap ++ pre ++ tail) := by
  simpa only [Circuit.matrix_append,mul_assoc] using
    congrArg (fun U => Circuit.matrix tail * U) hc.symm.eq

/-- Source rules 3/4: the intervening block may use the control but must avoid the target. -/
def aroundCnot {n : Nat} (a b : ℚ)
    (equation : ∀ (c t : Fin n) (hct : c ≠ t),
      Circuit.matrix [.h t,.phase a t,.cx c t hct,.phase b t,.h t] =
        Circuit.matrix [.phase b t,.cx c t hct,.phase a t])
    (q : Fin n) (input : Circuit n) : Option (Result true input) := do
  let r₁ ← removePrefix [.h q,.phase a q] input
  let m ← nextOn q r₁.rest
  match hg : m.gate with
  | .cx c t hct =>
    if ht : t = q then do
      let hcq : c ≠ q := by simpa only [ht] using hct
      let r₂ ← removePrefix [.phase b q,.h q] m.rest
      let replacement : Circuit n := [.phase b q,.cx c q hcq,.phase a q]
      some ⟨m.before ++ replacement ++ r₂.rest,by
        apply Circuit.PhaseEquivalent.of_matrix_eq
        have hgap : Commute (Circuit.matrix [.h q,.phase a q]) (Circuit.matrix m.before) := by
          simpa only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul] using
            (unary_noRef_commute (.phase a q) q m.before rfl m.skipped).mul_left
              (unary_noRef_commute (.h q) q m.before rfl m.skipped)
        have hs := congrArg Circuit.matrix m.reconstruct
        simp only [hg,ht,Circuit.matrix_append,Circuit.matrix_cons] at hs
        have he : Circuit.matrix input = Circuit.matrix
            ([.h q,.phase a q] ++ m.before ++ [.cx c q hcq] ++ [.phase b q,.h q] ++ r₂.rest) := by
          rw [r₁.correct]
          simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
          rw [hs,r₂.correct]
          simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,mul_assoc]
        have hm := prefix_gap [.h q,.phase a q] m.before
          ([.cx c q hcq] ++ [.phase b q,.h q] ++ r₂.rest) hgap
        simp only [List.append_assoc] at he hm
        have he' : Circuit.matrix input = Circuit.matrix
            (m.before ++ [.h q,.phase a q,.cx c q hcq,.phase b q,.h q] ++ r₂.rest) := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using he.trans hm
        rw [he']
        simp only [Circuit.matrix_append,equation,replacement],
        by have h₁ := r₁.length; have h₂ := r₂.length
           have hm := congrArg List.length m.reconstruct
           simp only [List.length_append,List.length_cons,List.length_nil,replacement] at *
           omega,
        by intro _ edge hi
           have hrest := respects_sublist edge r₁.sublist hi
           have hgap : Respects edge m.before := by
             intro g hg; apply hrest; simp only [m.reconstruct,List.mem_append,List.mem_cons]; exact Or.inl hg
           have hsuf : Respects edge m.rest := by
             intro g hg; apply hrest; simp only [m.reconstruct,List.mem_append,List.mem_cons]; exact Or.inr (Or.inr hg)
           have hcx : edge c q := by
             have hh := hrest m.gate (by simp [m.reconstruct])
             simpa only [hg,ht,GateAllowed] using hh
           apply (respects_append _ _ _).mpr
           refine ⟨(respects_append _ _ _).mpr ⟨hgap,?_⟩,respects_sublist edge r₂.sublist hsuf⟩
           simpa [replacement,Respects,GateAllowed] using hcx⟩
    else none
  | _ => none

end VOQC.Hadamard
