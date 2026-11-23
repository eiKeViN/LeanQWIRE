/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.HadamardReduction.Rules

/-! # Source Hadamard rule which reverses CNOT direction

The matcher follows the source's first/last touching gates. Its certificate deliberately
does not promise preservation of directed connectivity.
-/

@[expose] public section
namespace VOQC.Hadamard
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem dnpm_core {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.h c,.h t,.cx c t hct,.h c,.h t] =
      Circuit.matrix [.cx t c hct.symm] := by
  let Hc := (Gate.h c).matrix
  let Ht := (Gate.h t).matrix
  let C := (Gate.cx c t hct).matrix
  let D := (Gate.cx t c hct.symm).matrix
  have hc : Commute Hc Ht := Gate.matrix_commute _ _ (by simp [Gate.support,hct])
  have hh : Ht * Ht = 1 := Gate.matrix_mul_self (.h t) rfl
  have hd : Hc * C * Hc = Ht * D * Ht := Gate.hadamard_control_duality c t hct
  simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
  change Ht * Hc * C * Ht * Hc = D
  calc
    _ = (Ht * Hc * C) * (Ht * Hc) := by simp only [mul_assoc]
    _ = (Ht * Hc * C) * (Hc * Ht) := congrArg (fun W => (Ht * Hc * C) * W) hc.symm.eq
    _ = Ht * (Hc * C * Hc) * Ht := by simp only [mul_assoc]
    _ = Ht * (Ht * D * Ht) * Ht := by rw [hd]
    _ = (Ht * Ht) * D * (Ht * Ht) := by simp only [mul_assoc]
    _ = D := by rw [hh]; simp

theorem dnpm_core_target {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.h t,.h c,.cx c t hct,.h t,.h c] =
      Circuit.matrix [.cx t c hct.symm] := by
  have hc : Commute (Gate.h c).matrix (Gate.h t).matrix :=
    Gate.matrix_commute _ _ (by simp [Gate.support,hct])
  have he := congrArg (fun W => W * (Gate.cx c t hct).matrix * W) hc.eq
  have hm : Circuit.matrix [.h t,.h c,.cx c t hct,.h t,.h c] =
      Circuit.matrix [.h c,.h t,.cx c t hct,.h c,.h t] := by
    simpa only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul,mul_assoc] using he
  exact hm.trans (dnpm_core c t hct)

def finishDnpm {n : Nat} (q other : Fin n) (g replacement : Gate n)
    (equation : Circuit.matrix [.h q,.h other,g,.h q,.h other] = Circuit.matrix [replacement])
    (input : Circuit n) (r₀ : Removal [.h q] input) (m : Next q r₀.rest)
    (hg : m.gate = g) : Option (Result false input) := do
  let l ← takeLastUnary other (.h other) rfl m.before
  let r ← removePrefix [.h q,.h other] m.rest
  some ⟨l.rest ++ [replacement] ++ r.rest,by
    apply Circuit.PhaseEquivalent.of_matrix_eq
    have hc := unary_noRef_commute (.h q) q l.rest rfl (noRef_sublist q l.sublist m.skipped)
    have hs := congrArg Circuit.matrix m.reconstruct
    simp only [hg,Circuit.matrix_append,Circuit.matrix_cons] at hs
    have he : Circuit.matrix input =
        Circuit.matrix ([.h q] ++ l.rest ++ [.h other,g,.h q,.h other] ++ r.rest) := by
      rw [r₀.correct]
      simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
      rw [hs,l.correct,r.correct]
      simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,mul_assoc]
    have hm := prefix_gap [.h q] l.rest ([.h other,g,.h q,.h other] ++ r.rest)
      (by simpa only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul] using hc)
    simp only [List.append_assoc] at he hm
    have he' : Circuit.matrix input =
        Circuit.matrix (l.rest ++ [.h q,.h other,g,.h q,.h other] ++ r.rest) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he.trans hm
    rw [he']
    simp only [Circuit.matrix_append,equation],
    by have h₀ := r₀.length; have hl := l.length; have hr := r.length
       have hm := congrArg List.length m.reconstruct
       simp only [List.length_append,List.length_cons,List.length_nil] at *
       omega,
    by simp⟩

/-- The source dnpm pattern, including both initial H endpoint orientations. -/
def dnpm {n : Nat} (q : Fin n) (input : Circuit n) : Option (Result false input) := do
  let r₀ ← takeUnary q (.h q) rfl input
  let m ← nextOn q r₀.rest
  match hg : m.gate with
  | .cx c t hct =>
    if hc : c = q then
      let hqt : q ≠ t := by simpa only [hc] using hct
      finishDnpm q t (.cx q t hqt) (.cx t q hqt.symm) (dnpm_core q t hqt)
        input r₀ m (by simpa only [hc] using hg)
    else if ht : t = q then
      let hcq : c ≠ q := by simpa only [ht] using hct
      finishDnpm q c (.cx c q hcq) (.cx q c hcq.symm) (dnpm_core_target c q hcq)
        input r₀ m (by simpa only [ht] using hg)
    else none
  | _ => none

end VOQC.Hadamard
