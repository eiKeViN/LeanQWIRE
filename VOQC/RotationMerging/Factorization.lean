/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RotationMerging.PhasePolynomial

/-! # Independent phase-polynomial interpretation

An H-free circuit factors into its literal X/CNOT skeleton and a diagonal matrix independently
interpreted from affine GF(2) parities and rational coefficients. The affine constant records X
exactly, including constant/global phases. This is a semantic interpretation, not a definition
of the optimizer's output matrix.
-/

@[expose] public section
namespace VOQC.PhasePolynomial
open SQIR
set_option backward.isDefEq.respectTransparency false

abbrev Polynomial (n : Nat) := List (Affine n × ℚ)

def Polynomial.eval {n : Nat} (p : Polynomial n) (x : Register n) : ℚ :=
  (p.map (fun t => if t.1.eval x then t.2 else 0)).sum

noncomputable def Polynomial.diagonal {n : Nat} (p : Polynomial n) :
    Matrix (Register n) (Register n) ℂ := Matrix.diagonal (fun x => E (p.eval x))

@[simp] theorem Polynomial.diagonal_nil (n : Nat) :
    Polynomial.diagonal ([] : Polynomial n) = 1 := by simp [Polynomial.diagonal,Polynomial.eval]

theorem Polynomial.diagonal_cons {n : Nat} (p : Affine n) (angle : ℚ) (rest : Polynomial n) :
    Polynomial.diagonal ((p,angle) :: rest) =
      Matrix.diagonal (fun x : Register n => E (if p.eval x then angle else 0)) * rest.diagonal := by
  simp only [Polynomial.diagonal,Polynomial.eval,List.map_cons,List.sum_cons,
    E_add,Matrix.diagonal_mul_diagonal]

/-- A checked, independent decomposition into Boolean permutation and input phases. -/
structure Factor {n : Nat} (s : State n) (input : Circuit n) where
  skeleton : Circuit n
  terms : Polynomial n
  sublist : skeleton.Sublist input
  correct : ∀ (M : Matrix (Register n) (Register n) ℂ), Known M s →
    input.matrix.val * M = skeleton.matrix.val * M * terms.diagonal

def Factor.nil (s : State n) : Factor s [] :=
  ⟨[],[],List.Sublist.refl [],by intro M _;simp⟩

def Factor.keep {n : Nat} (s : State n) (g : Gate n) {tail : Circuit n}
    (r : Factor (step s g) tail) : Factor s (g :: tail) where
  skeleton := g :: r.skeleton
  terms := r.terms
  sublist := r.sublist.cons_cons g
  correct := by
    intro M h
    simpa only [Circuit.matrix_cons,Matrix.UnitaryGroup.mul_val,Matrix.mul_assoc] using
      r.correct (g.matrix.val * M) (h.step g)

def Factor.phase {n : Nat} (s : State n) (angle : ℚ) (q : Fin n) {tail : Circuit n}
    (p : Affine n) (hp : s q = some p) (r : Factor s tail) :
    Factor s (.phase angle q :: tail) where
  skeleton := r.skeleton
  terms := (p,angle) :: r.terms
  sublist := r.sublist.cons _
  correct := by
    intro M h
    have ht := phase_transport h q p hp angle
    have hr := r.correct ((Gate.phase angle q).matrix.val * M) (h.phase angle q)
    simpa only [Circuit.matrix_cons,Matrix.UnitaryGroup.mul_val,Matrix.mul_assoc,
      ht,Polynomial.diagonal_cons] using hr

def Factor.z {n : Nat} (s : State n) (q : Fin n) {tail : Circuit n}
    (p : Affine n) (hp : s q = some p) (r : Factor s tail) : Factor s (.z q :: tail) where
  skeleton := r.skeleton
  terms := (p,1) :: r.terms
  sublist := r.sublist.cons _
  correct := by
    intro M h
    simpa only [Factor.phase,Circuit.matrix_cons,←Gate.matrix_phase_one] using (r.phase s 1 q p hp).correct M h

/-- Returns precisely the X/CNOT skeleton; H is rejected rather than interpreted classically. -/
def factor (s : State n) : (input : Circuit n) → Option (Factor s input)
  | [] => some (Factor.nil s)
  | .h _ :: _ => none
  | .phase angle q :: tail =>
      match hp : s q with
      | none => none
      | some p => (factor s tail).map (Factor.phase s angle q p hp)
  | .z q :: tail =>
      match hp : s q with
      | none => none
      | some p => (factor s tail).map (Factor.z s q p hp)
  | g :: tail => (factor (step s g) tail).map (Factor.keep s g)

/-- All tracked wires have a known affine expression. -/
def Total (s : State n) : Prop := ∀ q, ∃ p,s q = some p

def HFree (input : Circuit n) : Prop := ∀ q, Gate.h q ∉ input

theorem total_initial (n : Nat) : Total (initial n) := fun q => ⟨.variable q,rfl⟩

theorem total_step {n : Nat} {s : State n} (hs : Total s) (g : Gate n)
    (hg : ∀ q,g ≠ .h q) : Total (step s g) := by
  cases g with
  | h q => exact False.elim (hg q rfl)
  | phase a q => exact hs
  | z q => exact hs
  | x q =>
    intro r
    by_cases hr : r = q
    · subst r;obtain ⟨p,hp⟩ := hs q;exact ⟨p.toggle,by simp [step,hp]⟩
    · simpa only [step,Function.update_of_ne hr] using hs r
  | cx c t hct =>
    intro r
    by_cases hr : r = t
    · subst r;obtain ⟨pc,hc⟩ := hs c;obtain ⟨pt,ht⟩ := hs t
      exact ⟨pc.add pt,by simp [step,combine,hc,ht]⟩
    · simpa only [step,Function.update_of_ne hr] using hs r

theorem factor_success {n : Nat} (input : Circuit n) (s : State n)
    (hs : Total s) (hh : HFree input) : (factor s input).isSome = true := by
  induction input generalizing s with
  | nil => rfl
  | cons g tail ih =>
    have ht : HFree tail := fun q hq => hh q (List.mem_cons_of_mem g hq)
    have hg : ∀q,g ≠ .h q := fun q he => hh q (by rw [←he];exact List.mem_cons_self)
    cases g with
    | h q => exact False.elim (hg q rfl)
    | phase a q =>
      obtain ⟨p,hp⟩ := hs q
      simp only [factor]
      split
      next hn => simp [hp] at hn
      next => simpa only [Option.isSome_map] using ih s hs ht
    | z q =>
      obtain ⟨p,hp⟩ := hs q
      simp only [factor]
      split
      next hn => simp [hp] at hn
      next => simpa only [Option.isSome_map] using ih s hs ht
    | x q => simpa only [factor,Option.isSome_map] using ih _ (total_step hs _ hg) ht
    | cx c t hct => simpa only [factor,Option.isSome_map] using ih _ (total_step hs _ hg) ht

/-- Arbitrary-width phase-polynomial semantics of the actual native rational circuit. -/
theorem Factor.matrix {n : Nat} {c : Circuit n} (r : Factor (initial n) c) :
    c.matrix.val = r.skeleton.matrix.val * r.terms.diagonal := by
  simpa using r.correct 1 (known_one n)

end VOQC.PhasePolynomial
