/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RotationMerging.Cone
public import VOQC.GateCancellation.PhaseCancellation

/-! # Equal-parity matching and exact earliest/latest phase merging -/

@[expose] public section
namespace VOQC.RotationMerging
open SQIR PhasePolynomial
set_option backward.isDefEq.respectTransparency false

structure Match {n : Nat} (q : Fin n) (state : State n) (input : Circuit n) where
  before : Circuit n
  angle : ℚ
  target : Fin n
  after : Circuit n
  reconstruct : input = before ++ .phase angle target :: after
  parity : track state before target = some (Affine.variable q)

def Match.prepend {n : Nat} {q : Fin n} {s : State n} {tail : Circuit n}
    (g : Gate n) (m : Match q (step s g) tail) : Match q s (g :: tail) :=
  ⟨g :: m.before,m.angle,m.target,m.after,by simpa only [List.cons_append] using congrArg (List.cons g) m.reconstruct,m.parity⟩

def find {n : Nat} (q : Fin n) (s : State n) : (input : Circuit n) → Option (Match q s input)
  | [] => none
  | .phase a r :: tail =>
      if hp : s r = some (Affine.variable q) then
        some ⟨[],a,r,tail,rfl,hp⟩
      else (find q (step s (.phase a r)) tail).map (Match.prepend (.phase a r))
  | g :: tail => (find q (step s g) tail).map (Match.prepend g)

theorem retained_allowed {n : Nat} {q : Fin n} {input : Circuit n}
    (c : Cone {q} input) (m : Match q (initial n) c.inside)
    (edge : Fin n → Fin n → Prop) (h : Respects edge input) :
    Respects edge (c.outside ++ (m.before ++ m.after)) := by
  intro g hg
  apply h g
  apply c.permutation.subset
  rw [m.reconstruct]
  simp only [List.mem_append,List.mem_cons] at hg ⊢
  tauto

theorem respects_append {n : Nat} (edge : Fin n → Fin n → Prop) (a b : Circuit n) :
    Respects edge (a ++ b) ↔ Respects edge a ∧ Respects edge b := by
  simp [Respects,or_imp,forall_and]

/-- Combining at the original location retains the original phase until the earliest endpoint. -/
def mergeBeginningResult {n : Nat} (a : ℚ) (q : Fin n) (input : Circuit n)
    (c : Cone {q} input) (m : Match q (initial n) c.inside) : FullResult (.phase a q :: input) where
  output := phaseList (a+m.angle) q ++ c.outside ++ m.before ++ m.after
  correct := by
    have ht := phase_transport_variable m.before q m.target m.parity m.angle
    have hc := (c.phase_commute m.angle).eq
    have hs : (phaseList (a+m.angle) q).matrix =
        (Gate.phase m.angle q).matrix * (Gate.phase a q).matrix := by
      rw [phaseList_matrix,add_comm a m.angle,Gate.matrix_phase_add]
    have hin : Circuit.matrix (Gate.phase a q :: input) =
        m.after.matrix * (Gate.phase m.angle m.target).matrix * m.before.matrix *
          c.outside.matrix * (Gate.phase a q).matrix := by
      simp only [Circuit.matrix_cons,←c.correct,m.reconstruct,
        Circuit.matrix_append,mul_assoc]
    calc
      _ = m.after.matrix * m.before.matrix *
          (c.outside.matrix * (Gate.phase m.angle q).matrix) * (Gate.phase a q).matrix := by
            simp only [Circuit.matrix_append,hs,mul_assoc]
      _ = m.after.matrix * m.before.matrix *
          ((Gate.phase m.angle q).matrix * c.outside.matrix) * (Gate.phase a q).matrix := by rw [hc]
      _ = m.after.matrix * (m.before.matrix * (Gate.phase m.angle q).matrix) *
          c.outside.matrix * (Gate.phase a q).matrix := by simp only [mul_assoc]
      _ = m.after.matrix * ((Gate.phase m.angle m.target).matrix * m.before.matrix) *
          c.outside.matrix * (Gate.phase a q).matrix := by rw [ht]
      _ = _ := by rw [hin];simp only [mul_assoc]
  length_le := by
    have hc := c.length
    have hm := congrArg List.length m.reconstruct
    have hp := phaseList_length_le (a+m.angle) q
    simp only [List.length_append,List.length_cons] at *
    omega
  respects := by
    intro edge h
    have hi : Respects edge input := fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hr := retained_allowed c m edge hi
    have hp := phaseList_allowed edge (a+m.angle) q
    simp only [respects_append] at hr ⊢
    exact ⟨⟨⟨hp,hr.1⟩,hr.2.1⟩,hr.2.2⟩

/-- Combining at the found location leaves the surviving rotation at the later endpoint. -/
def mergeEndResult {n : Nat} (a : ℚ) (q : Fin n) (input : Circuit n)
    (c : Cone {q} input) (m : Match q (initial n) c.inside) : FullResult (.phase a q :: input) where
  output := c.outside ++ m.before ++ phaseList (a+m.angle) m.target ++ m.after
  correct := by
    have ht := phase_transport_variable m.before q m.target m.parity a
    have hc := (c.phase_commute a).eq
    have hs : (phaseList (a+m.angle) m.target).matrix =
        (Gate.phase m.angle m.target).matrix * (Gate.phase a m.target).matrix := by
      rw [phaseList_matrix,add_comm a m.angle,Gate.matrix_phase_add]
    have hin : Circuit.matrix (Gate.phase a q :: input) =
        m.after.matrix * (Gate.phase m.angle m.target).matrix * m.before.matrix *
          c.outside.matrix * (Gate.phase a q).matrix := by
      simp only [Circuit.matrix_cons,←c.correct,m.reconstruct,
        Circuit.matrix_append,mul_assoc]
    calc
      _ = m.after.matrix * (Gate.phase m.angle m.target).matrix *
          ((Gate.phase a m.target).matrix * m.before.matrix) * c.outside.matrix := by
            simp only [Circuit.matrix_append,hs,mul_assoc]
      _ = m.after.matrix * (Gate.phase m.angle m.target).matrix *
          (m.before.matrix * (Gate.phase a q).matrix) * c.outside.matrix := by rw [ht]
      _ = m.after.matrix * (Gate.phase m.angle m.target).matrix * m.before.matrix *
          ((Gate.phase a q).matrix * c.outside.matrix) := by simp only [mul_assoc]
      _ = m.after.matrix * (Gate.phase m.angle m.target).matrix * m.before.matrix *
          (c.outside.matrix * (Gate.phase a q).matrix) := by rw [hc]
      _ = _ := by rw [hin];simp only [mul_assoc]
  length_le := by
    have hc := c.length
    have hm := congrArg List.length m.reconstruct
    have hp := phaseList_length_le (a+m.angle) m.target
    simp only [List.length_append,List.length_cons] at *
    omega
  respects := by
    intro edge h
    have hi : Respects edge input := fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hr := retained_allowed c m edge hi
    have hp := phaseList_allowed edge (a+m.angle) m.target
    simp only [respects_append] at hr ⊢
    exact ⟨⟨⟨hr.1,hr.2.1⟩,hp⟩,hr.2.2⟩

def mergeAtBeginning {n : Nat} (a : ℚ) (q : Fin n) (input : Circuit n) :
    Option (FullResult (.phase a q :: input)) :=
  let c := cone {q} input
  (find q (initial n) c.inside).map (mergeBeginningResult a q input c)

def mergeAtEnd {n : Nat} (a : ℚ) (q : Fin n) (input : Circuit n) :
    Option (FullResult (.phase a q :: input)) :=
  let c := cone {q} input
  (find q (initial n) c.inside).map (mergeEndResult a q input c)

end VOQC.RotationMerging
