/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RotationMerging.PhasePolynomial
public import VOQC.UnitaryListRepresentation.Rewrite

/-! # Adaptive dependency-cone extraction for phase-polynomial merging

Instructions outside the currently active operand cone move to a left prefix by disjoint
commutation. The cone grows whenever a retained instruction introduces an operand. This permits
merges across H gates that occurred on a wire before it entered the cone; a global H barrier or
a global unknown-row tracker would miss those source-supported opportunities.
-/

@[expose] public section
namespace VOQC.RotationMerging
open SQIR
set_option backward.isDefEq.respectTransparency false

structure Cone {n : Nat} (active : Finset (Fin n)) (input : Circuit n) where
  outside : Circuit n
  inside : Circuit n
  outside_disjoint : ∀ g ∈ outside,Disjoint active g.support
  permutation : (outside ++ inside).Perm input
  correct : (outside ++ inside).matrix = input.matrix

def cone {n : Nat} (active : Finset (Fin n)) : (input : Circuit n) → Cone active input
  | [] => ⟨[],[],by simp,List.Perm.refl [],rfl⟩
  | g :: tail =>
    if hg : Disjoint active g.support then
      let r := cone active tail
      ⟨g :: r.outside,r.inside,by
        intro z hz
        rcases List.mem_cons.mp hz with he | ht
        · subst z;exact hg
        · exact r.outside_disjoint z ht,
        by simpa only [List.cons_append] using List.Perm.cons g r.permutation,
        by simp only [List.cons_append,Circuit.matrix_cons,r.correct]⟩
    else
      let r := cone (active ∪ g.support) tail
      have hd (z : Gate n) (hz : z ∈ r.outside) : Disjoint g.support z.support :=
        Finset.disjoint_left.mpr (fun q hq hz' =>
          (Finset.disjoint_left.mp (r.outside_disjoint z hz))
            (Finset.mem_union_right active hq) hz')
      have hc : Commute g.matrix r.outside.matrix :=
        Rewrite.gate_commute_matrix g r.outside (fun z hz => Gate.matrix_commute g z (hd z hz))
      ⟨r.outside,g :: r.inside,by
        intro z hz
        exact Finset.disjoint_left.mpr (fun q hq hz' =>
          (Finset.disjoint_left.mp (r.outside_disjoint z hz))
            (Finset.mem_union_left g.support hq) hz'),
        List.perm_middle.trans (List.Perm.cons g r.permutation),by
          calc
            (r.outside ++ g :: r.inside).matrix =
                r.inside.matrix * (g.matrix * r.outside.matrix) := by
                  simp only [Circuit.matrix_append,Circuit.matrix_cons,mul_assoc]
            _ = r.inside.matrix * (r.outside.matrix * g.matrix) := by rw [hc.eq]
            _ = (r.outside ++ r.inside).matrix * g.matrix := by
                  simp only [Circuit.matrix_append,mul_assoc]
            _ = Circuit.matrix (g :: tail) := by rw [r.correct];rfl⟩

theorem Cone.length {n : Nat} {active : Finset (Fin n)} {input : Circuit n}
    (c : Cone active input) : c.outside.length+c.inside.length=input.length := by
  simpa only [List.length_append] using c.permutation.length_eq

/-- Every skipped instruction is unrelated to the original phase wire. -/
theorem Cone.phase_commute {n : Nat} {q : Fin n} {input : Circuit n}
    (c : Cone {q} input) (angle : ℚ) :
    Commute (Gate.phase angle q).matrix c.outside.matrix :=
  Rewrite.gate_commute_matrix _ _ (fun g hg =>
    Gate.matrix_commute _ _ (by simpa only [Gate.support] using c.outside_disjoint g hg))

end VOQC.RotationMerging
