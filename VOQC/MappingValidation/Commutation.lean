/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingGateSet.Basic

/-! # Support-disjoint mapping gates commute exactly -/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false
variable {U : Type}

theorem MapGate.commute_swap (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (g : MapGate U n) (a b : Fin n) (hab : a ≠ b)
    (ha : a ∉ g.support) (hb : b ∉ g.support) :
    Commute (g.matrix eval) ((MapGate.swap a b hab : MapGate U n).matrix eval) := by
  have hq (q : Fin n) (hq : q ∈ g.support) : Equiv.swap a b q = q := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he;subst q;exact ha hq
    · intro he;subst q;exact hb hq
  have hm : g.map (Equiv.swap a b) = g := by
    cases g with
    | single u q => simp only [map,hq q (by simp [support])]
    | cx c t h => simp only [map,hq c (by simp [support]),hq t (by simp [support])]
    | swap c t h => simp only [map,hq c (by simp [support]),hq t (by simp [support])]
  have he := MapGate.map_frame eval (Equiv.swap a b) g
  rw [hm] at he
  exact he

private theorem unary_cx_commute {n : Nat} (q c t : Fin n) (hct : c ≠ t)
    (hqc : q ≠ c) (hqt : q ≠ t) (U : Matrix.unitaryGroup Bool ℂ) :
    Commute (Matrix.unitaryAt q U) (Matrix.unitaryPerm (Register.cnot c t hct)) :=
  Matrix.unitaryAt_permutation_commute q U (Register.cnot c t hct)
    (fun x => Register.cnot_other c t q hct hqt x)
    (fun x v => Register.cnot_update c t hct q hqc hqt x v)

theorem MapGate.matrix_commute (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (g h : MapGate U n) (hd : Disjoint g.support h.support) :
    Commute (g.matrix eval) (h.matrix eval) := by
  have hn {a b : Fin n} (ha : a ∈ g.support) (hb : b ∈ h.support) : a ≠ b := by
    intro he;subst b;exact Finset.disjoint_left.mp hd ha hb
  cases g with
  | single u q =>
    cases h with
    | single v t => exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
    | cx c t hct =>
      exact unary_cx_commute q c t hct
        (hn (by simp [support]) (by simp [support])) (hn (by simp [support]) (by simp [support])) _
    | swap a b hab =>
      exact MapGate.commute_swap eval (.single u q) a b hab
        (fun hm => (hn hm (by simp [support])) rfl) (fun hm => (hn hm (by simp [support])) rfl)
  | cx c t hct =>
    cases h with
    | single u q =>
      exact (unary_cx_commute q c t hct
        (Ne.symm (hn (by simp [support]) (by simp [support])))
        (Ne.symm (hn (by simp [support]) (by simp [support]))) _).symm
    | cx a b hab =>
      unfold Commute SemiconjBy
      simp only [MapGate.matrix,← Matrix.unitaryPerm_mul]
      congr 1
      exact (Register.cnot_commute c t a b hct hab
        (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support]))).eq
    | swap a b hab =>
      exact MapGate.commute_swap eval (.cx c t hct) a b hab
        (fun hm => (hn hm (by simp [support])) rfl) (fun hm => (hn hm (by simp [support])) rfl)
  | swap a b hab =>
    exact (MapGate.commute_swap eval h a b hab
      (fun hm => (hn (by simp [support]) hm) rfl)
      (fun hm => (hn (by simp [support]) hm) rfl)).symm

theorem MapGate.commute_prefix (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (g : MapGate U n) (pre : MapCircuit U n)
    (h : ∀ k ∈ pre, Disjoint g.support k.support) :
    Commute (g.matrix eval) (pre.matrix eval) := by
  induction pre with
  | nil => exact Commute.one_right _
  | cons k rest ih =>
    exact (ih (fun a ha => h a (List.mem_cons_of_mem k ha))).mul_right
      (MapGate.matrix_commute eval g k (h k (by simp)))

end VOQC
