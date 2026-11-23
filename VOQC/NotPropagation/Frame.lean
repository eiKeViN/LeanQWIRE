/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.PhaseCancellation
public import SQIR.Equivalences.GateIdentities
public import SQIR.UnitarySem.PhaseEquivalence
public import Mathlib.Data.List.FinRange

/-! # Exact finite X frames used by NOT propagation -/

@[expose] public section
namespace VOQC.NotPropagation
open SQIR
set_option backward.isDefEq.respectTransparency false

def frameList {n : Nat} (qs : List (Fin n)) : Circuit n := qs.map Gate.x

def positions {n : Nat} (qs : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun q => decide (q ∈ qs))

@[simp] theorem mem_positions {n : Nat} (qs : Finset (Fin n)) (q : Fin n) :
    q ∈ positions qs ↔ q ∈ qs := by simp [positions]

theorem positions_nodup {n : Nat} (qs : Finset (Fin n)) : (positions qs).Nodup :=
  (List.nodup_finRange n).filter _

/-- A deterministic executable representative of the commuting pending-X frame. -/
def frame {n : Nat} (qs : Finset (Fin n)) : Circuit n := frameList (positions qs)

theorem x_commute {n : Nat} (q r : Fin n) : Commute (Gate.x q).matrix (Gate.x r).matrix := by
  by_cases h : q = r
  · subst r; exact Commute.refl _
  · exact Gate.matrix_commute _ _ (by simp [Gate.support,h])

theorem frameList_perm {n : Nat} {qs rs : List (Fin n)} (h : qs.Perm rs) :
    Circuit.matrix (frameList qs) = Circuit.matrix (frameList rs) := by
  induction h with
  | nil => rfl
  | cons q h ih => simp only [frameList,List.map_cons,Circuit.matrix_cons] at ih ⊢; rw [ih]
  | swap q r qs =>
    simp only [frameList,List.map_cons,Circuit.matrix_cons]
    rw [mul_assoc, (x_commute q r).eq, ← mul_assoc]
  | trans h k ih jh => exact ih.trans jh

@[simp] theorem frame_empty {n : Nat} : frame (∅ : Finset (Fin n)) = [] := by
  simp [frame,frameList,positions]

theorem frame_erase {n : Nat} (q : Fin n) (qs : Finset (Fin n)) (hq : q ∈ qs) :
    Circuit.matrix (frame qs) = Circuit.matrix (frame (qs.erase q)) * (Gate.x q).matrix := by
  have hp : (q :: positions (qs.erase q)).Perm (positions qs) := by
    apply (List.perm_ext_iff_of_nodup ?_ (positions_nodup _)).mpr
    · intro r
      simp only [List.mem_cons,mem_positions,Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_,hr⟩) <;> assumption
      · intro hr
        by_cases he : r = q
        · exact Or.inl he
        · exact Or.inr ⟨he,hr⟩
    · simp [List.nodup_cons,positions_nodup]
  simpa only [frame,frameList,List.map_cons,Circuit.matrix_cons] using (frameList_perm hp).symm

theorem frame_insert {n : Nat} (q : Fin n) (qs : Finset (Fin n)) (hq : q ∉ qs) :
    Circuit.matrix (frame (insert q qs)) = Circuit.matrix (frame qs) * (Gate.x q).matrix := by
  simpa [hq] using frame_erase q (insert q qs) (Finset.mem_insert_self _ _)

def toggle {n : Nat} (q : Fin n) (qs : Finset (Fin n)) : Finset (Fin n) :=
  if q ∈ qs then qs.erase q else insert q qs

theorem frame_toggle {n : Nat} (q : Fin n) (qs : Finset (Fin n)) :
    Circuit.matrix (frame (toggle q qs)) = Circuit.matrix (frame qs) * (Gate.x q).matrix := by
  unfold toggle
  split
  next h => rw [frame_erase q qs h,mul_assoc,Gate.matrix_mul_self (.x q) rfl,mul_one]
  next h => exact frame_insert q qs h

theorem frame_commute {n : Nat} (qs : Finset (Fin n)) (g : Gate n)
    (h : ∀ q ∈ qs, Commute (Gate.x q).matrix g.matrix) :
    Commute (Circuit.matrix (frame qs)) g.matrix := by
  apply Commute.symm
  apply Rewrite.gate_commute_matrix g
  intro a ha
  rcases List.mem_map.mp ha with ⟨q,hq,rfl⟩
  exact (h q (by simpa using hq)).symm

theorem frame_x_commute {n : Nat} (qs : Finset (Fin n)) (q : Fin n) :
    Commute (Circuit.matrix (frame qs)) (Gate.x q).matrix :=
  frame_commute qs _ (fun r _ => x_commute r q)

theorem frame_unary_commute {n : Nat} (qs : Finset (Fin n)) (q : Fin n)
    (g : Gate n) (hg : g.support = {q}) (hq : q ∉ qs) :
    Commute (Circuit.matrix (frame qs)) g.matrix := by
  apply frame_commute
  intro r hr
  apply Gate.matrix_commute
  have hne : r ≠ q := fun he => hq (he ▸ hr)
  change Disjoint {r} g.support
  rw [hg]
  simp [hne]

theorem frame_cnot_commute {n : Nat} (qs : Finset (Fin n)) (c t : Fin n)
    (hct : c ≠ t) (hc : c ∉ qs) :
    Commute (Circuit.matrix (frame qs)) (Gate.cx c t hct).matrix := by
  apply frame_commute
  intro r hr
  by_cases ht : r = t
  · subst r; exact Gate.x_target_commute c t hct
  · apply Gate.matrix_commute
    have hn : r ≠ c := fun he => hc (he ▸ hr)
    simp [Gate.support,hn,ht]

theorem frame_cnot_toggle {n : Nat} (qs : Finset (Fin n)) (c t : Fin n)
    (hct : c ≠ t) (hc : c ∈ qs) :
    (Gate.cx c t hct).matrix * Circuit.matrix (frame qs) =
      Circuit.matrix (frame (toggle t qs)) * (Gate.cx c t hct).matrix := by
  have he := frame_erase c qs hc
  have hcomm := frame_cnot_commute (qs.erase c) c t hct (by simp)
  have hx := SQIR.CoreEquivalences.x_cnot_control c t hct
  simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul] at hx
  rw [he,← mul_assoc,hcomm.symm.eq,mul_assoc,hx,frame_toggle]
  rw [he]
  have hcxt := x_commute c t
  simpa only [mul_assoc] using congrArg
    (fun M => Circuit.matrix (frame (qs.erase c)) * M * (Gate.cx c t hct).matrix) hcxt.symm.eq

end VOQC.NotPropagation
