/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.WordOps

/-! # Compute/uncompute comparison and subtraction from the actual ripple adder -/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Compare
open Ripple WordOps
set_option backward.isDefEq.respectTransparency false

/-- Prepare the two's-complement addend and the incoming carry one. -/
def negations {m : Nat} (c : Fin m) (as : List (Fin m)) : Reversible.Circuit m :=
  .seq (.x c) (flips as)

@[simp] theorem valid_negations {m : Nat} (c : Fin m) (as : List (Fin m)) :
    (negations c as).Valid := by simp [negations, Reversible.Circuit.Valid]

@[simp] theorem support_negations {m : Nat} (c : Fin m) (as : List (Fin m)) :
    (negations c as).support = insert c as.toFinset := by
  simp [negations, Reversible.Circuit.support]

theorem negations_eval {m : Nat} (c : Fin m) (as : List (Fin m))
    (h : as.Nodup) (hc : c∉as) (x : Register m) :
    (negations c as).eval x = fun q => if q=c ∨ q∈as then !x q else x q := by
  rw [negations, Reversible.Circuit.eval, eval_flips as h]
  funext q
  by_cases hq : q=c
  · subst q
    simp [Reversible.Circuit.eval, hc]
  · simp [Reversible.Circuit.eval, hq]

theorem negations_inverse_eval {m : Nat} (c : Fin m) (as : List (Fin m))
    (h : as.Nodup) (hc : c∉as) (x : Register m) :
    (negations c as).inverse.eval x = (negations c as).eval x := by
  have hi (y : Register m) : (negations c as).eval ((negations c as).eval y) = y := by
    simp only [negations_eval c as h hc]
    funext q
    by_cases hq : q=c ∨ q∈as <;> simp [hq]
  calc
    _ = (negations c as).inverse.eval ((negations c as).eval ((negations c as).eval x)) :=
      congrArg (negations c as).inverse.eval (hi x).symm
    _ = _ := Reversible.Circuit.eval_inverse _ (valid_negations c as) _

theorem negations_value {m : Nat} (c : Fin m) (as : List (Fin m))
    (h : as.Nodup) (hc : c∉as) (x : Register m) :
    value as ((negations c as).eval x)=2^as.length-1-value as x := by
  rw [negations, Reversible.Circuit.eval, value_flips as h]
  congr 1
  exact value_update_fresh as x c (!(x c)) hc

theorem negations_value_frame {m : Nat} (c : Fin m) (as bs : List (Fin m))
    (hc : c∉bs) (hd : List.Disjoint as bs) (x : Register m) :
    value bs ((negations c as).eval x)=value bs x := by
  apply value_fresh
  intro q hq
  simp only [support_negations, Finset.mem_insert, List.mem_toFinset, not_or]
  refine ⟨?_, ?_⟩
  · intro he; exact hc (he ▸ hq)
  · exact fun ha => List.disjoint_left.mp hd ha hq

/-- The full carry of complement-a plus b plus one is precisely a≤b. -/
private theorem complement_quotient {A B t : Nat} (_ht : 0<t) (hA : A<t) (hB : B<t) :
    (t-1-A+B+1)/t = (decide (A≤B) : Bool).toNat := by
  by_cases h : A≤B
  · simp only [h, decide_true, Bool.toNat_true]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · simp only [h, decide_false, Bool.toNat_false]
    exact Nat.div_eq_of_lt (by omega)

/-- A reversible comparison changes only the output flag. -/
def comparator {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m)) : Reversible.Circuit m :=
  let p := negations c (ps.map Prod.fst)
  .seq p (.seq (carryOracle c flag ps) p.inverse)

theorem valid_comparator {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) : (comparator c flag ps).Valid := by
  exact ⟨valid_negations _ _, valid_carryOracle c flag ps h,
    (Reversible.Circuit.valid_inverse _).mpr (valid_negations _ _)⟩

/-- Source-style comparator, with arbitrary dirty flag and both words restored. -/
theorem comparator_eval {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) (x : Register m) (hc : x c=false) :
    (comparator c flag ps).eval x = Function.update x flag
      (x flag ^^ decide (value (ps.map Prod.fst) x ≤ value (ps.map Prod.snd) x)) := by
  have hcw := List.nodup_cons.mp h.tail
  have ha := hcw.2.sublist (fst_sublist_wires ps)
  have hca : c∉ps.map Prod.fst := fun hh => hcw.1 ((fst_sublist_wires ps).subset hh)
  have hcb : c∉ps.map Prod.snd := fun hh => hcw.1 ((snd_sublist_wires ps).subset hh)
  have hab := disjoint_fst_snd ps hcw.2
  let p := negations c (ps.map Prod.fst)
  have hflag : flag∉p.support := by
    simp only [p, support_negations, Finset.mem_insert, List.mem_toFinset, not_or]
    constructor
    · exact fun hh => (List.nodup_cons.mp h).1 (by simp [hh])
    · exact fun hh => (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _
        ((fst_sublist_wires ps).subset hh))
  have hpc : p.eval x c=true := by simp [p, negations_eval _ _ ha hca, hc]
  have hcarry : carryOut (p.eval x c) ps (p.eval x) =
      decide (value (ps.map Prod.fst) x ≤ value (ps.map Prod.snd) x) := by
    have hn := carryOut_value (p.eval x c) ps (p.eval x)
    rw [hpc, Bool.toNat_true, negations_value c _ ha hca,
      negations_value_frame c _ _ hcb hab] at hn
    simp only [List.length_map] at hn
    rw [complement_quotient (by positivity)
      (by simpa using value_lt (ps.map Prod.fst) x)
      (by simpa using value_lt (ps.map Prod.snd) x)] at hn
    cases hl : carryOut (p.eval x c) ps (p.eval x) <;>
      cases hr : decide (value (ps.map Prod.fst) x ≤ value (ps.map Prod.snd) x) <;>
      simp_all
  change p.inverse.eval ((carryOracle c flag ps).eval (p.eval x)) = _
  rw [carryOracle_eval c flag ps h, Reversible.Circuit.eval_update_fresh p.inverse _ flag _
    (by simpa only [Reversible.Circuit.support_inverse] using hflag),
    Reversible.Circuit.eval_inverse p (valid_negations _ _) x,
    Reversible.Circuit.eval_fresh p x flag hflag, hcarry]

theorem comparator_frame {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) (x : Register m) (hc : x c=false)
    (q : Fin m) (hq : q≠flag) : (comparator c flag ps).eval x q=x q := by
  rw [comparator_eval c flag ps h x hc, Function.update_of_ne hq]

theorem comparator_fresh {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m)) (q : Fin m)
    (hqc : q≠c) (hqf : q≠flag) (hqw : q∉wires ps) : q∉(comparator c flag ps).support := by
  have hqa : q∉ps.map Prod.fst := fun hh => hqw ((fst_sublist_wires ps).subset hh)
  simp only [comparator, Reversible.Circuit.support, Reversible.Circuit.support_inverse,
    support_negations, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, not_or]
  exact ⟨⟨hqc,hqa⟩, carryOracle_fresh c flag ps q hqc hqf hqw, ⟨hqc,hqa⟩⟩

/-- Subtraction by the first word, with the incoming carry and addend restored. -/
def subtractor {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) : Reversible.Circuit m :=
  let p := negations c (ps.map Prod.fst)
  .seq p (.seq (adder c ps) p.inverse)

theorem valid_subtractor {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) : (subtractor c ps).Valid :=
  ⟨valid_negations _ _, valid_adder c ps h,
    (Reversible.Circuit.valid_inverse _).mpr (valid_negations _ _)⟩

/-- Every coordinate outside the subtraction target is restored exactly. -/
theorem subtractor_frame {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) (q : Fin m) (hq : q∉ps.map Prod.snd) :
    (subtractor c ps).eval x q=x q := by
  have hcw := List.nodup_cons.mp h
  have ha := hcw.2.sublist (fst_sublist_wires ps)
  have hca : c∉ps.map Prod.fst := fun hh => hcw.1 ((fst_sublist_wires ps).subset hh)
  let p := negations c (ps.map Prod.fst)
  have hm := adder_frame c ps h (p.eval x) q hq
  change p.inverse.eval ((adder c ps).eval (p.eval x)) q=x q
  rw [negations_inverse_eval c _ ha hca, negations_eval c _ ha hca]
  change (if q=c ∨ q∈ps.map Prod.fst then !((adder c ps).eval (p.eval x) q)
    else (adder c ps).eval (p.eval x) q)=x q
  rw [hm]
  simp only [p, negations_eval c _ ha hca]
  by_cases hn : q=c ∨ q∈ps.map Prod.fst <;> simp only [hn, ite_true, ite_false, Bool.not_not]

/-- Natural subtraction modulo the actual finite word size. -/
theorem subtractor_value {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) (hc : x c=false) :
    value (ps.map Prod.snd) ((subtractor c ps).eval x)=
      (value (ps.map Prod.snd) x+2^ps.length-value (ps.map Prod.fst) x)%2^ps.length := by
  have hcw := List.nodup_cons.mp h
  have ha := hcw.2.sublist (fst_sublist_wires ps)
  have hca : c∉ps.map Prod.fst := fun hh => hcw.1 ((fst_sublist_wires ps).subset hh)
  have hcb : c∉ps.map Prod.snd := fun hh => hcw.1 ((snd_sublist_wires ps).subset hh)
  have hab := disjoint_fst_snd ps hcw.2
  let p := negations c (ps.map Prod.fst)
  have hpc : p.eval x c=true := by simp [p, negations_eval _ _ ha hca, hc]
  change value (ps.map Prod.snd) (p.inverse.eval ((adder c ps).eval (p.eval x)))=_
  rw [negations_inverse_eval c _ ha hca,
    negations_value_frame c _ _ hcb hab, adder_value c ps h,
    negations_value c _ ha hca, negations_value_frame c _ _ hcb hab, hpc]
  simp only [Bool.toNat_true, List.length_map]
  congr 1
  have hlt := value_lt (ps.map Prod.fst) x
  simp only [List.length_map] at hlt
  omega

theorem subtractor_fresh {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) (q : Fin m)
    (hqc : q≠c) (hqw : q∉wires ps) : q∉(subtractor c ps).support := by
  have hqa : q∉ps.map Prod.fst := fun hh => hqw ((fst_sublist_wires ps).subset hh)
  simp only [subtractor, Reversible.Circuit.support, Reversible.Circuit.support_inverse,
    support_negations, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, not_or]
  exact ⟨⟨hqc,hqa⟩, adder_fresh c ps q hqc hqw, ⟨hqc,hqa⟩⟩

end SQIR.Shor.Arithmetic.Compare
