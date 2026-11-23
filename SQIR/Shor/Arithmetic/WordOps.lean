/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.Ripple
public import SQIR.Shor.Arithmetic.WordSemantics

/-! # Linear-size reversible operations on selected arithmetic words -/

@[expose] public section
namespace SQIR.Shor.Arithmetic.WordOps
open Reversible
open Ripple
set_option backward.isDefEq.respectTransparency false

theorem fst_sublist_wires {m : Nat} (ps : List (Fin m×Fin m)) :
    List.Sublist (ps.map Prod.fst) (wires ps) := by
  induction ps with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    exact List.Sublist.cons_cons a (List.Sublist.cons b ih)

theorem snd_sublist_wires {m : Nat} (ps : List (Fin m×Fin m)) :
    List.Sublist (ps.map Prod.snd) (wires ps) := by
  induction ps with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    exact List.Sublist.cons a (List.Sublist.cons_cons b ih)

theorem disjoint_fst_snd {m : Nat} (ps : List (Fin m×Fin m)) (h : (wires ps).Nodup) :
    List.Disjoint (ps.map Prod.fst) (ps.map Prod.snd) := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  induction ps with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have h₀ := List.nodup_cons.mp h
    have h₁ := List.nodup_cons.mp h₀.2
    have hd : (wires ps).Nodup := h₁.2
    have ha : a ∉ wires ps := fun hh => h₀.1 (by simp [hh])
    have hb : b ∉ wires ps := h₁.1
    have hab : a≠b := fun hh => h₀.1 (by simp [hh])
    simp only [List.map_cons, List.mem_cons] at hq hq'
    rcases hq with rfl | hq
    · rcases hq' with he | hq'
      · exact hab he
      · exact ha ((snd_sublist_wires ps).subset hq')
    · rcases hq' with rfl | hq'
      · exact hb ((fst_sublist_wires ps).subset hq)
      · exact ih hd hq hq'

theorem value_update_fresh {m : Nat} (qs : List (Fin m)) (x : Register m)
    (q : Fin m) (b : Bool) (hq : q ∉ qs) :
    value qs (Function.update x q b) = value qs x := by
  apply value_congr qs
  intro r hr
  have hrq : r ≠ q := by intro he; apply hq; simpa only [he] using hr
  simp only [Function.update_of_ne hrq]

theorem value_fresh {m : Nat} (p : Reversible.Circuit m) (qs : List (Fin m))
    (x : Register m) (h : ∀ q ∈ qs, q ∉ p.support) : value qs (p.eval x) = value qs x := by
  apply value_congr qs
  exact fun q hq => Reversible.Circuit.eval_fresh p x q (h q hq)

/-- Apply one X gate to each selected coordinate. -/
def flips {m : Nat} : List (Fin m) → Reversible.Circuit m
  | [] => .skip
  | q::qs => .seq (.x q) (flips qs)

@[simp] theorem valid_flips {m : Nat} (qs : List (Fin m)) : (flips qs).Valid := by
  induction qs <;> simp [flips, Reversible.Circuit.Valid, *]

@[simp] theorem support_flips {m : Nat} (qs : List (Fin m)) :
    (flips qs).support = qs.toFinset := by
  induction qs <;> simp [flips, Reversible.Circuit.support, *, Finset.singleton_union]

/-- Distinct wire flips implement the actual bitwise complement on their word. -/
theorem eval_flips {m : Nat} (qs : List (Fin m)) (hqs : qs.Nodup) (x : Register m) :
    (flips qs).eval x = fun q => if q ∈ qs then !x q else x q := by
  induction qs generalizing x with
  | nil => rfl
  | cons t qs ih =>
    have ht : t ∉ qs := (List.nodup_cons.mp hqs).1
    have hn : qs.Nodup := (List.nodup_cons.mp hqs).2
    rw [flips, Reversible.Circuit.eval, ih hn]
    funext q
    by_cases hq : q=t
    · subst q
      simp [Reversible.Circuit.eval, ht]
    · simp [Reversible.Circuit.eval, hq]

/-- Complementing a bounded word is natural subtraction from the all-one word. -/
theorem value_not {m : Nat} (qs : List (Fin m)) (x : Register m) :
    value qs (fun q => !x q) = 2^qs.length-1-value qs x := by
  have hsum : value qs (fun q => !x q)+value qs x=2^qs.length-1 := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hp : 0 < 2^qs.length := by positivity
      simp only [value, List.length_cons, Nat.pow_succ]
      cases hx : x q <;> simp only [Bool.not_false, Bool.not_true,
        Bool.toNat_false, Bool.toNat_true]
      all_goals omega
  omega

theorem value_flips {m : Nat} (qs : List (Fin m)) (hqs : qs.Nodup) (x : Register m) :
    value qs ((flips qs).eval x) = 2^qs.length-1-value qs x := by
  rw [eval_flips qs hqs]
  have hc : value qs (fun q => if q ∈ qs then !x q else x q) =
      value qs (fun q => !x q) := value_congr qs (by intros; simp_all)
  rw [hc, value_not]

/-- Reading the same selected coordinates as an integer loses no bit information. -/
theorem value_eq_iff {m : Nat} (qs : List (Fin m)) (x y : Register m) :
    value qs x = value qs y ↔ ∀ q ∈ qs, x q = y q := by
  constructor
  · intro h
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hq : x q = y q := by
        cases hx : x q <;> cases hy : y q <;>
          simp only [value, hx, hy, Bool.toNat_false, Bool.toNat_true] at h ⊢
        all_goals omega
      have ht : value qs x = value qs y := by
        simp only [value, hq] at h
        omega
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq
      · exact ih ht r hr
  · exact value_congr qs

/-- Load a classical natural constant by X gates, least significant bit first. -/
def prepare {m : Nat} : List (Fin m) → Nat → Reversible.Circuit m
  | [], _ => .skip
  | q::qs, k => .seq (if k.testBit 0 then .x q else .skip) (prepare qs (k/2))

@[simp] theorem valid_prepare {m : Nat} (qs : List (Fin m)) (k : Nat) :
    (prepare qs k).Valid := by
  induction qs generalizing k with
  | nil => trivial
  | cons q qs ih =>
    simp only [prepare, Reversible.Circuit.Valid]
    split <;> exact ⟨trivial, ih _⟩

theorem support_prepare {m : Nat} (qs : List (Fin m)) (k : Nat) :
    (prepare qs k).support ⊆ qs.toFinset := by
  induction qs generalizing k with
  | nil => simp [prepare, Reversible.Circuit.support]
  | cons q qs ih =>
    have ht := Finset.Subset.trans (ih (k/2))
      (by simp : qs.toFinset ⊆ (q::qs).toFinset)
    cases hk : k.testBit 0
    · simpa [prepare, Reversible.Circuit.support, hk] using ht
    · simpa [prepare, Reversible.Circuit.support, hk] using
        (Finset.union_subset (by simp : {q} ⊆ (q::qs).toFinset) ht)

/-- Constant loading into a clean word executes only linear many local X gates. -/
theorem value_prepare_zero {m : Nat} (qs : List (Fin m)) (hqs : qs.Nodup)
    (x : Register m) (hx : ∀ q ∈ qs, x q = false) (k : Nat) :
    value qs ((prepare qs k).eval x) = k % 2^qs.length := by
  induction qs generalizing x k with
  | nil => simp only [value, List.length_nil, pow_zero, Nat.mod_one]
  | cons q qs ih =>
    have hnot : q ∉ qs := (List.nodup_cons.mp hqs).1
    have hn : qs.Nodup := (List.nodup_cons.mp hqs).2
    let first : Reversible.Circuit m := if k.testBit 0 then .x q else .skip
    let y := first.eval x
    have hy : ∀ r ∈ qs, y r = false := by
      intro r hr
      have hrq : r ≠ q := by intro he; exact hnot (he ▸ hr)
      dsimp [y, first]
      split <;> simp [Reversible.Circuit.eval, Function.update_of_ne hrq, hx r (by simp [hr])]
    have hyq : y q = k.testBit 0 := by
      dsimp [y, first]
      have hxq := hx q (by simp)
      cases hk : k.testBit 0 <;> simp [Reversible.Circuit.eval, hxq]
    have htail := ih hn y hy (k/2)
    have hqfresh : q ∉ (prepare qs (k/2)).support := by
      intro h
      have := support_prepare qs (k/2) h
      exact hnot (by simpa using this)
    change value (q::qs) ((Reversible.Circuit.seq first (prepare qs (k/2))).eval x) = _
    simp only [Reversible.Circuit.eval, value]
    change (((prepare qs (k/2)).eval y) q).toNat +
      2*value qs ((prepare qs (k/2)).eval y) = _
    rw [Reversible.Circuit.eval_fresh _ y q hqfresh, hyq, htail]
    rw [List.length_cons, Nat.pow_succ', Nat.mod_mul]
    simp only [Nat.toNat_testBit, pow_zero, Nat.div_one]

end SQIR.Shor.Arithmetic.WordOps
