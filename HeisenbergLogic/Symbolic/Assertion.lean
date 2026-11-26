/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Vector.OfFn
public import Std.Data.HashSet.Lemmas

public import HeisenbergLogic.Pauli.Product
public import HeisenbergLogic.Symbolic.Coefficient

/-! # Executable additive Pauli assertions

Assertions are finite lists of exact coefficients and full-register Pauli words. Arithmetic
retains the complex phase of ordered Pauli multiplication. Collection combines equal words
and removes zero coefficients; its deterministic term order is not a semantic canonical form.
Only matrix interpretation uses complex numbers and is noncomputable.
-/

@[expose] public section

namespace HeisenbergLogic.Symbolic

/-- A finite linear combination of Pauli strings with executable exact coefficients. -/
abbrev Assertion (n : Nat) := List (Coeff × PauliString n)

namespace Assertion

variable {n : Nat}

/-- The zero operator, represented by an empty term list. -/
def zero : Assertion n := []

/-- A single coefficient and Pauli word, without collection. -/
def term (c : Coeff) (w : PauliString n) : Assertion n := [(c, w)]

/-- A coefficient-one Pauli word. -/
def singleWord (w : PauliString n) : Assertion n := term 1 w

/-- A short constructor for a coefficient-one Pauli word. -/
def word (w : PauliString n) : Assertion n := singleWord w

/-- The identity assertion, including at register width zero. -/
def one : Assertion n := singleWord (PauliString.identity n)

/-- A Pauli at one coordinate, with identity spectators. -/
def atom (q : Fin n) (p : Pauli) : Assertion n := singleWord (PauliString.single q p)

/-- Add term lists without losing order or collecting equal words. -/
def add (a b : Assertion n) : Assertion n := a ++ b

/-- Multiply every coefficient by an exact scalar. -/
def scale (c : Coeff) (a : Assertion n) : Assertion n :=
  a.map fun t => (c * t.1, t.2)

/-- Runtime label materialization for avoiding repeated evaluation of word functions. -/
def materializeTermFast (t : Coeff × PauliString n) : Coeff × PauliString n :=
  let labels : Vector Pauli n := Vector.ofFn t.2
  (t.1, fun q => labels[q.val])

/-- Stored labels retain the exact assertion term, including its coefficient. -/
theorem materializeTermFast_eq (t : Coeff × PauliString n) : materializeTermFast t = t := by
  rcases t with ⟨c, w⟩
  apply Prod.ext
  · rfl
  · funext q
    simp [materializeTermFast]

/-- The proof view retains a term; compilation uses its proved equal stored representation. -/
def materializeTerm (t : Coeff × PauliString n) : Coeff × PauliString n := t

@[simp] theorem materializeTerm_eq (t : Coeff × PauliString n) : materializeTerm t = t := rfl

/-- The compiler's materialization rewrite is justified by exact function equality. -/
@[csimp] theorem materializeTerm_compile : @materializeTerm = @materializeTermFast := by
  funext n t
  exact (materializeTermFast_eq t).symm

/-- Distribute one coefficient-word term over the right operand. Labels are materialized at
the product-pair boundary so later products do not reevaluate accumulated word functions. -/
def mulRow (c : Coeff) (w : PauliString n) (b : Assertion n) : Assertion n :=
  b.map fun t =>
    materializeTerm
      (c * t.1 * Coeff.i ^ PauliString.productPhase w t.2, PauliString.product w t.2)

/-- Ordered multiplication distributes over both term lists and retains every Pauli phase. -/
def mul : Assertion n → Assertion n → Assertion n
  | [], _ => []
  | (c, w) :: a, b => mulRow c w b ++ mul a b

/-- Exact full-register matrix interpretation; no dense matrix is used by symbolic operations. -/
noncomputable def denote : Assertion n → Operator n
  | [] => 0
  | (c, w) :: a => Coeff.eval c • w.matrix + denote a

@[simp] theorem denote_nil : denote ([] : Assertion n) = 0 := rfl

@[simp] theorem denote_cons (c : Coeff) (w : PauliString n) (a : Assertion n) :
    denote ((c, w) :: a) = Coeff.eval c • w.matrix + denote a := rfl

@[simp] theorem denote_zero : (zero : Assertion n).denote = 0 := rfl

@[simp] theorem denote_term (c : Coeff) (w : PauliString n) :
    (term c w).denote = Coeff.eval c • w.matrix := by
  simp [term]

@[simp] theorem denote_singleWord (w : PauliString n) :
    (singleWord w).denote = w.matrix := by
  simp [singleWord]

@[simp] theorem denote_word (w : PauliString n) : (word w).denote = w.matrix := by
  simp [word]

@[simp] theorem denote_one : (one : Assertion n).denote = 1 := by
  simp [one]

@[simp] theorem denote_atom (q : Fin n) (p : Pauli) :
    (atom q p).denote = (Pauli.at q p).val := by
  simp [atom]

@[simp] theorem denote_append (a b : Assertion n) :
    denote (a ++ b) = a.denote + b.denote := by
  induction a with
  | nil => simp
  | cons t a ih =>
    rcases t with ⟨c, w⟩
    simp only [List.cons_append, denote_cons, ih, add_assoc]

@[simp] theorem denote_add (a b : Assertion n) :
    (add a b).denote = a.denote + b.denote := denote_append a b

@[simp] theorem denote_scale (c : Coeff) (a : Assertion n) :
    (scale c a).denote = Coeff.eval c • a.denote := by
  induction a with
  | nil => simp [scale]
  | cons t a ih =>
    rcases t with ⟨d, w⟩
    simpa only [scale, List.map_cons, denote_cons, map_mul, smul_add, smul_smul] using
      congrArg (fun M : Operator n => (Coeff.eval c * Coeff.eval d) • w.matrix + M) ih

private theorem denote_productTerm (c d : Coeff) (w v : PauliString n) :
    Coeff.eval (c * d * Coeff.i ^ PauliString.productPhase w v) •
        (PauliString.product w v).matrix =
      (Coeff.eval c • w.matrix) * (Coeff.eval d • v.matrix) := by
  simp only [map_mul, map_pow, Coeff.eval_i, smul_mul_assoc, mul_smul_comm,
    smul_smul, PauliString.matrix_product, mul_left_comm, mul_assoc]

private theorem denote_mulRow (c : Coeff) (w : PauliString n) (b : Assertion n) :
    (mulRow c w b).denote = (Coeff.eval c • w.matrix) * b.denote := by
  induction b with
  | nil => simp [mulRow]
  | cons t b ih =>
    rcases t with ⟨d, v⟩
    calc
      _ = Coeff.eval (c * d * Coeff.i ^ PauliString.productPhase w v) •
          (PauliString.product w v).matrix + (mulRow c w b).denote := by
        simp only [mulRow, List.map_cons, materializeTerm_eq, denote_cons]
      _ = _ := by rw [denote_productTerm, ih, denote_cons, mul_add]

@[simp] theorem denote_mul (a b : Assertion n) :
    (mul a b).denote = a.denote * b.denote := by
  induction a with
  | nil => simp [mul]
  | cons t a ih =>
    rcases t with ⟨c, w⟩
    simp only [mul, denote_append, denote_mulRow, ih, denote_cons, add_mul]

/-- Insert a term into an already collected list, merging its matching word if present. -/
def insertTerm (c : Coeff) (w : PauliString n) : Assertion n → Assertion n
  | [] => if c = 0 then [] else [(c, w)]
  | (d, v) :: a =>
      if w = v then
        if c + d = 0 then a else (c + d, v) :: a
      else (d, v) :: insertTerm c w a

/-- Collect from left to right, retaining the order of surviving first occurrences.
Equal words are compared by the constructive finite-function `DecidableEq` instance. -/
def collectTerms (a : Assertion n) : Assertion n :=
  a.foldl (fun acc t => insertTerm t.1 t.2 acc) []

/-- Finite cache key for a word; scalar coefficients deliberately do not participate. -/
def cacheWordKey (w : PauliString n) : List Nat := List.ofFn fun q =>
  match w q with | .i => 0 | .x => 1 | .y => 2 | .z => 3

/-- Cache key of an assertion term, ignoring its coefficient. -/
def cacheTermKey (t : Coeff × PauliString n) : List Nat := cacheWordKey t.2

/-- Check nonzero coefficients and fresh word keys against the accumulated hash set. -/
def distinctNonzeroAux : Assertion n → Std.HashSet (List Nat) → Bool
  | [], _ => true
  | t :: ts, seen =>
      if t.1 = 0 then false else
        if seen.contains (cacheTermKey t) then false else distinctNonzeroAux ts (seen.insert (cacheTermKey t))

private theorem distinctNonzeroAux_sound (a : Assertion n) (seen : Std.HashSet (List Nat))
    (h : distinctNonzeroAux a seen = true) :
    (∀ t ∈ a, t.1 ≠ 0) ∧ (a.map cacheTermKey).Nodup ∧ (∀ t ∈ a, cacheTermKey t ∉ seen) := by
  induction a generalizing seen with
  | nil => simp
  | cons t ts ih =>
    by_cases hc : t.1 = 0
    · simp [distinctNonzeroAux, hc] at h
    · by_cases hs : seen.contains (cacheTermKey t) = true
      · simp [distinctNonzeroAux, hc, hs] at h
      · have hs' : seen.contains (cacheTermKey t) = false := Bool.eq_false_iff.mpr hs
        have hn : distinctNonzeroAux ts (seen.insert (cacheTermKey t)) = true := by
          simpa only [distinctNonzeroAux, hc, ↓reduceIte, hs', Bool.false_eq_true] using h
        obtain ⟨hcoeff, hnodup, hfresh⟩ := ih (seen.insert (cacheTermKey t)) hn
        have htail : ∀ s ∈ ts, cacheTermKey s ≠ cacheTermKey t ∧ cacheTermKey s ∉ seen := by
          intro s hs
          have hm := hfresh s hs
          have hp : cacheTermKey t ≠ cacheTermKey s ∧ cacheTermKey s ∉ seen := by
            simpa only [Std.HashSet.mem_insert, beq_iff_eq, not_or] using hm
          exact ⟨Ne.symm hp.1, hp.2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hc
          · exact hcoeff s hs
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnodup⟩
          intro hm
          obtain ⟨s, hs, he⟩ := List.mem_map.mp hm
          exact (htail s hs).1 he
        · intro s hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact (Std.HashSet.contains_eq_false_iff_not_mem.mp hs')
          · exact (htail s hm).2

private theorem insertTerm_of_fresh (c : Coeff) (w : PauliString n) (a : Assertion n)
    (hc : c ≠ 0) (hf : cacheTermKey (c, w) ∉ a.map cacheTermKey) :
    insertTerm c w a = a ++ [(c, w)] := by
  induction a with
  | nil => simp [insertTerm, hc]
  | cons t ts ih =>
    rcases t with ⟨d, v⟩
    have hw : w ≠ v := by
      intro he
      apply hf
      exact List.mem_cons.mpr (Or.inl (congrArg cacheWordKey he))
    have ht : cacheTermKey (c, w) ∉ ts.map cacheTermKey := by
      intro hm
      exact hf (List.mem_cons_of_mem _ hm)
    simp only [insertTerm, hw, ↓reduceIte, List.cons_append, ih ht]

private theorem collectFold_of_distinct (a acc : Assertion n)
    (hc : ∀ t ∈ a, t.1 ≠ 0) (hn : ((acc ++ a).map cacheTermKey).Nodup) :
    a.foldl (fun acc t => insertTerm t.1 t.2 acc) acc = acc ++ a := by
  induction a generalizing acc with
  | nil => simp
  | cons t ts ih =>
    have hparts : (acc.map cacheTermKey ++ (t :: ts).map cacheTermKey).Nodup := by simpa using hn
    have hdisj := (List.nodup_append.mp hparts).2.2
    have hf : cacheTermKey t ∉ acc.map cacheTermKey := by
      intro hm
      exact hdisj _ hm _ (by simp) rfl
    have ht : ∀ s ∈ ts, s.1 ≠ 0 := fun s hs => hc s (List.mem_cons_of_mem _ hs)
    have hn' : (((acc ++ [t]) ++ ts).map cacheTermKey).Nodup := by
      simpa only [List.append_assoc, List.singleton_append] using hn
    simp only [List.foldl_cons]
    rw [insertTerm_of_fresh t.1 t.2 acc (hc t (by simp)) hf, ih _ ht hn']
    simp only [List.append_assoc, List.singleton_append]

/-- Avoid quadratic duplicate searches for already distinct nonzero terms. A checked finite
word-key certificate selects the fast path; every other input uses the original collector. -/
def collectFastImpl (a : Assertion n) : Assertion n :=
  if distinctNonzeroAux a ∅ then a else collectTerms a

/-- The optimization preserves the exact collected syntax, including term order. -/
theorem collectFastImpl_eq_collectTerms (a : Assertion n) : collectFastImpl a = collectTerms a := by
  unfold collectFastImpl
  split
  next h =>
    obtain ⟨hc, hn, _⟩ := distinctNonzeroAux_sound a ∅ h
    exact (collectFold_of_distinct a [] hc (by simpa using hn)).symm
  next => rfl

/-- Exact proof definition with a verified accelerated runtime implementation. -/
def collectFast (a : Assertion n) : Assertion n := collectTerms a

@[simp] theorem collectFast_eq_collectTerms (a : Assertion n) : collectFast a = collectTerms a := rfl

/-- Compilation replaces collection only after proving exact output equality. -/
@[csimp] theorem collectFast_compile : @collectFast = @collectFastImpl := by
  funext n a
  exact (collectFastImpl_eq_collectTerms a).symm

/-- Insertion preserves exactly the represented operator, including cancelling coefficients. -/
theorem denote_insertTerm (c : Coeff) (w : PauliString n) (a : Assertion n) :
    (insertTerm c w a).denote = Coeff.eval c • w.matrix + a.denote := by
  induction a with
  | nil =>
    by_cases hc : c = 0
    · simp [insertTerm, hc]
    · simp [insertTerm, hc]
  | cons t a ih =>
    rcases t with ⟨d, v⟩
    by_cases hw : w = v
    · subst w
      by_cases hsum : c + d = 0
      · have he : Coeff.eval c + Coeff.eval d = 0 := by
          simpa using congrArg Coeff.eval hsum
        simp only [insertTerm, ↓reduceIte, hsum, denote_cons]
        rw [← add_assoc, ← add_smul, he, zero_smul, zero_add]
      · simp only [insertTerm, ↓reduceIte, hsum, denote_cons, map_add, add_smul]
        exact add_assoc _ _ _
    · simp only [insertTerm, hw, ↓reduceIte, denote_cons, ih]
      exact add_left_comm _ _ _

private theorem denote_collectFold (a acc : Assertion n) :
    (a.foldl (fun acc t => insertTerm t.1 t.2 acc) acc).denote =
      acc.denote + a.denote := by
  induction a generalizing acc with
  | nil => simp
  | cons t a ih =>
    rcases t with ⟨c, w⟩
    rw [List.foldl_cons, ih, denote_insertTerm, denote_cons]
    rw [add_comm (Coeff.eval c • w.matrix) acc.denote, add_assoc]

/-- Duplicate accumulation and exact zero removal preserve the full complex matrix. -/
@[simp] theorem denote_collectTerms (a : Assertion n) :
    (collectTerms a).denote = a.denote := by
  simpa only [collectTerms, denote_nil, zero_add] using denote_collectFold a []

end Assertion
end HeisenbergLogic.Symbolic
