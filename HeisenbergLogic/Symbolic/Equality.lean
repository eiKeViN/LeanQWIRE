/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Propagation
public import HeisenbergLogic.Symbolic.Field
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Lex

/-! # Order-independent exact additive assertion comparisons

Terms are sorted by an injective finite rational key before collection, then sorted again
after exact duplicate accumulation and zero cancellation. Pre-sorting makes this normal form
invariant under every input permutation. Successful comparison implies exact operator equality;
semantic completeness is not needed by the forward verifier and is not asserted here.
-/

@[expose] public section

namespace HeisenbergLogic.Symbolic.Equality

variable {n : Nat}

/-- A finite alphabet code used only to impose deterministic term order. -/
def pauliRank : Pauli → Nat
  | .i => 0
  | .x => 1
  | .y => 2
  | .z => 3

private theorem pauliRank_injective : Function.Injective pauliRank := by
  intro a b h
  cases a <;> cases b <;> simp_all [pauliRank]

/-- Fixed-width word labels followed by the coefficient's four exact rational coordinates. -/
def termKey (t : Coeff × PauliString n) : List ℚ :=
  List.ofFn (fun q => (pauliRank (t.2 q) : ℚ)) ++
    [t.1.re.re, t.1.re.im, t.1.im.re, t.1.im.im]

/-- The sorting key retains the entire coefficient and word, without a phase quotient. -/
theorem termKey_injective : Function.Injective (termKey (n := n)) := by
  intro a b h
  have hw := congrArg (List.take n) h
  have hc := congrArg (List.drop n) h
  simp [termKey] at hw hc
  apply Prod.ext
  · apply QuadraticAlgebra.ext
    · apply QuadraticAlgebra.ext <;> tauto
    · apply QuadraticAlgebra.ext <;> tauto
  · funext q
    apply pauliRank_injective
    exact_mod_cast congrFun hw q

/-- The term order is transferred from its injective rational-list key. -/
abbrev termOrder : LinearOrder (Coeff × PauliString n) :=
  LinearOrder.lift' termKey termKey_injective

/-- Sort exact terms by their fully faithful finite key. -/
def sortTerms (a : Assertion n) : Assertion n :=
  let : LinearOrder (Coeff × PauliString n) := termOrder
  a.mergeSort (fun a b => decide (a ≤ b))

@[simp] theorem sortTerms_nil : sortTerms ([] : Assertion n) = [] := by
  exact List.mergeSort_nil

@[simp] theorem sortTerms_singleton (t : Coeff × PauliString n) :
    sortTerms [t] = [t] := by exact List.mergeSort_singleton t

/-- Transparent insertion used to evaluate closed sorting certificates in the kernel. -/
def insertReference (t : Coeff × PauliString n) : Assertion n → Assertion n
  | [] => [t]
  | b :: bs => if termKey t ≤ termKey b then t :: b :: bs else b :: insertReference t bs

/-- Transparent proof-evaluation view of the same sorted terms. -/
def sortTermsReference : Assertion n → Assertion n
  | [] => []
  | t :: ts => insertReference t (sortTermsReference ts)

private theorem insertReference_eq (t : Coeff × PauliString n) (a : Assertion n) :
    insertReference t a = @List.orderedInsert _
      (@LE.le _ (termOrder (n := n)).toLE) (termOrder (n := n)).toDecidableLE t a := by
  induction a with
  | nil => simp only [insertReference, List.orderedInsert_nil]
  | cons b a ih =>
    change (if termKey t ≤ termKey b then _ else _) = _
    simp only [List.orderedInsert_cons, ← ih]
    rfl

private theorem sortTermsReference_eq (a : Assertion n) :
    sortTermsReference a = @List.insertionSort _
      (@LE.le _ (termOrder (n := n)).toLE) (termOrder (n := n)).toDecidableLE a := by
  induction a with
  | nil => simp only [sortTermsReference, List.insertionSort_nil]
  | cons t a ih => rw [sortTermsReference, List.insertionSort_cons, insertReference_eq, ih]

/-- Clients can reduce this view in the kernel when upstream merge sort is opaque. -/
theorem sortTerms_eq_reference (a : Assertion n) :
    sortTerms a = sortTermsReference a := by
  let : LinearOrder (Coeff × PauliString n) := termOrder
  exact (List.mergeSort_eq_insertionSort (· ≤ ·) a).trans (sortTermsReference_eq a).symm

theorem sortTerms_perm (a : Assertion n) : (sortTerms a).Perm a := by
  exact List.mergeSort_perm _ _

/-- Equivalent input permutations produce literally equal sorted terms. -/
theorem sortTerms_eq_of_perm {a b : Assertion n} (h : a.Perm b) :
    sortTerms a = sortTerms b := by
  let : LinearOrder (Coeff × PauliString n) := termOrder
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) a)
    (List.pairwise_mergeSort' (· ≤ ·) b)
    ((sortTerms_perm a).trans (h.trans (sortTerms_perm b).symm))

private theorem denote_eq_sum (a : Assertion n) :
    a.denote = (a.map (fun t => Coeff.eval t.1 • t.2.matrix)).sum := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    rcases t with ⟨c, w⟩
    simp only [Assertion.denote_cons, List.map_cons, List.sum_cons, ih]

/-- Reordering terms preserves the exact additive operator. -/
theorem denote_eq_of_perm {a b : Assertion n} (h : a.Perm b) : a.denote = b.denote := by
  rw [denote_eq_sum, denote_eq_sum]
  exact (h.map _).sum_eq

@[simp] theorem denote_sortTerms (a : Assertion n) : (sortTerms a).denote = a.denote :=
  denote_eq_of_perm (sortTerms_perm a)

/-- Deterministic exact collection independent of the input term order. -/
def canonical (a : Assertion n) : Assertion n :=
  sortTerms (Assertion.collectTerms (sortTerms a))

@[simp] theorem canonical_nil : canonical ([] : Assertion n) = [] := by
  simp [canonical, Assertion.collectTerms]

@[simp] theorem canonical_singleton (c : Coeff) (w : PauliString n) :
    canonical [(c, w)] = if c = 0 then [] else [(c, w)] := by
  by_cases hc : c = 0 <;>
    simp [canonical, Assertion.collectTerms, Assertion.insertTerm, hc]

/-- Kernel-reducible reference view, with the same mathematical output as `canonical`. -/
def canonicalReference (a : Assertion n) : Assertion n :=
  sortTermsReference (Assertion.collectTerms (sortTermsReference a))

theorem canonical_eq_reference (a : Assertion n) : canonical a = canonicalReference a := by
  simp only [canonical, canonicalReference, sortTerms_eq_reference]

@[simp] theorem denote_canonical (a : Assertion n) : (canonical a).denote = a.denote := by
  simp only [canonical, denote_sortTerms, Assertion.denote_collectTerms]

theorem canonical_eq_of_perm {a b : Assertion n} (h : a.Perm b) :
    canonical a = canonical b := by
  simp only [canonical, sortTerms_eq_of_perm h]

/-- Equality of canonical representations is sound for the complete complex operator. -/
theorem denote_eq_of_canonical_eq {a b : Assertion n} (h : canonical a = canonical b) :
    a.denote = b.denote := by
  simpa only [denote_canonical] using congrArg Assertion.denote h

/-- Executable exact comparison, including phase and coefficient signs. -/
def check (a b : Assertion n) : Bool :=
  if Assertion.collectTerms a = Assertion.collectTerms b then true
  else decide (canonical a = canonical b)

/-- Rewrite a closed check to transparent reference arithmetic before kernel evaluation. -/
theorem check_eq_reference (a b : Assertion n) :
    check a b = if Assertion.collectTerms a = Assertion.collectTerms b then true
      else decide (canonicalReference a = canonicalReference b) := by
  simp only [check, canonical_eq_reference]

theorem check_sound {a b : Assertion n} (h : check a b = true) : a.denote = b.denote := by
  unfold check at h
  split_ifs at h with he
  · simpa only [Assertion.denote_collectTerms] using congrArg Assertion.denote he
  · exact denote_eq_of_canonical_eq (of_decide_eq_true h)

theorem check_of_perm {a b : Assertion n} (h : a.Perm b) : check a b = true := by
  simp only [check, canonical_eq_of_perm h, decide_true, ite_self]

/-- Compare an actual computed forward output with the expected assertion after collection. -/
def checkForward (c : SQIR.Circuit n) (a b : Assertion n) : Bool :=
  match Symbolic.forward c a with
  | none => false
  | some actual => check actual b

/-- Successful order-independent checking certifies the actual circuit intertwiner. -/
theorem checkForward_sound {c : SQIR.Circuit n} {a b : Assertion n}
    (h : checkForward c a b = true) : Intertwines c a.denote b.denote := by
  cases hf : Symbolic.forward c a with
  | none => simp [checkForward, hf] at h
  | some actual =>
    have he : actual.denote = b.denote := check_sound (by simpa [checkForward, hf] using h)
    simpa only [he] using Symbolic.forward_sound hf

theorem checkForward_triple {c : SQIR.Circuit n} {a b : Assertion n}
    (h : checkForward c a b = true) : Triple c a.denote b.denote :=
  (checkForward_sound h).sound

end HeisenbergLogic.Symbolic.Equality
