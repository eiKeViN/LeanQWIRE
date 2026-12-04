/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Congruence.BigOperators

/-!
# Free scalar expressions and generated scalar theories

Native multivariate polynomials provide the free commutative semiring over the coefficient
semiring. The source list-of-monomials representation maps into this native object; the
bridge retains coefficient and variable multiplicity while identifying the usual semiring
laws. Additional equations generate a native `RingCon`, rather than being replaced by
literal polynomial equality. Concrete interpretations descend through its quotient exactly
when they respect those equations. A source coefficient relation can itself be represented
by a native congruence quotient before forming polynomials.
-/

@[expose] public section

noncomputable section

namespace TensorLean.ScalarTheory

variable {X R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Canonical free commutative scalar expressions with coefficients in `R`. -/
abbrev Polynomial (X R : Type*) [CommSemiring R] := MvPolynomial X R

/-- The source's list of coefficient/variable-list monomials, before base normalization. -/
abbrev Raw (X R : Type*) := List (R × List X)

/-- Interpret a source monomial, retaining every repeated variable occurrence. -/
def monomial (r : R) (xs : List X) : Polynomial X R :=
  MvPolynomial.C r * (xs.map MvPolynomial.X).prod

/-- Bridge the source's raw finite sum to Mathlib's canonical polynomial representation. -/
def ofRaw (terms : Raw X R) : Polynomial X R :=
  (terms.map fun term => monomial term.1 term.2).sum

@[simp] theorem ofRaw_nil : ofRaw ([] : Raw X R) = 0 := rfl

@[simp] theorem ofRaw_cons (term : R × List X) (terms : Raw X R) :
    ofRaw (term :: terms) = monomial term.1 term.2 + ofRaw terms := rfl

@[simp] theorem ofRaw_append (terms other : Raw X R) :
    ofRaw (terms ++ other) = ofRaw terms + ofRaw other := by
  simp [ofRaw]

@[simp] theorem monomial_nil (r : R) : monomial r ([] : List X) = MvPolynomial.C r := by
  simp [monomial]

/-- A repeated scalar variable is a power, not a set-like single occurrence. -/
@[simp] theorem monomial_singleton (r : R) (x : X) :
    monomial r [x] = MvPolynomial.C r * MvPolynomial.X x := by
  simp [monomial]

/-- Source base normalization may remove a zero-coefficient summand. -/
@[simp] theorem ofRaw_zero_cons (xs : List X) (terms : Raw X R) :
    ofRaw ((0, xs) :: terms) = ofRaw terms := by
  simp [monomial]

/-- Source base normalization may combine coefficients of the same variable list. -/
theorem ofRaw_merge (r s : R) (xs : List X) (terms : Raw X R) :
    ofRaw ((r, xs) :: (s, xs) :: terms) = ofRaw ((r + s, xs) :: terms) := by
  simp only [ofRaw_cons, monomial, map_add]
  rw [add_mul, add_assoc]

/-- Ordering monomial factors is immaterial in the source's commutative scalar algebra. -/
theorem monomial_perm (r : R) {xs ys : List X} (h : xs.Perm ys) :
    monomial r xs = monomial r ys := by
  exact congrArg (MvPolynomial.C r * ·) (h.map MvPolynomial.X).prod_eq

/-- Ordering summands is immaterial, without removing repeated summands. -/
theorem ofRaw_perm {terms other : Raw X R} (h : terms.Perm other) :
    ofRaw terms = ofRaw other :=
  (h.map fun (term : R × List X) => monomial term.1 term.2).sum_eq

/-- Cartesian-product multiplication of the source's raw monomial lists. -/
def mulRaw (terms other : Raw X R) : Raw X R :=
  terms.flatMap fun term => other.map fun next => (term.1 * next.1, term.2 ++ next.2)

@[simp] theorem monomial_mul (r s : R) (xs ys : List X) :
    monomial (r * s) (xs ++ ys) = monomial r xs * monomial s ys := by
  simp only [monomial, map_mul, List.map_append, List.prod_append]
  ac_rfl

private theorem ofRaw_map_mul (r : R) (xs : List X) (other : Raw X R) :
    ofRaw (other.map fun next => (r * next.1, xs ++ next.2)) =
      monomial r xs * ofRaw other := by
  induction other with
  | nil => simp
  | cons next tail ih =>
      simp only [List.map_cons, ofRaw_cons, monomial_mul, mul_add]
      rw [ih]

/-- The bridge preserves source multiplication, including repeated monomial occurrences. -/
@[simp] theorem ofRaw_mulRaw (terms other : Raw X R) :
    ofRaw (mulRaw terms other) = ofRaw terms * ofRaw other := by
  induction terms with
  | nil => simp [mulRaw]
  | cons term rest ih =>
      change ofRaw ((other.map fun next =>
        (term.1 * next.1, term.2 ++ next.2)) ++ mulRaw rest other) =
          ofRaw (term :: rest) * ofRaw other
      rw [ofRaw_append, ofRaw_map_mul, ih, ofRaw_cons, add_mul]

/-- Change raw coefficients without changing summand or variable multiplicities. -/
def mapCoefficients (f : R → S) (terms : Raw X R) : Raw X S :=
  terms.map fun term => (f term.1, term.2)

/-- The raw bridge respects an arbitrary supplied coefficient congruence, using its
native quotient as coefficients. Factor lists are compared up to source permutation. -/
theorem ofRaw_coefficients_congr (c : RingCon R) {terms other : Raw X R}
    (h : List.Forall₂ (fun term next => c term.1 next.1 ∧ term.2.Perm next.2) terms other) :
    ofRaw (mapCoefficients c.mk' terms) = ofRaw (mapCoefficients c.mk' other) := by
  induction h with
  | nil => rfl
  | @cons term next terms other hhead _ ih =>
      change monomial (c.mk' term.1) term.2 + ofRaw (mapCoefficients c.mk' terms) =
        monomial (c.mk' next.1) next.2 + ofRaw (mapCoefficients c.mk' other)
      have hc : c.mk' term.1 = c.mk' next.1 := c.eq.mpr hhead.1
      rw [ih, hc, monomial_perm _ hhead.2]

/-- Evaluation permits an arbitrary coefficient homomorphism and variable assignment. -/
abbrev evaluator (coefficients : R →+* S) (values : X → S) : Polynomial X R →+* S :=
  MvPolynomial.eval₂Hom coefficients values

@[simp] theorem evaluator_monomial (coefficients : R →+* S) (values : X → S)
    (r : R) (xs : List X) :
    evaluator coefficients values (monomial r xs) =
      coefficients r * (xs.map values).prod := by
  rw [monomial, map_mul, MvPolynomial.eval₂Hom_C, map_list_prod]
  have hm : ((xs.map MvPolynomial.X).map (evaluator coefficients values)) =
      xs.map values := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => MvPolynomial.eval₂Hom_X' coefficients values x
  rw [hm]

/-- The bridge commutes with the source's coefficient-times-list-product evaluation. -/
@[simp] theorem evaluator_ofRaw (coefficients : R →+* S) (values : X → S)
    (terms : Raw X R) :
    evaluator coefficients values (ofRaw terms) =
      (terms.map fun term => coefficients term.1 * (term.2.map values).prod).sum := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
      rw [ofRaw_cons, map_add, evaluator_monomial, ih]
      rfl

/-- The smallest native scalar congruence containing the supplied extra equations. -/
def generated (equations : Polynomial X R → Polynomial X R → Prop) :
    RingCon (Polynomial X R) := ringConGen equations

/-- The free scalar theory modulo the supplied equations. -/
abbrev Quotient (equations : Polynomial X R → Polynomial X R → Prop) :=
  (generated equations).Quotient

/-- Every supplied equation holds in the generated scalar theory. -/
theorem of_equation {equations : Polynomial X R → Polynomial X R → Prop}
    {p q : Polynomial X R} (h : equations p q) : generated equations p q :=
  RingCon.le_ringConGen _ _ h

/-- A concrete interpretation sound on generating equations is sound on their full
additive/multiplicative/equivalence closure. No decision procedure for scalar equality is used. -/
theorem generated_sound {equations : Polynomial X R → Polynomial X R → Prop}
    (f : Polynomial X R →+* S)
    (sound : ∀ p q, equations p q → f p = f q)
    {p q : Polynomial X R} (h : generated equations p q) : f p = f q :=
  (RingCon.ringConGen_le.mpr (show equations ≤ ⇑(RingCon.ker f) from sound)) h

/-- Equality of quotient representatives is precisely generated scalar equivalence. -/
@[simp] theorem quotient_eq_iff (equations : Polynomial X R → Polynomial X R → Prop)
    (p q : Polynomial X R) :
    (generated equations).mk' p = (generated equations).mk' q ↔ generated equations p q :=
  (generated equations).eq

/-- Descend any sound concrete interpretation to the constructed scalar theory. -/
def lift (equations : Polynomial X R → Polynomial X R → Prop)
    (f : Polynomial X R →+* S) (sound : ∀ p q, equations p q → f p = f q) :
    Quotient equations →+* S :=
  (generated equations).lift f
    (RingCon.ringConGen_le.mpr (show equations ≤ ⇑(RingCon.ker f) from sound))

@[simp] theorem lift_mk (equations : Polynomial X R → Polynomial X R → Prop)
    (f : Polynomial X R →+* S) (sound : ∀ p q, equations p q → f p = f q)
    (p : Polynomial X R) : lift equations f sound ((generated equations).mk' p) = f p := rfl

/-- A sound interpretation is determined uniquely by its values on scalar representatives. -/
theorem lift_unique (equations : Polynomial X R → Polynomial X R → Prop)
    (f : Polynomial X R →+* S) (sound : ∀ p q, equations p q → f p = f q)
    (other : Quotient equations →+* S)
    (commutes : other.comp (generated equations).mk' = f) : other = lift equations f sound :=
  RingCon.lift_unique _ other commutes

end TensorLean.ScalarTheory
