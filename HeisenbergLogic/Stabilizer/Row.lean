/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Assertion

/-! # Phase-aware Pauli rows for stabilizer clients

A row is a Pauli word with one of the four scalar phases. This project representation keeps
the phase needed by generator operations and bridges directly to additive assertions.
It deliberately admits non-Hermitian rows; no commutativity premise is required for its
matrix multiplication or inverse laws. Physical stabilizer-family restrictions are separate.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer

/-- A full-register Pauli word with an exact power-of-i scalar phase. -/
structure PhasedPauli (n : Nat) where
  phase : Fin 4
  word : PauliString n
  deriving DecidableEq

namespace PhasedPauli

variable {n : Nat}

/-- Finite row data for computation, export and kernel-checked result comparison. -/
def code (r : PhasedPauli n) : Nat × List Pauli := (r.phase.val, List.ofFn r.word)

/-- The finite client representation retains the complete phase and word. -/
theorem code_injective : Function.Injective (code : PhasedPauli n → Nat × List Pauli) := by
  intro a b h
  have hp : a.phase = b.phase := Fin.ext (congrArg Prod.fst h)
  have hw : a.word = b.word := List.ofFn_injective (congrArg Prod.snd h)
  cases a
  cases b
  cases hp
  cases hw
  rfl

theorem code_eq_iff (a b : PhasedPauli n) : a.code = b.code ↔ a = b :=
  code_injective.eq_iff

/-- Lift a checked equality of finite row codes to the mathematical row representation. -/
theorem eq_of_code_eq {a b : PhasedPauli n} (h : a.code = b.code) : a = b :=
  code_injective h

/-- Clients can compare finite row lists without reducing function-valued row equality. -/
theorem rows_eq_of_codes_eq {a b : List (PhasedPauli n)}
    (h : a.map code = b.map code) : a = b :=
  (List.map_inj_right (fun _ _ he => code_injective he)).mp h

/-- The identity row on every register width, including the vacuum. -/
def identity : PhasedPauli n := ⟨0, PauliString.identity n⟩

/-- A phase-zero Pauli at one actual coordinate, with identity spectators. -/
def atom (q : Fin n) (p : Pauli) : PhasedPauli n := ⟨0, PauliString.single q p⟩

/-- Exact full-register interpretation of a row. -/
noncomputable def matrix (r : PhasedPauli n) : Operator n :=
  (Complex.I ^ r.phase.val) • r.word.matrix

/-- Ordered row multiplication, retaining its full complex phase modulo four. -/
def mul (a b : PhasedPauli n) : PhasedPauli n :=
  ⟨⟨(a.phase.val + b.phase.val + PauliString.productPhase a.word b.word) % 4,
      Nat.mod_lt _ (by decide)⟩, PauliString.product a.word b.word⟩

@[simp] theorem word_mul (a b : PhasedPauli n) :
    (a.mul b).word = PauliString.product a.word b.word := rfl

/-- The inverse conjugates the scalar phase; the Pauli word is its own inverse. -/
def inverse (a : PhasedPauli n) : PhasedPauli n :=
  ⟨⟨(4 - a.phase.val) % 4, Nat.mod_lt _ (by decide)⟩, a.word⟩

@[simp] theorem matrix_identity : (identity : PhasedPauli n).matrix = 1 := by
  simp [matrix, identity]

@[simp] theorem matrix_atom (q : Fin n) (p : Pauli) :
    (atom q p).matrix = (Pauli.at q p).val := by simp [atom, matrix]

/-- Reducing an accumulated phase exponent modulo four preserves its exact scalar. -/
theorem i_pow_mod (k : Nat) : (Complex.I : ℂ) ^ (k % 4) = Complex.I ^ k := by
  have hI : (Complex.I : ℂ) ^ 4 = 1 := by norm_num [pow_succ]
  exact (pow_eq_pow_mod k hI).symm

/-- The executable row product agrees with ordered operator multiplication. -/
theorem matrix_mul (a b : PhasedPauli n) :
    (a.mul b).matrix = a.matrix * b.matrix := by
  simp only [matrix, mul, smul_mul_smul_comm, PauliString.matrix_product, smul_smul]
  rw [i_pow_mod]
  simp only [pow_add, mul_assoc]

@[simp] theorem inverse_mul (a : PhasedPauli n) : a.inverse.mul a = identity := by
  cases a with
  | mk p w =>
    simp only [inverse, mul, PauliString.productPhase_self, PauliString.product_self,
      identity, add_zero]
    congr 1
    apply Fin.ext
    simp only
    omega

@[simp] theorem mul_inverse (a : PhasedPauli n) : a.mul a.inverse = identity := by
  cases a with
  | mk p w =>
    simp only [inverse, mul, PauliString.productPhase_self, PauliString.product_self,
      identity, add_zero]
    congr 1
    apply Fin.ext
    simp only
    omega

@[simp] theorem matrix_inverse_mul (a : PhasedPauli n) :
    a.inverse.matrix * a.matrix = 1 := by rw [← matrix_mul, inverse_mul, matrix_identity]

@[simp] theorem matrix_mul_inverse (a : PhasedPauli n) :
    a.matrix * a.inverse.matrix = 1 := by rw [← matrix_mul, mul_inverse, matrix_identity]

/-- Every row is injective on vectors, including the non-Hermitian phase cases. -/
theorem matrix_injective (a : PhasedPauli n) : Function.Injective a.matrix.mulVec := by
  intro ψ φ h
  have hi := congrArg (fun v => a.inverse.matrix.mulVec v) h
  simpa only [Matrix.mulVec_mulVec, matrix_inverse_mul, Matrix.one_mulVec] using hi

/-- The binary X component: true exactly on X and Y labels. -/
def hasX (r : PhasedPauli n) (q : Fin n) : Bool :=
  match r.word q with | .x | .y => true | _ => false

/-- The binary Z component: true exactly on Y and Z labels. -/
def hasZ (r : PhasedPauli n) (q : Fin n) : Bool :=
  match r.word q with | .y | .z => true | _ => false

/-- The source's first pivot class is X or Y. -/
abbrev isXY (r : PhasedPauli n) (q : Fin n) : Bool := r.hasX q

/-- The source's second pivot class is the literal Z label. -/
def isZ (r : PhasedPauli n) (q : Fin n) : Bool := decide (r.word q = .z)

@[simp] theorem isZ_iff (r : PhasedPauli n) (q : Fin n) :
    r.isZ q = true ↔ r.word q = .z := by simp [isZ]

@[simp] theorem hasX_mul (a b : PhasedPauli n) (q : Fin n) :
    (a.mul b).hasX q = Bool.xor (a.hasX q) (b.hasX q) := by
  cases ha : a.word q <;> cases hb : b.word q <;>
    simp [hasX, mul, PauliString.product, Pauli.product, ha, hb]

@[simp] theorem hasZ_mul (a b : PhasedPauli n) (q : Fin n) :
    (a.mul b).hasZ q = Bool.xor (a.hasZ q) (b.hasZ q) := by
  cases ha : a.word q <;> cases hb : b.word q <;>
    simp [hasZ, mul, PauliString.product, Pauli.product, ha, hb]

/-- Multiplying two rows in the first pivot class clears their X component. -/
theorem isXY_mul_clear (a b : PhasedPauli n) (q : Fin n)
    (ha : a.isXY q = true) (hb : b.isXY q = true) :
    (a.mul b).isXY q = false := by
  simp only [isXY, hasX_mul, ha, hb, Bool.xor_self]

/-- Multiplying two literal Z entries clears the complete local Pauli label. -/
theorem isZ_mul_clear (a b : PhasedPauli n) (q : Fin n)
    (ha : a.isZ q = true) (hb : b.isZ q = true) : (a.mul b).word q = .i := by
  simp only [word_mul, PauliString.product, (isZ_iff a q).mp ha,
    (isZ_iff b q).mp hb, Pauli.product_self]

/-- Identity entries in both factors remain identity under a row operation. -/
theorem word_mul_identity (a b : PhasedPauli n) (q : Fin n)
    (ha : a.word q = .i) (hb : b.word q = .i) : (a.mul b).word q = .i := by
  simp [PauliString.product, ha, hb]

/-- An executable test for a scalar multiple of the identity word. -/
def isScalar (r : PhasedPauli n) : Bool := decide (r.word = PauliString.identity n)

@[simp] theorem isScalar_iff (r : PhasedPauli n) :
    r.isScalar = true ↔ r.word = PauliString.identity n := by simp [isScalar]

theorem scalar_matrix (r : PhasedPauli n) (h : r.isScalar = true) :
    r.matrix = (Complex.I ^ r.phase.val) • (1 : Operator n) := by
  simp [matrix, (isScalar_iff r).mp h]

/-- Embed a phase-aware row into the executable additive-assertion interface. -/
def toAssertion (r : PhasedPauli n) : Symbolic.Assertion n :=
  Symbolic.Assertion.term (Symbolic.Coeff.i ^ r.phase.val) r.word

@[simp] theorem denote_toAssertion (r : PhasedPauli n) :
    r.toAssertion.denote = r.matrix := by simp [toAssertion, matrix]

/-- A placed phase-zero row is the existing placed additive assertion. -/
@[simp] theorem toAssertion_atom (q : Fin n) (p : Pauli) :
    (atom q p).toAssertion = Symbolic.Assertion.atom q p := rfl

/-- Recognize one of the four exact row coefficients, without semantic complex evaluation. -/
def phaseOfCoeff (c : Symbolic.Coeff) : Option (Fin 4) :=
  if c = 1 then some 0 else
  if c = Symbolic.Coeff.i then some 1 else
  if c = -1 then some 2 else
  if c = -Symbolic.Coeff.i then some 3 else none

theorem phaseOfCoeff_sound {c : Symbolic.Coeff} {p : Fin 4}
    (h : phaseOfCoeff c = some p) :
    Complex.I ^ p.val = Symbolic.Coeff.eval c := by
  unfold phaseOfCoeff at h
  split_ifs at h with h1 hi hn hni
  · cases h
    simp [h1]
  · cases h
    simp [hi]
  · cases h
    norm_num [hn, pow_succ]
  · cases h
    norm_num [hni, pow_succ]

/-- Recover a row exactly when collection leaves one term with a quarter-turn phase. -/
def ofAssertion? (a : Symbolic.Assertion n) : Option (PhasedPauli n) :=
  match a.collectTerms with
  | [(c, w)] => (phaseOfCoeff c).map (fun p => ⟨p, w⟩)
  | _ => none

/-- Successful checked conversion preserves the complete operator denotation. -/
theorem ofAssertion?_sound {a : Symbolic.Assertion n} {r : PhasedPauli n}
    (h : ofAssertion? a = some r) : r.matrix = a.denote := by
  unfold ofAssertion? at h
  generalize hc : a.collectTerms = l at h
  cases l with
  | nil => simp at h
  | cons t ts =>
    rcases t with ⟨c, w⟩
    cases ts with
    | cons u us => simp at h
    | nil =>
      cases hp : phaseOfCoeff c with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        cases h
        have hd := Symbolic.Assertion.denote_collectTerms a
        rw [hc] at hd
        simp only [Symbolic.Assertion.denote_cons, Symbolic.Assertion.denote_nil,
          add_zero] at hd
        simpa only [matrix, phaseOfCoeff_sound hp] using hd

private theorem phaseOfCoeff_i_pow (p : Fin 4) :
    phaseOfCoeff (Symbolic.Coeff.i ^ p.val) = some p := by
  fin_cases p <;> decide +kernel

private theorem i_pow_ne_zero (p : Fin 4) :
    Symbolic.Coeff.i ^ p.val ≠ 0 := by
  fin_cases p <;> decide +kernel

/-- The checked row boundary accepts every row's exact additive representation. -/
@[simp] theorem ofAssertion?_toAssertion (r : PhasedPauli n) :
    ofAssertion? r.toAssertion = some r := by
  cases r with
  | mk p w =>
    simp [toAssertion, ofAssertion?, Symbolic.Assertion.term,
      Symbolic.Assertion.collectTerms, Symbolic.Assertion.insertTerm,
      i_pow_ne_zero p, phaseOfCoeff_i_pow p]

end PhasedPauli
end HeisenbergLogic.Stabilizer
