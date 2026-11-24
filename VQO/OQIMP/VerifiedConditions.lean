/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Conditions

/-! # Classical correctness of the actual OQIMP condition compiler

The theorems use arbitrary history stores and pointwise classical head
agreement. Source operand reads and address resolution are explicit: the literal
compiler's address precheck rejects numeric comparison operands. Both distinct
and aliased references are covered. Quantum `isEven` is rejected by the source;
no quantum parity circuit is introduced. Raw quantum comparator arithmetic is
outside this leaf's contract.
-/

@[expose] public section
namespace VQO.OQIMP

private theorem typFactor_classical (bv : BEnv) (fc : Factor) (b : BType)
    (h : typFactor bv fc = some (.c, b)) :
    ∀ x, fc = .var x → ∃ t, FMap.find x bv = some t ∧ isQ t = false := by
  cases fc with
  | num t n => intro x hx; cases hx
  | var x =>
      intro y hy
      cases hy
      cases he : FMap.find x bv with
      | none => simp [typFactor, he] at h
      | some t =>
          cases t with
          | array a b n => simp [typFactor, he] at h
          | nor a base =>
              simp [typFactor, he] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨_, rfl, rfl⟩

/-- Exact classical inference is enough to apply the head-agreement bridge. -/
theorem parEvalCFacCheck_eq_semCFac_of_classical (smap : QVar → Nat) (bv : BEnv)
    (size : Nat) (r : CStore) (s : Store) (agreement : ClassicalAgreement bv r s)
    (fc : CFac) (b : BType) (typed : typeFactor bv fc = some (.c, b)) :
    parEvalCFacCheck smap bv size r fc = semCFac smap size s fc := by
  cases fc with
  | nor fc =>
      exact parEvalCFacCheck_nor_eq_semCFac smap bv size r s agreement fc
        (typFactor_classical bv fc b typed)
  | index x n =>
      cases he : FMap.find x bv with
      | none => simp [typeFactor, he] at typed
      | some t =>
          cases t with
          | nor a base => simp [typeFactor, he] at typed
          | array a base length =>
              simp only [typeFactor, he] at typed
              cases hi : typFactorFull bv .c .nat n with
              | none => simp [hi] at typed
              | some ti =>
                  have hti := (typFactorFull_eq_some_iff bv .c .nat n ti).mp hi
                  simp only [hi] at typed
                  obtain ⟨rfl, rfl⟩ := typed
                  apply parEvalCFacCheck_index_eq_semCFac smap bv size r s agreement x n
                  · exact typFactor_classical bv n .nat (hti.1.trans (congrArg some hti.2))
                  · exact ⟨.array .c b length, he, rfl⟩

/-- A resolved classical reference reads exactly its finite-store binding. -/
theorem parFindVarCheck_read (smap : QVar → Nat) (bv : BEnv) (size : Nat)
    (r : CStore) (fc : CFac) (key : QVar × Nat) (v : Bits)
    (address : parFindVarCheck smap bv size r fc = some (.value key))
    (read : parEvalCFacCheck smap bv size r fc = some (.value v)) :
    FMap.find key r = some v := by
  cases fc with
  | nor f =>
      cases f with
      | num b n => simp [parFindVarCheck] at address
      | var x =>
          simp only [parFindVarCheck, Option.some.injEq, Value.value.injEq] at address
          subst key
          simp only [parEvalCFacCheck, parEvalFC] at read
          cases he : FMap.find x bv with
          | none => simp [he] at read
          | some t =>
              by_cases hq : isQ t = true
              · simp [he, hq] at read
              · simpa [he, hq, Option.bind_eq_some_iff] using read
  | index x n =>
      cases hn : parEvalFC bv size r n with
      | none => simp [parFindVarCheck, hn] at address
      | some bits =>
          by_cases hb : bitsToNat bits size < smap x
          · simp [parFindVarCheck, hn, hb] at address
            subst key
            simp only [parEvalCFacCheck, hn, bind, Option.bind_some, hb, ↓reduceIte] at read
            cases he : FMap.find x bv with
            | none => simp [he] at read
            | some t =>
                by_cases hq : isQ t = true
                · simp [he, hq] at read
                · simpa [he, hq, Option.bind_eq_some_iff] using read
          · simp [parFindVarCheck, hn, hb] at address

private theorem pair_beq_eq (a b : QVar × Nat) : (a == b) = true ↔ a = b := by
  rcases a with ⟨a, ai⟩
  rcases b with ⟨b, bi⟩
  cases a <;> cases b <;> simp [BEq.beq, instBEqQVar.beq]

/-- Both comparison operators evaluate classically with no allocation or circuit.

The source-read premises concern the input interpreter, not the compiler's
output. Address premises expose the source's `qvar_eq` precheck. Arbitrary older
history entries and arbitrary values outside classical bindings are allowed. -/
theorem compileCExp_classical_compare (equal : Bool) (size : Nat)
    (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat) (bv : BEnv)
    (flag : Flag) (r : CStore) (s : Store) (stack temp sn : Nat)
    (x y : CFac) (b : BType) (vx vy : Bits) (kx ky : QVar × Nat)
    (agreement : ClassicalAgreement bv r s)
    (tx : typeFactor bv x = some (.c, b)) (ty : typeFactor bv y = some (.c, b))
    (rx : semCFac smap size s x = some (.value vx))
    (ry : semCFac smap size s y = some (.value vy))
    (ax : parFindVarCheck smap bv size r x = some (.value kx))
    (ay : parFindVarCheck smap bv size r y = some (.value ky)) :
    compileCExp size smap vmap bv flag r stack temp sn (if equal then .eq x y else .lt x y) =
      some (.value (none, sn, some (if equal then
        decide (bitsToNat vx (getSize size b) = bitsToNat vy (getSize size b))
        else decide (bitsToNat vx (getSize size b) < bitsToNat vy (getSize size b))))) := by
  have px : parEvalCFacCheck smap bv size r x = some (.value vx) := by
    rw [parEvalCFacCheck_eq_semCFac_of_classical smap bv size r s agreement x b tx, rx]
  have py : parEvalCFacCheck smap bv size r y = some (.value vy) := by
    rw [parEvalCFacCheck_eq_semCFac_of_classical smap bv size r s agreement y b ty, ry]
  have qeq : qvarEq smap bv size r x y = some (.value (kx == ky)) := by
    simp [qvarEq, ax, ay]
  by_cases hsame : (kx == ky) = true
  · have hk : kx = ky := (pair_beq_eq kx ky).mp hsame
    have hx := parFindVarCheck_read smap bv size r x kx vx ax px
    have hy := parFindVarCheck_read smap bv size r y ky vy ay py
    rw [← hk, hx] at hy
    have hv : vx = vy := Option.some.inj hy
    subst vy
    cases equal <;> simp [compileCExp, qeq, withValue, hsame]
  · cases equal <;>
      simp [compileCExp, qeq, withValue, hsame, genCltC, genCeqC, genCompareC, tx, ty, px, py]

/-- The compiler's classical comparison result is exactly the interpreter result. -/
theorem compileCExp_classical_compare_sem (equal : Bool) (size : Nat)
    (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat) (bv : BEnv)
    (flag : Flag) (r : CStore) (s : Store) (stack temp sn : Nat)
    (x y : CFac) (b : BType) (vx vy : Bits) (kx ky : QVar × Nat)
    (agreement : ClassicalAgreement bv r s)
    (tx : typeFactor bv x = some (.c, b)) (ty : typeFactor bv y = some (.c, b))
    (rx : semCFac smap size s x = some (.value vx))
    (ry : semCFac smap size s y = some (.value vy))
    (ax : parFindVarCheck smap bv size r x = some (.value kx))
    (ay : parFindVarCheck smap bv size r y = some (.value ky)) :
    compileCExp size smap vmap bv flag r stack temp sn (if equal then .eq x y else .lt x y) =
      (semCExp smap bv size s (if equal then .eq x y else .lt x y)).map
        (fun v => match v with | .error => .error | .value result => .value (none, sn, some result)) := by
  rw [compileCExp_classical_compare equal size smap vmap bv flag r s stack temp sn
    x y b vx vy kx ky agreement tx ty rx ry ax ay]
  cases equal <;> simp [semCExp, tx, rx, ry, Bool.beq_eq_decide_eq]

/-- The actual source `isEven` reads a classical natural without allocating gates. -/
theorem compileCExp_classical_isEven (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (flag : Flag) (r : CStore)
    (s : Store) (stack temp sn : Nat) (x : CFac) (v : Bits)
    (agreement : ClassicalAgreement bv r s)
    (typed : typeFactor bv x = some (.c, .nat))
    (read : semCFac smap size s x = some (.value v)) :
    compileCExp size smap vmap bv flag r stack temp sn (.isEven x) =
      some (.value (none, sn, some (decide (bitsToNat v size % 2 = 0)))) := by
  have peval : parEvalCFacCheck smap bv size r x = some (.value v) := by
    rw [parEvalCFacCheck_eq_semCFac_of_classical smap bv size r s agreement x .nat typed, read]
  simp [compileCExp, typed, peval, withValue]

theorem compileCExp_classical_isEven_sem (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (flag : Flag) (r : CStore)
    (s : Store) (stack temp sn : Nat) (x : CFac) (v : Bits)
    (agreement : ClassicalAgreement bv r s)
    (typed : typeFactor bv x = some (.c, .nat))
    (read : semCFac smap size s x = some (.value v)) :
    compileCExp size smap vmap bv flag r stack temp sn (.isEven x) =
      (semCExp smap bv size s (.isEven x)).map
        (fun v => match v with | .error => .error | .value result => .value (none, sn, some result)) := by
  rw [compileCExp_classical_isEven size smap vmap bv flag r s stack temp sn x v agreement typed read]
  simp [semCExp, typed, read, getSize, Bool.beq_eq_decide_eq]

/-- Natural parity corresponds for every outcome, including absent histories and
explicit array-bounds errors. No successful-read premise is needed. -/
theorem compileCExp_classical_isEven_all (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (flag : Flag) (r : CStore)
    (s : Store) (stack temp sn : Nat) (x : CFac)
    (agreement : ClassicalAgreement bv r s)
    (typed : typeFactor bv x = some (.c, .nat)) :
    compileCExp size smap vmap bv flag r stack temp sn (.isEven x) =
      (semCExp smap bv size s (.isEven x)).map
        (fun v => match v with | .error => .error | .value result => .value (none, sn, some result)) := by
  have bridge := parEvalCFacCheck_eq_semCFac_of_classical smap bv size r s agreement x .nat typed
  simp only [compileCExp, typed, bind, Option.bind_some]
  rw [bridge]
  cases h : semCFac smap size s x with
  | none => simp [withValue, semCExp, typed, h]
  | some v =>
      cases v <;> simp [withValue, semCExp, typed, h, getSize, Bool.beq_eq_decide_eq]

/-- The source has no quantum parity branch. -/
theorem compileCExp_quantum_isEven (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (flag : Flag) (r : CStore)
    (stack temp sn : Nat) (x : CFac) (b : BType)
    (typed : typeFactor bv x = some (.q, b)) :
    compileCExp size smap vmap bv flag r stack temp sn (.isEven x) = none := by
  simp [compileCExp, typed]

end VQO.OQIMP
