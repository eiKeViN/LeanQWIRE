/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.DeutschJozsa.Placement

/-! # Inductive Boolean-oracle certificates for Deutsch–Jozsa

The source's `boolean_I`, `boolean_X` and `boolean_U` constructors are represented
by a truth-table tree and exact matrix-block certificates for an actual SQIR program.
The resulting theorem connects this inductive presentation to the textbook basis contract,
which the original source lists as an open correspondence question.
-/

@[expose] public section
namespace SQIR.Examples.DeutschJozsa
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Binary truth-table decomposition; the most recently added input is the last coordinate. -/
inductive OracleTree : Nat → Type where
  | leaf (value : Bool) : OracleTree 0
  | branch {n : Nat} (low high : OracleTree n) : OracleTree (n+1)

/-- Evaluate the tree on an intrinsic register assignment. -/
def OracleTree.eval : {n : Nat} → OracleTree n → Register n → Bool
  | _, .leaf b, _ => b
  | n+1, .branch low high, x =>
      if x (Fin.last n) then high.eval (Fin.init x) else low.eval (Fin.init x)

/-- Source `count'`: true leaves are counted without enumerating bitstrings. -/
def OracleTree.count : {n : Nat} → OracleTree n → Nat
  | _, .leaf b => if b then 1 else 0
  | _, .branch low high => low.count + high.count

/-- Exact source block-diagonal contract, with the last bit selecting the suboracle. -/
def OracleBlock {n : Nat} (U : UnitaryProgram (n+2))
    (low high : UnitaryProgram (n+1)) : Prop :=
  ∀ a b, U.matrix.val a b =
    if a (Fin.last (n+1)) = b (Fin.last (n+1)) then
      (if b (Fin.last (n+1)) then high.matrix else low.matrix).val (Fin.init a) (Fin.init b)
    else 0

/-- Inductive certificates retain the source's equality side conditions on actual programs. -/
inductive InductiveOracle : {n : Nat} → UnitaryProgram (n+1) → OracleTree n → Prop where
  | zero (U : UnitaryProgram 1) (h : U.matrix = 1) : InductiveOracle U (.leaf false)
  | one (U : UnitaryProgram 1) (h : U.matrix = (Gate.x 0).matrix) :
      InductiveOracle U (.leaf true)
  | branch {n : Nat} (U : UnitaryProgram (n+2)) (low high : UnitaryProgram (n+1))
      (t₀ t₁ : OracleTree n) (h₀ : InductiveOracle low t₀) (h₁ : InductiveOracle high t₁)
      (hblock : OracleBlock U low high) : InductiveOracle U (.branch t₀ t₁)

private theorem oracleInput_last {n : Nat} (f : Register (n+1) → Bool)
    (b : Register (n+2)) : oracleInput f b (Fin.last (n+1)) = b (Fin.last (n+1)) := by
  change Fin.cons _ _ (Fin.last n).succ = _
  rfl

private theorem oracleInput_init {n : Nat} (t₀ t₁ : OracleTree n) (b : Register (n+2)) :
    Fin.init (oracleInput (OracleTree.branch t₀ t₁).eval b) =
      oracleInput (if b (Fin.last (n+1)) then t₁.eval else t₀.eval) (Fin.init b) := by
  ext q
  refine Fin.cases ?_ (fun i => ?_) q
  · simp [Fin.init, oracleInput, OracleTree.eval, Fin.tail]
    split <;> rfl
  · simp [Fin.init, oracleInput, Fin.tail, Fin.castSucc_succ]

private theorem register_eq_iff_init_last {n : Nat} (a b : Register (n+1)) :
    a = b ↔ Fin.init a = Fin.init b ∧ a (Fin.last n) = b (Fin.last n) := by
  constructor
  · intro h; subst b; simp
  · rintro ⟨hi,hl⟩
    ext q
    refine Fin.lastCases ?_ (fun i => ?_) q
    · exact hl
    · exact congrFun hi i

/-- The inductive source representation implies the complete basis-vector oracle contract. -/
theorem InductiveOracle.spec {n : Nat} {U : UnitaryProgram (n+1)} {t : OracleTree n}
    (h : InductiveOracle U t) : BooleanOracle U t.eval := by
  have he : ∀ a b, U.matrix.val a b = if a = oracleInput t.eval b then 1 else 0 := by
    induction h with
    | zero U h =>
      intro a b
      rw [h]
      have hi : oracleInput (OracleTree.leaf false).eval b = b := by
        simp [oracleInput, OracleTree.eval]
      simp [hi, Matrix.one_apply]
    | one U h =>
      intro a b
      rw [h]
      have ht : (Gate.x (0 : Fin 1)).matrix.val a b =
          if Function.update a 0 (!(a 0)) = b then 1 else 0 := by
        have hh := x_mul_apply (0 : Fin 1) (1 : Matrix (Register 1) (Register 1) ℂ) a b
        simpa only [Gate.matrix, Matrix.mul_one, Matrix.one_apply] using hh
      rw [ht]
      have hi : Function.update a 0 (!(a 0)) = b ↔
          a = oracleInput (OracleTree.leaf true).eval b := by
        simp only [oracleInput, OracleTree.eval, Bool.xor_true]
        constructor
        · intro hh
          ext q
          fin_cases q
          have hh := congrFun hh 0
          simp only [Function.update_self] at hh
          change a 0 = !(b 0)
          rw [← hh, Bool.not_not]
        · intro hh
          subst a
          ext q
          fin_cases q
          simp
      simp only [hi]
    | @branch n U low high t₀ t₁ h₀ h₁ hblock ih₀ ih₁ =>
      intro a b
      rw [hblock]
      have he := register_eq_iff_init_last a (oracleInput (OracleTree.branch t₀ t₁).eval b)
      rw [oracleInput_last, oracleInput_init] at he
      cases hb : b (Fin.last (n+1)) <;>
        cases ha : a (Fin.last (n+1)) <;>
        simp [hb, ha, ih₀, ih₁, he]
  intro b
  funext a
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] using he a b

/-- Enumerating a tree's truth table agrees with the structural source count. -/
theorem OracleTree.count_eq {n : Nat} (t : OracleTree n) : countTrue t.eval = t.count := by
  induction t with
  | leaf b => cases b <;> simp [countTrue, OracleTree.eval, OracleTree.count]
  | @branch n low high ih₀ ih₁ =>
    unfold countTrue OracleTree.eval
    let e : Register (n+1) ≃ Register n × Bool :=
      { toFun := fun x => (Fin.init x, x (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := Fin.snoc_init_self
        right_inv := by intro p; cases p; simp }
    rw [← e.symm.sum_comp]
    simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_last, Fin.init_snoc, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte]
    rw [Finset.sum_add_distrib]
    change countTrue high.eval + countTrue low.eval = _
    rw [ih₀, ih₁]
    simp [OracleTree.count, Nat.add_comm]

/-- The inductively counted version has the same exact amplitude as the source theorem. -/
theorem InductiveOracle.correct_amplitude {n : Nat} {U : UnitaryProgram (n+1)}
    {t : OracleTree n} (h : InductiveOracle U t) :
    (circuit U).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1)
      (Fin.cons true (fun _ => false)) = 1 - 2 * (t.count : ℂ) / 2 ^ n := by
  rw [native_correct_amplitude h.spec, OracleTree.count_eq]
  rfl

/-- Constant trees are accepted, with no positive-width restriction. -/
theorem InductiveOracle.constant_correct {n : Nat} {U : UnitaryProgram (n+1)}
    {t : OracleTree n} (h : InductiveOracle U t) (ht : t.count = 0 ∨ t.count = 2 ^ n) :
    zeroProbability U = 1 := by
  apply DeutschJozsa.constant_correct h.spec
  simpa only [Constant, OracleTree.count_eq] using ht

/-- Balanced trees are rejected. -/
theorem InductiveOracle.balanced_correct {n : Nat} {U : UnitaryProgram (n+1)}
    {t : OracleTree n} (h : InductiveOracle U t) (hn : 0 < n) (ht : 2 * t.count = 2 ^ n) :
    zeroProbability U = 0 := by
  apply DeutschJozsa.balanced_correct h.spec
  exact ⟨hn, by simpa only [OracleTree.count_eq] using ht⟩

end SQIR.Examples.DeutschJozsa
