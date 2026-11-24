/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.RawClassical
public import VQO.OQIMP.Values
public import VQO.CLArith.Compare
public import VQO.OQASM.Reversible
public import VQO.RZArith.Checked

/-! # Actual classical source circuits and the verified ripple backend

Only wire labels and sequence association change in this adapter. The source
MAJ/UMA chains are related to the existing ripple circuits before their
arithmetic theorems are applied. Accepted raw elaboration connects this same
classical syntax to OQASM execution, retaining every scalar phase.
-/

@[expose] public section
namespace VQO.OQIMP.ClassicalCorrespondence
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
open VQO.OQASM
abbrev Raw := VQO.RZArith.Raw.Expr
abbrev Position := VQO.RZArith.Raw.Position
set_option backward.isDefEq.respectTransparency false

/-- Reify the classical fragment, preserving the actual source gate order. -/
def mapCircuit {m : Nat} (wire : Position → Fin m) : Raw → Reversible.Circuit m
  | .skip => .skip
  | .x p => .x (wire p)
  | .cu p e => .controlled (wire p) (mapCircuit wire e)
  | .seq a b => .seq (mapCircuit wire a) (mapCircuit wire b)
  | _ => .skip

def IsClassical : Raw → Prop
  | .skip | .x _ => True
  | .cu _ e => IsClassical e
  | .seq a b => IsClassical a ∧ IsClassical b
  | _ => False

/-- Invalid coordinates have an arbitrary fallback which accepted elaboration
never uses. No out-of-bounds source gate is accepted by this definition. -/
def wireOf {r : Nat} {sizes : Fin r → Nat} (L : Layout sizes) (fallback : Pos sizes)
    (p : Position) : Fin (width sizes) := L ((VQO.RZArith.Raw.Expr.position sizes p).getD fallback)

theorem eval_mapCircuit {k r : Nat} {sizes : Fin r → Nat} (L : Layout sizes)
    (fallback : Pos sizes) (raw : Raw) (hc : IsClassical raw) (e : Expr sizes)
    (he : raw.elaborate sizes = some e) (s : Register (width sizes))
    (phases : Pos sizes → Phase k) :
    e.eval (State.ofBits L s phases) =
      State.ofBits L ((mapCircuit (wireOf L fallback) raw).eval s) phases := by
  induction raw generalizing e s with
  | skip => cases he; rfl
  | x p =>
    cases hp : VQO.RZArith.Raw.Expr.position sizes p with
    | none => simp [VQO.RZArith.Raw.Expr.elaborate, hp] at he
    | some q =>
      simp [VQO.RZArith.Raw.Expr.elaborate, hp] at he
      subst e
      simpa [mapCircuit, wireOf, hp, Reversible.ofCircuit] using
        Reversible.eval_ofCircuit L (.x (L q)) s phases
  | cu p body ih =>
    cases hp : VQO.RZArith.Raw.Expr.position sizes p with
    | none => simp [VQO.RZArith.Raw.Expr.elaborate, hp] at he
    | some q =>
      cases hb : body.elaborate sizes with
      | none => simp [VQO.RZArith.Raw.Expr.elaborate, hp, hb] at he
      | some b =>
        simp [VQO.RZArith.Raw.Expr.elaborate, hp, hb] at he
        subst e
        simp only [Expr.eval, State.ofBits_bit, mapCircuit, Reversible.Circuit.eval,
          wireOf, hp, Option.getD_some]
        by_cases h : s (L q) = true <;> simp [h, ih hc b hb]
  | seq a b iha ihb =>
    cases ha : a.elaborate sizes with
    | none => simp [VQO.RZArith.Raw.Expr.elaborate, ha] at he
    | some a' =>
      cases hb : b.elaborate sizes with
      | none => simp [VQO.RZArith.Raw.Expr.elaborate, ha, hb] at he
      | some b' =>
        simp [VQO.RZArith.Raw.Expr.elaborate, ha, hb] at he
        subst e
        simp only [Expr.eval, mapCircuit, Reversible.Circuit.eval,
          iha hc.1 a' ha, ihb hc.2 b' hb]
  | rz | rrz | sr | srr | lshift | rshift | rev | qft | rqft => contradiction

@[simp] theorem mapCircuit_inverse {m : Nat} (wire : Position → Fin m) (raw : Raw) :
    mapCircuit wire raw.inverse = (mapCircuit wire raw).inverse := by
  induction raw <;> simp [VQO.RZArith.Raw.Expr.inverse, mapCircuit, Reversible.Circuit.inverse, *]

def sourceLayout {m : Nat} (wire : Position → Fin m) (n x y : Nat) (c : Position) :
    VQO.CLArith.AdderLayout m n :=
  ⟨wire c, fun i => wire (x,i.val), fun i => wire (y,i.val)⟩

private def pairs {m : Nat} (a b : Nat → Fin m) (n : Nat) : List (Fin m × Fin m) :=
  List.ofFn fun i : Fin n => (a i.val,b i.val)

private theorem pairs_succ {m : Nat} (a b : Nat → Fin m) (n : Nat) :
    pairs a b (n+1) = pairs a b n ++ [(a n,b n)] := by
  simpa [pairs, List.concat_eq_append] using
    (List.ofFn_succ' (fun i : Fin (n+1) => (a i.val,b i.val)))

private theorem majorities_append {m : Nat} (c : Fin m) (ps qs : List (Fin m × Fin m))
    (s : Register m) :
    (Ripple.majorities c (ps ++ qs)).eval s =
      (Ripple.majorities (Ripple.lastCarry c ps) qs).eval ((Ripple.majorities c ps).eval s) := by
  induction ps generalizing c s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simpa [Ripple.majorities, Ripple.lastCarry, Reversible.Circuit.eval] using
      ih a ((Ripple.maj c b a).eval s)

private theorem lastCarry_append {m : Nat} (c : Fin m) (ps qs : List (Fin m × Fin m)) :
    Ripple.lastCarry c (ps ++ qs) = Ripple.lastCarry (Ripple.lastCarry c ps) qs := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => exact ih p.1

private theorem lastCarry_pairs {m : Nat} (a b : Nat → Fin m) (c : Fin m) (n : Nat) :
    Ripple.lastCarry c (pairs a b (n+1)) = a n := by
  rw [pairs_succ, lastCarry_append]
  rfl

private def umas {m : Nat} (c : Fin m) : List (Fin m × Fin m) → Reversible.Circuit m
  | [] => .skip
  | (a,b) :: ps => .seq (umas a ps) (Ripple.uma c b a)

private theorem umas_append {m : Nat} (c : Fin m) (ps qs : List (Fin m × Fin m))
    (s : Register m) :
    (umas c (ps ++ qs)).eval s =
      (umas c ps).eval ((umas (Ripple.lastCarry c ps) qs).eval s) := by
  induction ps generalizing c s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [List.cons_append, umas, Reversible.Circuit.eval, Ripple.lastCarry]
    rw [ih]

private theorem umas_majorities {m : Nat} (c : Fin m) (ps : List (Fin m × Fin m))
    (s : Register m) :
    (umas c ps).eval ((Ripple.majorities c ps).eval s) = (Ripple.adder c ps).eval s := by
  induction ps generalizing c s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [umas, Ripple.majorities, Ripple.adder, Reversible.Circuit.eval]
    rw [ih]

private theorem maj_eval {m : Nat} (wire : Position → Fin m) (a b c : Position)
    (s : Register m) :
    (mapCircuit wire (Classical.maj a b c)).eval s =
      (Ripple.maj (wire a) (wire b) (wire c)).eval s := by
  rfl

private theorem uma_eval {m : Nat} (wire : Position → Fin m) (a b c : Position)
    (s : Register m) :
    (mapCircuit wire (Classical.uma a b c)).eval s =
      (Ripple.uma (wire a) (wire b) (wire c)).eval s := by
  rfl

private theorem majSeq_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (s : Register m) :
    (mapCircuit wire (Classical.majSeq' n x y c 0)).eval s =
      (Ripple.majorities (wire c) (pairs (fun i => wire (x,i)) (fun i => wire (y,i)) (n+1))).eval s := by
  induction n with
  | zero =>
    simp only [Classical.majSeq', Nat.zero_add, maj_eval, pairs_succ]
    rfl
  | succ n ih =>
    simp only [Classical.majSeq', mapCircuit, Reversible.Circuit.eval]
    rw [ih]
    conv_rhs => rw [pairs_succ]
    rw [majorities_append, lastCarry_pairs]
    simp only [Ripple.majorities, Reversible.Circuit.eval]
    simpa using maj_eval wire (x,n) (y,n+1) (x,n+1)
      ((Ripple.majorities (wire c) (pairs (fun i => wire (x,i)) (fun i => wire (y,i)) (n+1))).eval s)

private theorem umaSeq_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (s : Register m) :
    (mapCircuit wire (Classical.umaSeq' n x y c 0)).eval s =
      (umas (wire c) (pairs (fun i => wire (x,i)) (fun i => wire (y,i)) (n+1))).eval s := by
  induction n generalizing s with
  | zero =>
    simp only [Classical.umaSeq', Nat.zero_add, uma_eval, pairs_succ]
    rfl
  | succ n ih =>
    simp only [Classical.umaSeq', mapCircuit, Reversible.Circuit.eval]
    rw [ih]
    conv_rhs => rw [pairs_succ]
    rw [umas_append, lastCarry_pairs]
    simp only [umas, Reversible.Circuit.eval]
    rw [uma_eval]

/-- Actual source MAJ/UMA chains implement the existing verified ripple adder. -/
theorem adder01_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (hn : 0 < n) (s : Register m) :
    (mapCircuit wire (Classical.adder01 n x y c)).eval s =
      (VQO.CLArith.adder01 (sourceLayout wire n x y c)).eval s := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [Classical.adder01, Classical.adderI, Nat.add_sub_cancel,
      mapCircuit, Reversible.Circuit.eval]
    rw [majSeq_eval, umaSeq_eval, umas_majorities]
    rfl

/-- Universal arithmetic of the actual raw source adder, with carry restored. -/
theorem adder01_value {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (hn : 0 < n) (hv : (sourceLayout wire n x y c).Valid)
    (s : Register m) :
    VQO.CLArith.read (sourceLayout wire n x y c).target
      ((mapCircuit wire (Classical.adder01 n x y c)).eval s) =
      (VQO.CLArith.read (sourceLayout wire n x y c).addend s +
       VQO.CLArith.read (sourceLayout wire n x y c).target s + (s (wire c)).toNat) % 2^n := by
  rw [adder01_eval wire n x y c hn]
  exact VQO.CLArith.adder01_value _ hv s


private theorem majorities_inverse_append {m : Nat} (c : Fin m)
    (ps qs : List (Fin m × Fin m)) (s : Register m) :
    (Ripple.majorities c (ps ++ qs)).inverse.eval s =
      (Ripple.majorities c ps).inverse.eval
        ((Ripple.majorities (Ripple.lastCarry c ps) qs).inverse.eval s) := by
  induction ps generalizing c s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [List.cons_append, Ripple.majorities, Ripple.lastCarry,
      Reversible.Circuit.inverse, Reversible.Circuit.eval]
    rw [ih]

private theorem maj_inverse_eval {m : Nat} (wire : Position → Fin m) (a b c : Position)
    (s : Register m) :
    (mapCircuit wire (Classical.maj a b c)).inverse.eval s =
      (Ripple.maj (wire a) (wire b) (wire c)).inverse.eval s := by rfl

private theorem majSeq_inverse_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (s : Register m) :
    (mapCircuit wire (Classical.majSeq' n x y c 0)).inverse.eval s =
      (Ripple.majorities (wire c) (pairs (fun i => wire (x,i)) (fun i => wire (y,i)) (n+1))).inverse.eval s := by
  induction n generalizing s with
  | zero =>
    simp only [Classical.majSeq', Nat.zero_add, maj_inverse_eval, pairs_succ]
    rfl
  | succ n ih =>
    simp only [Classical.majSeq', mapCircuit, Reversible.Circuit.inverse,
      Reversible.Circuit.eval]
    rw [ih]
    conv_rhs => rw [pairs_succ]
    rw [majorities_inverse_append, lastCarry_pairs]
    simp only [Ripple.majorities, Reversible.Circuit.inverse, Reversible.Circuit.eval]
    rw [maj_inverse_eval]

private theorem flips_append {m : Nat} (ps qs : List (Fin m)) (s : Register m) :
    (WordOps.flips (ps ++ qs)).eval s = (WordOps.flips qs).eval ((WordOps.flips ps).eval s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simpa [WordOps.flips, Reversible.Circuit.eval] using ih ((Reversible.Circuit.x p).eval s)

private theorem flips_inverse_append {m : Nat} (ps qs : List (Fin m)) (s : Register m) :
    (WordOps.flips (ps ++ qs)).inverse.eval s =
      (WordOps.flips ps).inverse.eval ((WordOps.flips qs).inverse.eval s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, WordOps.flips, Reversible.Circuit.inverse,
      Reversible.Circuit.eval]
    rw [ih]

private theorem word_succ {m : Nat} (a : Nat → Fin m) (n : Nat) :
    (List.ofFn fun i : Fin (n+1) => a i.val) =
      (List.ofFn fun i : Fin n => a i.val) ++ [a n] := by
  simpa [List.concat_eq_append] using (List.ofFn_succ' (fun i : Fin (n+1) => a i.val))

private theorem negator_eval {m : Nat} (wire : Position → Fin m) (n x : Nat)
    (s : Register m) :
    (mapCircuit wire (VQO.RZArith.Raw.negator0 n x)).eval s =
      (WordOps.flips (List.ofFn fun i : Fin n => wire (x,i.val))).eval s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [VQO.RZArith.Raw.negator0, mapCircuit, Reversible.Circuit.eval]
    rw [ih]
    conv_rhs => rw [word_succ (fun i => wire (x,i)) n]
    rw [flips_append]
    rfl

private theorem negator_inverse_eval {m : Nat} (wire : Position → Fin m) (n x : Nat)
    (s : Register m) :
    (mapCircuit wire (VQO.RZArith.Raw.negator0 n x)).inverse.eval s =
      (WordOps.flips (List.ofFn fun i : Fin n => wire (x,i.val))).inverse.eval s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [VQO.RZArith.Raw.negator0, mapCircuit, Reversible.Circuit.inverse,
      Reversible.Circuit.eval]
    rw [ih]
    conv_rhs => rw [word_succ (fun i => wire (x,i)) n]
    rw [flips_inverse_append]
    rfl

private theorem pre_eval {m : Nat} (wire : Position → Fin m) (n x : Nat)
    (c : Position) (s : Register m) :
    (mapCircuit wire (.seq (.x c) (VQO.RZArith.Raw.negator0 n x))).eval s =
      (Compare.negations (wire c) (List.ofFn fun i : Fin n => wire (x,i.val))).eval s := by
  exact negator_eval wire n x ((Reversible.Circuit.x (wire c)).eval s)

private theorem pre_inverse_eval {m : Nat} (wire : Position → Fin m) (n x : Nat)
    (c : Position) (s : Register m) :
    (mapCircuit wire (.seq (.x c) (VQO.RZArith.Raw.negator0 n x))).inverse.eval s =
      (Compare.negations (wire c) (List.ofFn fun i : Fin n => wire (x,i.val))).inverse.eval s := by
  change (Reversible.Circuit.x (wire c)).eval _ = (Reversible.Circuit.x (wire c)).eval _
  rw [negator_inverse_eval]

/-- Source subtractor and existing two's-complement subtraction have identical
Boolean action on all wires, not merely the same target integer. -/
theorem subtractor01_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (hn : 0 < n) (s : Register m) :
    (mapCircuit wire (Classical.subtractor01 n x y c)).eval s =
      (VQO.CLArith.subtractor01 (sourceLayout wire n x y c)).eval s := by
  change (mapCircuit wire (VQO.RZArith.Raw.Expr.seq (.x c) (VQO.RZArith.Raw.negator0 n x)).inverse).eval
    ((mapCircuit wire (Classical.adder01 n x y c)).eval
      ((mapCircuit wire (.seq (.x c) (VQO.RZArith.Raw.negator0 n x))).eval s)) = _
  rw [mapCircuit_inverse, pre_inverse_eval, adder01_eval wire n x y c hn, pre_eval]
  simp [VQO.CLArith.subtractor01, Compare.subtractor, sourceLayout,
    VQO.CLArith.AdderLayout.pairs_fst, VQO.CLArith.adder01, Reversible.Circuit.eval]

private theorem highbit_eval {m : Nat} (wire : Position → Fin m) (n x : Nat)
    (d : Position) (hd : wire (x,n-1) ≠ wire d) (s : Register m) :
    (mapCircuit wire (Classical.highbit n x d)).eval s =
      (Reversible.Circuit.seq (Reversible.Circuit.cnot (wire (x,n-1)) (wire d)) (.x (wire d))).eval s := by
  funext q
  by_cases hq : q = wire (x,n-1) <;> by_cases hq' : q = wire d
  all_goals cases ha : s (wire (x,n-1)) <;> cases hb : s (wire d) <;>
    simp_all [Classical.highbit, VQO.RZArith.Raw.sequence, VQO.RZArith.Raw.cnot,
      mapCircuit, Reversible.Circuit.eval, Reversible.Circuit.cnot, Function.update_apply]

private theorem sourceLayout_pairs {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) :
    (sourceLayout wire n x y c).pairs = pairs (fun i => wire (x,i)) (fun i => wire (y,i)) n := rfl

private theorem lastCarry_ne_flag {m : Nat} (c flag : Fin m)
    (ps : List (Fin m × Fin m)) (h : (flag :: c :: Ripple.wires ps).Nodup) :
    Ripple.lastCarry c ps ≠ flag := by
  induction ps generalizing c with
  | nil =>
    intro he
    exact (List.nodup_cons.mp h).1 (by simpa [Ripple.lastCarry] using he.symm)
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    apply ih a
    exact h.sublist (by simp [Ripple.wires])

private theorem highb01_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c d : Position) (hn : 0 < n)
    (hv : VQO.CLArith.ComparatorValid (sourceLayout wire n x y c) (wire d))
    (s : Register m) :
    (mapCircuit wire (Classical.highb01 n x y c d)).eval s =
      (Reversible.Circuit.seq (Ripple.carryOracle (wire c) (wire d)
        (sourceLayout wire n x y c).pairs) (.x (wire d))).eval s := by
  let ps := (sourceLayout wire n x y c).pairs
  have hlast : Ripple.lastCarry (wire c) ps = wire (x,n-1) := by
    cases n with
    | zero => omega
    | succ n => simpa [ps, sourceLayout_pairs] using
        lastCarry_pairs (fun i => wire (x,i)) (fun i => wire (y,i)) (wire c) n
  have hd : wire (x,n-1) ≠ wire d := by
    rw [← hlast]
    exact lastCarry_ne_flag _ _ ps hv
  have hf : wire d ∉ (Ripple.majorities (wire c) ps).inverse.support := by
    rw [Reversible.Circuit.support_inverse]
    apply Ripple.majorities_fresh
    · exact fun he => (List.nodup_cons.mp hv).1 (by simp [sourceLayout, he])
    · exact fun he => (List.nodup_cons.mp hv).1 (List.mem_cons_of_mem _ he)
  simp only [Classical.highb01, VQO.RZArith.Raw.sequence, List.foldl_cons, List.foldl_nil,
    mapCircuit, Reversible.Circuit.eval, mapCircuit_inverse]
  rw [highbit_eval wire n x d hd]
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [majSeq_eval, majSeq_inverse_eval]
    change (Ripple.majorities (wire c) ps).inverse.eval
      ((Reversible.Circuit.x (wire d)).eval
        ((Reversible.Circuit.cnot (wire (x,n+1-1)) (wire d)).eval
          ((Ripple.majorities (wire c) ps).eval s))) = _
    simp only [Reversible.Circuit.eval]
    rw [Reversible.Circuit.eval_update_fresh _ _ _ _ hf]
    change _ = (Reversible.Circuit.x (wire d)).eval
      ((Ripple.carryOracle (wire c) (wire d) ps).eval s)
    simp only [Ripple.carryOracle, Reversible.Circuit.eval, hlast,
      Reversible.Circuit.eval_fresh _ _ _ hf]

/-- Actual source comparator: dirty-flag XOR of strict greater, with both words
and scratch restored. The proof reuses the existing universal comparator. -/
theorem comparator01_eval {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c d : Position) (hn : 0 < n)
    (hv : VQO.CLArith.ComparatorValid (sourceLayout wire n x y c) (wire d))
    (s : Register m) (hc : s (wire c) = false) :
    (mapCircuit wire (Classical.comparator01 n x y c d)).eval s =
      Function.update s (wire d) (s (wire d) ^^
        decide (VQO.CLArith.read (sourceLayout wire n x y c).addend s >
          VQO.CLArith.read (sourceLayout wire n x y c).target s)) := by
  let p := Compare.negations (wire c) (List.ofFn fun i : Fin n => wire (x,i.val))
  have hf : wire d ∉ p.inverse.support := by
    simp only [Reversible.Circuit.support_inverse, p, Compare.support_negations,
      Finset.mem_insert, List.mem_toFinset, not_or]
    constructor
    · exact fun he => (List.nodup_cons.mp hv).1 (by simp [sourceLayout, he])
    · intro he
      exact (List.nodup_cons.mp hv).1 (List.mem_cons_of_mem _
        ((WordOps.fst_sublist_wires (sourceLayout wire n x y c).pairs).subset
          (by simpa [sourceLayout, VQO.CLArith.AdderLayout.pairs_fst] using he)))
  change (mapCircuit wire (VQO.RZArith.Raw.Expr.seq (.x c) (VQO.RZArith.Raw.negator0 n x)).inverse).eval
    ((mapCircuit wire (Classical.highb01 n x y c d)).eval
      ((mapCircuit wire (.seq (.x c) (VQO.RZArith.Raw.negator0 n x))).eval s)) = _
  rw [mapCircuit_inverse, pre_inverse_eval, highb01_eval wire n x y c d hn hv, pre_eval]
  change p.inverse.eval ((Reversible.Circuit.x (wire d)).eval
      ((Ripple.carryOracle (wire c) (wire d) (sourceLayout wire n x y c).pairs).eval (p.eval s))) = _
  simp only [Reversible.Circuit.eval]
  rw [Reversible.Circuit.eval_update_fresh _ _ _ _ hf]
  have he := VQO.CLArith.comparator01_eval (sourceLayout wire n x y c) (wire d) hv s hc
  change Function.update _ _ _ = _ at he
  have hb : (Compare.comparator (sourceLayout wire n x y c).carry (wire d)
      (sourceLayout wire n x y c).pairs).eval s =
      p.inverse.eval ((Ripple.carryOracle (wire c) (wire d)
        (sourceLayout wire n x y c).pairs).eval (p.eval s)) := by
    simp [Compare.comparator, p, sourceLayout, VQO.CLArith.AdderLayout.pairs_fst,
      Reversible.Circuit.eval]
  rw [hb, Reversible.Circuit.eval_fresh _ _ _ hf] at he
  exact he


/-- The literal initializer changes no coordinate outside its finite word. -/
theorem initV_frame {m : Nat} (wire : Position → Fin m) (n x : Nat) (bits : Bits)
    (s : Register m) (q : Fin m) (hq : ∀ i, i < n → q ≠ wire (x,i)) :
    (mapCircuit wire (Classical.initV n x bits)).eval s q = s q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hqn := hq n (by omega)
    have hp := ih (fun i hi => hq i (by omega))
    cases hb : bits n <;>
      simp [Classical.initV, hb, mapCircuit, Reversible.Circuit.eval,
        Function.update_of_ne hqn, hp]

/-- Actual XOR initialization, allowing arbitrary dirty input bits. -/
theorem initV_word {m : Nat} (wire : Position → Fin m) (n x : Nat) (bits : Bits)
    (hi : ∀ i j, i < n → j < n → wire (x,i) = wire (x,j) → i = j)
    (s : Register m) (i : Nat) (hin : i < n) :
    (mapCircuit wire (Classical.initV n x bits)).eval s (wire (x,i)) =
      (s (wire (x,i)) ^^ bits i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      have hf : ∀ j, j < n → wire (x,n) ≠ wire (x,j) := by
        intro j hj eq
        have := hi n j (by omega) (by omega) eq
        omega
      have hp := initV_frame wire n x bits s (wire (x,n)) hf
      cases hb : bits n <;>
        simp [Classical.initV, hb, mapCircuit, Reversible.Circuit.eval, hp]
    · have hlt : i < n := by omega
      have hne : wire (x,i) ≠ wire (x,n) := by
        intro eq
        exact he (hi i n hin (by omega) eq)
      have hp := ih (fun i j h₁ h₂ eq => hi i j (by omega) (by omega) eq) i hlt
      cases hb : bits n <;>
        simp [Classical.initV, hb, mapCircuit, Reversible.Circuit.eval,
          Function.update_of_ne hne, hp]

private theorem bitsToNat_sum (bits : Bits) (n : Nat) :
    bitsToNat bits n = ∑ i : Fin n, if bits i.val then 2^i.val else 0 := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    cases bits n <;> simp

/-- Bridge the OQIMP finite bit-function interpretation to the existing word reader. -/
theorem read_sourceWord {m : Nat} (wire : Position → Fin m) (n x : Nat) (s : Register m) :
    VQO.CLArith.read (fun i : Fin n => wire (x,i.val)) s =
      bitsToNat (fun i => s (wire (x,i))) n := by
  rw [VQO.CLArith.read, Register.toBitVecLE_toNat,
    SQIR.Examples.QFT.reverseValue_sum, bitsToNat_sum]
  rfl

/-- A clean actual source initializer loads precisely its bounded bit function. -/
theorem initV_read {m : Nat} (wire : Position → Fin m) (n x : Nat) (bits : Bits)
    (hi : ∀ i j, i < n → j < n → wire (x,i) = wire (x,j) → i = j)
    (s : Register m) (hs : ∀ i, i < n → s (wire (x,i)) = false) :
    VQO.CLArith.read (fun i : Fin n => wire (x,i.val))
      ((mapCircuit wire (Classical.initV n x bits)).eval s) = bitsToNat bits n := by
  rw [read_sourceWord, bitsToNat_sum, bitsToNat_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [initV_word wire n x bits hi s i.val i.isLt, hs i.val i.isLt]
  simp

/-- Numerical subtraction for the actual source recipe; all arithmetic facts
come from the already verified bounded comparator/subtractor backend. -/
theorem subtractor01_value {m : Nat} (wire : Position → Fin m) (n x y : Nat)
    (c : Position) (hn : 0 < n) (hv : (sourceLayout wire n x y c).Valid)
    (s : Register m) (hc : s (wire c) = false) :
    VQO.CLArith.read (sourceLayout wire n x y c).target
      ((mapCircuit wire (Classical.subtractor01 n x y c)).eval s) =
      (VQO.CLArith.read (sourceLayout wire n x y c).target s + 2^n -
       VQO.CLArith.read (sourceLayout wire n x y c).addend s) % 2^n := by
  rw [subtractor01_eval wire n x y c hn]
  exact VQO.CLArith.subtractor01_value _ hv s hc


/-- XOR initialization restores every dirty bit when applied twice. -/
theorem initV_self_inverse {m : Nat} (wire : Position → Fin m) (n x : Nat) (bits : Bits)
    (hi : ∀ i j, i < n → j < n → wire (x,i) = wire (x,j) → i = j)
    (s : Register m) :
    (mapCircuit wire (Classical.initV n x bits)).eval
      ((mapCircuit wire (Classical.initV n x bits)).eval s) = s := by
  funext q
  by_cases hq : ∃ i, i < n ∧ q = wire (x,i)
  · obtain ⟨i, hin, rfl⟩ := hq
    rw [initV_word wire n x bits hi _ i hin, initV_word wire n x bits hi s i hin]
    cases bits i <;> cases s (wire (x,i)) <;> rfl
  · have hf : ∀ i, i < n → q ≠ wire (x,i) := by aesop
    rw [initV_frame wire n x bits _ q hf, initV_frame wire n x bits s q hf]

theorem initV_valid {m : Nat} (wire : Position → Fin m) (n x : Nat) (bits : Bits) :
    (mapCircuit wire (Classical.initV n x bits)).Valid := by
  induction n with
  | zero => trivial
  | succ n ih =>
    cases hb : bits n <;> simp [Classical.initV, hb, mapCircuit, Reversible.Circuit.Valid, ih]

theorem initV_inverse_eval {m : Nat} (wire : Position → Fin m) (n x : Nat) (bits : Bits)
    (hi : ∀ i j, i < n → j < n → wire (x,i) = wire (x,j) → i = j)
    (s : Register m) :
    (mapCircuit wire (Classical.initV n x bits)).inverse.eval s =
      (mapCircuit wire (Classical.initV n x bits)).eval s := by
  calc
    _ = (mapCircuit wire (Classical.initV n x bits)).inverse.eval
        ((mapCircuit wire (Classical.initV n x bits)).eval
          ((mapCircuit wire (Classical.initV n x bits)).eval s)) :=
      congrArg _ (initV_self_inverse wire n x bits hi s).symm
    _ = _ := Reversible.Circuit.eval_inverse _ (initV_valid wire n x bits) _

theorem initV_isClassical (n x : Nat) (bits : Bits) : IsClassical (Classical.initV n x bits) := by
  induction n with
  | zero => trivial
  | succ n ih => cases hb : bits n <;> simp [Classical.initV, hb, IsClassical, ih]

private theorem majSeq_isClassical (n x y : Nat) (c : Position) (i : Nat) :
    IsClassical (Classical.majSeq' n x y c i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih, ?_⟩
    simp [Classical.maj, Classical.ccx, VQO.RZArith.Raw.sequence, VQO.RZArith.Raw.cnot, IsClassical]

private theorem umaSeq_isClassical (n x y : Nat) (c : Position) (i : Nat) :
    IsClassical (Classical.umaSeq' n x y c i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih⟩
    simp [Classical.uma, Classical.ccx, VQO.RZArith.Raw.sequence, VQO.RZArith.Raw.cnot, IsClassical]

theorem adder01_isClassical (n x y : Nat) (c : Position) :
    IsClassical (Classical.adder01 n x y c) :=
  ⟨majSeq_isClassical _ _ _ _ _, umaSeq_isClassical _ _ _ _ _⟩

private theorem inverse_isClassical (raw : Raw) (hc : IsClassical raw) :
    IsClassical raw.inverse := by
  induction raw <;> simp_all [IsClassical, VQO.RZArith.Raw.Expr.inverse]

private theorem negator_isClassical (n x : Nat) :
    IsClassical (VQO.RZArith.Raw.negator0 n x) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,trivial⟩

theorem subtractor01_isClassical (n x y : Nat) (c : Position) :
    IsClassical (Classical.subtractor01 n x y c) := by
  let pre : Raw := .seq (.x c) (VQO.RZArith.Raw.negator0 n x)
  have hp : IsClassical pre := ⟨trivial, negator_isClassical n x⟩
  exact ⟨⟨hp, adder01_isClassical n x y c⟩, inverse_isClassical pre hp⟩

end VQO.OQIMP.ClassicalCorrespondence
