/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Conditions
public import VQO.OQIMP.ClassicalCorrespondence
public import VQO.CLArith.Compare
public import VQO.RZArith.Checked
public import VQO.OQASM.Reversible

/-! # Quantum comparison branches of the source condition compiler

The raw source selectors are related to the actual classical comparator circuit.
The output flag may be dirty: comparison XORs its predicate into that bit. The
incoming carry must be zero and is restored, as are both words and all other
physical wires. Native conclusions concern the actual checked OQASM compiler.
-/

@[expose] public section
namespace VQO.OQIMP
open SQIR SQIR.Shor SQIR.Shor.Arithmetic

/-- The actual all-quantum source `<` branch, with its lookup premises explicit. -/
theorem compileCExp_lt_quantum (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (stack temp sn : Nat) (x y : CFac) (b : BType) (vx vy : QVar × Nat)
    (hx : typeFactor bv x = some (.q, b)) (hy : typeFactor bv y = some (.q, b))
    (he : qvarEq smap bv size r x y = some (.value false))
    (hpx : parFindVarCheck smap bv size r x = some (.value vx))
    (hpy : parFindVarCheck smap bv size r y = some (.value vy)) :
    compileCExp size smap vmap bv f r stack temp sn (.lt x y) =
      some (.value (some (cltCircuitTwo size f b vmap vx vy stack sn), sn+1, none)) := by
  simp [compileCExp, genCltC, genCompareC, withValue, hx, hy, he, hpx, hpy]

/-- The actual all-quantum source equality branch. -/
theorem compileCExp_eq_quantum (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (stack temp sn : Nat) (x y : CFac) (b : BType) (vx vy : QVar × Nat)
    (hx : typeFactor bv x = some (.q, b)) (hy : typeFactor bv y = some (.q, b))
    (he : qvarEq smap bv size r x y = some (.value false))
    (hpx : parFindVarCheck smap bv size r x = some (.value vx))
    (hpy : parFindVarCheck smap bv size r y = some (.value vy)) :
    compileCExp size smap vmap bv f r stack temp sn (.eq x y) =
      some (.value (some (ceqCircuitTwo size f b vmap vx vy stack sn), sn+1, none)) := by
  simp [compileCExp, genCeqC, genCompareC, withValue, hx, hy, he, hpx, hpy]

namespace QuantumConditions
open ClassicalCorrespondence

/-- Freshness supplied by the source comparator's full no-alias premise. -/
theorem comparator_flag_fresh {m n : Nat} (layout : CLArith.AdderLayout m n)
    (flag : Fin m) (h : CLArith.ComparatorValid layout flag) : layout.Fresh flag := by
  have hnot := (List.nodup_cons.mp h).1
  refine ⟨?_, ?_, ?_⟩
  · intro he; apply hnot; exact List.mem_cons.mpr (.inl he)
  · intro i he
    apply hnot
    apply List.mem_cons.mpr; right
    apply (WordOps.fst_sublist_wires layout.pairs).subset
    rw [layout.pairs_fst]
    exact List.mem_ofFn.mpr ⟨i, he.symm⟩
  · intro i he
    apply hnot
    apply List.mem_cons.mpr; right
    apply (WordOps.snd_sublist_wires layout.pairs).subset
    rw [layout.pairs_snd]
    exact List.mem_ofFn.mpr ⟨i, he.symm⟩

/-- Updating a disjoint output flag leaves the complete numerical input word intact. -/
theorem read_update {m n : Nat} (word : Fin n → Fin m) (s : Register m)
    (flag : Fin m) (b : Bool) (h : ∀ i, word i ≠ flag) :
    CLArith.read word (Function.update s flag b) = CLArith.read word s := by
  unfold CLArith.read
  congr 1
  congr 1
  funext i
  exact Function.update_of_ne (h i) b s

/-- The two strict comparisons, followed by X, are equality even for a dirty flag. -/
theorem equalityFlag (flag : Bool) (a b : Nat) :
    ((flag ^^ decide (a > b) ^^ decide (b > a)) ^^ true) = (flag ^^ decide (a = b)) := by
  by_cases hab : a = b
  · subst b; cases flag <;> simp
  · rcases lt_or_gt_of_ne hab with h | h
    · have hn : ¬a > b := by omega
      cases flag <;> simp [h, hn, hab]
    · have hn : ¬b > a := by omega
      cases flag <;> simp [h, hn, hab]

@[simp] theorem isClassical_inverse (raw : RawExpr) :
    IsClassical raw.inverse ↔ IsClassical raw := by
  induction raw <;> simp [RZArith.Raw.Expr.inverse, IsClassical, *, and_comm]

@[simp] theorem negator0_isClassical (n x : Nat) : IsClassical (RZArith.Raw.negator0 n x) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

@[simp] theorem maj_isClassical (a b c : RZArith.Raw.Position) :
    IsClassical (Classical.maj a b c) := by
  trivial

@[simp] theorem majSeq_isClassical (n x y : Nat) (c : RZArith.Raw.Position) (i : Nat) :
    IsClassical (Classical.majSeq' n x y c i) := by
  induction n with
  | zero => exact maj_isClassical _ _ _
  | succ n ih => exact ⟨ih, maj_isClassical _ _ _⟩

@[simp] theorem comparator01_isClassical (n x y : Nat) (c d : RZArith.Raw.Position) :
    IsClassical (Classical.comparator01 n x y c d) := by
  simp [Classical.comparator01, Classical.highb01, Classical.highbit,
    RZArith.Raw.sequence, RZArith.Raw.cnot, IsClassical]

@[simp] theorem cltCircuitTwo_isClassical (size : Nat) (f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x y : QVar × Nat) (stack sn : Nat) :
    IsClassical (cltCircuitTwo size f b vmap x y stack sn) :=
  comparator01_isClassical _ _ _ _ _

@[simp] theorem ceqCircuitTwo_isClassical (size : Nat) (f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x y : QVar × Nat) (stack sn : Nat) :
    IsClassical (ceqCircuitTwo size f b vmap x y stack sn) := by
  simp [ceqCircuitTwo, RZArith.Raw.sequence, IsClassical]

/-- Accepted elaboration of the classical fragment has no precision requirement
and no virtual layout permutation. -/
theorem classical_elaboration_structure {k r : Nat} {sizes : Fin r → Nat}
    (raw : RawExpr) (hc : IsClassical raw) (e : OQASM.Expr sizes)
    (he : raw.elaborate sizes = some e) : e.Precise k ∧ e.Neutral := by
  induction raw generalizing e with
  | skip => cases he; exact ⟨trivial, rfl⟩
  | x p =>
    cases hp : RZArith.Raw.Expr.position sizes p with
    | none => simp [RZArith.Raw.Expr.elaborate, hp] at he
    | some q =>
      simp [RZArith.Raw.Expr.elaborate, hp] at he
      subst e
      exact ⟨trivial, rfl⟩
  | cu p body ih =>
    cases hp : RZArith.Raw.Expr.position sizes p with
    | none => simp [RZArith.Raw.Expr.elaborate, hp] at he
    | some q =>
      cases hb : body.elaborate sizes with
      | none => simp [RZArith.Raw.Expr.elaborate, hp, hb] at he
      | some b =>
        simp [RZArith.Raw.Expr.elaborate, hp, hb] at he
        subst e
        exact ⟨(ih hc b hb).1, rfl⟩
  | seq a b iha ihb =>
    cases ha : a.elaborate sizes with
    | none => simp [RZArith.Raw.Expr.elaborate, ha] at he
    | some a' =>
      cases hb : b.elaborate sizes with
      | none => simp [RZArith.Raw.Expr.elaborate, ha, hb] at he
      | some b' =>
        simp [RZArith.Raw.Expr.elaborate, ha, hb] at he
        subst e
        obtain ⟨hpa, hna⟩ := iha hc.1 a' ha
        obtain ⟨hpb, hnb⟩ := ihb hc.2 b' hb
        refine ⟨⟨hpa, hpb⟩, ?_⟩
        unfold OQASM.Expr.Neutral at hna hnb ⊢
        simpa only [OQASM.Expr.positionPerm, hna, hnb] using
          (show (Equiv.refl (OQASM.Pos sizes)).trans (Equiv.refl _) = Equiv.refl _ from rfl)
  | rz | rrz | sr | srr | lshift | rshift | rev | qft | rqft => contradiction

/-- Actual checked OQASM lowering of an actual classical source AST, on arbitrary
phase-decorated computational states. -/
theorem checkedClassicalNative {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (raw : RawExpr) (hclass : IsClassical raw)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor) raw)
    (s : Register (OQASM.width sizes)) (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        ((mapCircuit (wireOf L fallback) raw).eval s) phases) := by
  obtain ⟨hp, hn⟩ := classical_elaboration_structure (k := k) raw hclass
    certificate.expr certificate.elaborated
  have henv : OQASM.ModeEnv.WellFormed (fun _ : Fin r => OQASM.Mode.nor) k sizes := by
    intro reg b h; cases h
  have h := certificate.compile_sound hp henv (OQASM.State.ofBits L s phases)
    (OQASM.State.ofBits_invariant L s phases) L
  have hl : (certificate.compile L).layoutOut = L := by
    rw [OQASM.Compiler.compile_layout L certificate.expr _ (certificate.compile_eq L), hn]
    rfl
  simpa only [hl, eval_mapCircuit L fallback raw hclass certificate.expr certificate.elaborated]
    using h

/-- The source quantum `<` selector toggles exactly `x < y`; both backend
flags select the same actual classical comparison circuit. -/
theorem cltCircuitTwo_mapped_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (hv : CLArith.ComparatorValid
      (sourceLayout wire (getSize size b) (vmap y) (vmap x) (stack,sn+1)) (wire (stack,sn)))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false) :
    (mapCircuit wire (cltCircuitTwo size f b vmap x y stack sn)).eval s =
      Function.update s (wire (stack,sn)) (s (wire (stack,sn)) ^^
        decide (CLArith.read (fun i : Fin (getSize size b) => wire (vmap x,i.val)) s <
          CLArith.read (fun i : Fin (getSize size b) => wire (vmap y,i.val)) s)) := by
  exact ClassicalCorrespondence.comparator01_eval wire _ _ _ _ _ hn hv s hc

/-- The source equality selector performs two comparisons and X, retaining an
arbitrary incoming flag and restoring both data words and its zero carry. -/
theorem ceqCircuitTwo_mapped_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (hyx : CLArith.ComparatorValid
      (sourceLayout wire (getSize size b) (vmap y) (vmap x) (stack,sn+1)) (wire (stack,sn)))
    (hxy : CLArith.ComparatorValid
      (sourceLayout wire (getSize size b) (vmap x) (vmap y) (stack,sn+1)) (wire (stack,sn)))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false) :
    (mapCircuit wire (ceqCircuitTwo size f b vmap x y stack sn)).eval s =
      Function.update s (wire (stack,sn)) (s (wire (stack,sn)) ^^
        decide (CLArith.read (fun i : Fin (getSize size b) => wire (vmap x,i.val)) s =
          CLArith.read (fun i : Fin (getSize size b) => wire (vmap y,i.val)) s)) := by
  let n := getSize size b
  let c := (stack,sn+1)
  let d := (stack,sn)
  let a := CLArith.read (fun i : Fin n => wire (vmap x,i.val)) s
  let bval := CLArith.read (fun i : Fin n => wire (vmap y,i.val)) s
  let flag₁ := s (wire d) ^^ decide (bval > a)
  have fresh := comparator_flag_fresh (sourceLayout wire n (vmap x) (vmap y) c) (wire d) hxy
  have hcarry : Function.update s (wire d) flag₁ (wire c) = false := by
    have hne : wire c ≠ wire d := fresh.1.symm
    rw [Function.update_of_ne hne]
    exact hc
  have hxread := read_update (sourceLayout wire n (vmap x) (vmap y) c).addend s
    (wire d) flag₁ (fun i => (fresh.2.1 i).symm)
  have hyread := read_update (sourceLayout wire n (vmap x) (vmap y) c).target s
    (wire d) flag₁ (fun i => (fresh.2.2 i).symm)
  change (Reversible.Circuit.x (wire d)).eval
    ((mapCircuit wire (Classical.comparator01 n (vmap x) (vmap y) c d)).eval
      ((mapCircuit wire (Classical.comparator01 n (vmap y) (vmap x) c d)).eval s)) = _
  rw [ClassicalCorrespondence.comparator01_eval wire n _ _ c d hn hyx s hc]
  change (Reversible.Circuit.x (wire d)).eval
    ((mapCircuit wire (Classical.comparator01 n (vmap x) (vmap y) c d)).eval
      (Function.update s (wire d) flag₁)) = _
  rw [ClassicalCorrespondence.comparator01_eval wire n _ _ c d hn hxy _ hcarry,
    hxread, hyread]
  simp only [Reversible.Circuit.eval, Function.update_self, Function.update_idem]
  congr 1
  change (!(s (wire d) ^^ decide (bval > a) ^^ decide (a > bval))) =
    (s (wire d) ^^ decide (a = bval))
  have hb := equalityFlag (s (wire d)) bval a
  simpa only [Bool.xor_true, eq_comm] using hb

/-- Complete physical frame, including both inputs, zero carry and spectators. -/
theorem cltCircuitTwo_mapped_frame {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (hv : CLArith.ComparatorValid
      (sourceLayout wire (getSize size b) (vmap y) (vmap x) (stack,sn+1)) (wire (stack,sn)))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false)
    (q : Fin m) (hq : q ≠ wire (stack,sn)) :
    (mapCircuit wire (cltCircuitTwo size f b vmap x y stack sn)).eval s q = s q := by
  rw [cltCircuitTwo_mapped_eval wire size f b vmap x y stack sn hn hv s hc,
    Function.update_of_ne hq]

/-- Equality's full physical frame has the same sole writable output bit. -/
theorem ceqCircuitTwo_mapped_frame {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (hyx : CLArith.ComparatorValid
      (sourceLayout wire (getSize size b) (vmap y) (vmap x) (stack,sn+1)) (wire (stack,sn)))
    (hxy : CLArith.ComparatorValid
      (sourceLayout wire (getSize size b) (vmap x) (vmap y) (stack,sn+1)) (wire (stack,sn)))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false)
    (q : Fin m) (hq : q ≠ wire (stack,sn)) :
    (mapCircuit wire (ceqCircuitTwo size f b vmap x y stack sn)).eval s q = s q := by
  rw [ceqCircuitTwo_mapped_eval wire size f b vmap x y stack sn hn hyx hxy s hc,
    Function.update_of_ne hq]

/-- Exact whole-vector execution of the actual elaborated `<` selector. -/
theorem cltCircuitTwo_eval {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (cltCircuitTwo size f b vmap x y stack sn))
    (hv : CLArith.ComparatorValid
      (sourceLayout (wireOf L fallback) (getSize size b) (vmap y) (vmap x) (stack,sn+1))
        (wireOf L fallback (stack,sn)))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    certificate.expr.eval (OQASM.State.ofBits L s phases) =
      OQASM.State.ofBits L (Function.update s (wireOf L fallback (stack,sn))
        (s (wireOf L fallback (stack,sn)) ^^
          decide (CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s <
            CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap y,i.val)) s))) phases := by
  rw [eval_mapCircuit L fallback _ (cltCircuitTwo_isClassical size f b vmap x y stack sn)
      certificate.expr certificate.elaborated,
    cltCircuitTwo_mapped_eval _ size f b vmap x y stack sn hn hv s hc]

/-- Actual generated native gates implement source `<`, retaining scalar phases,
all data words, the restored carry, and every spectator coordinate. -/
theorem cltCircuitTwo_native {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (cltCircuitTwo size f b vmap x y stack sn))
    (hv : CLArith.ComparatorValid
      (sourceLayout (wireOf L fallback) (getSize size b) (vmap y) (vmap x) (stack,sn+1))
        (wireOf L fallback (stack,sn)))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        (Function.update s (wireOf L fallback (stack,sn)) (s (wireOf L fallback (stack,sn)) ^^
          decide (CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s <
            CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap y,i.val)) s))) phases) := by
  rw [checkedClassicalNative L fallback _ (cltCircuitTwo_isClassical size f b vmap x y stack sn)
    certificate s phases, cltCircuitTwo_mapped_eval _ size f b vmap x y stack sn hn hv s hc]

/-- Exact whole-vector execution of the actual elaborated equality selector. -/
theorem ceqCircuitTwo_eval {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (ceqCircuitTwo size f b vmap x y stack sn))
    (hyx : CLArith.ComparatorValid
      (sourceLayout (wireOf L fallback) (getSize size b) (vmap y) (vmap x) (stack,sn+1))
        (wireOf L fallback (stack,sn)))
    (hxy : CLArith.ComparatorValid
      (sourceLayout (wireOf L fallback) (getSize size b) (vmap x) (vmap y) (stack,sn+1))
        (wireOf L fallback (stack,sn)))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    certificate.expr.eval (OQASM.State.ofBits L s phases) =
      OQASM.State.ofBits L (Function.update s (wireOf L fallback (stack,sn))
        (s (wireOf L fallback (stack,sn)) ^^
          decide (CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s =
            CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap y,i.val)) s))) phases := by
  rw [eval_mapCircuit L fallback _ (ceqCircuitTwo_isClassical size f b vmap x y stack sn)
      certificate.expr certificate.elaborated,
    ceqCircuitTwo_mapped_eval _ size f b vmap x y stack sn hn hyx hxy s hc]

/-- Equality's actual generated native matrix, with the complete source frame. -/
theorem ceqCircuitTwo_native {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (ceqCircuitTwo size f b vmap x y stack sn))
    (hyx : CLArith.ComparatorValid
      (sourceLayout (wireOf L fallback) (getSize size b) (vmap y) (vmap x) (stack,sn+1))
        (wireOf L fallback (stack,sn)))
    (hxy : CLArith.ComparatorValid
      (sourceLayout (wireOf L fallback) (getSize size b) (vmap x) (vmap y) (stack,sn+1))
        (wireOf L fallback (stack,sn)))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        (Function.update s (wireOf L fallback (stack,sn)) (s (wireOf L fallback (stack,sn)) ^^
          decide (CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s =
            CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap y,i.val)) s))) phases) := by
  rw [checkedClassicalNative L fallback _ (ceqCircuitTwo_isClassical size f b vmap x y stack sn)
    certificate s phases, ceqCircuitTwo_mapped_eval _ size f b vmap x y stack sn hn hyx hxy s hc]

end QuantumConditions
end VQO.OQIMP
