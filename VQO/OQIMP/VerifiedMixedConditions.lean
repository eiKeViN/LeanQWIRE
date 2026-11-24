/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.VerifiedQuantumConditions

/-! # Mixed classical/quantum source comparisons

The actual source temporary-word initialization, comparison and inverse are
executed. A zero temporary word and zero carry suffice; the output flag may be
dirty. Complete-state equalities restore temporary/data/carry/spectator bits,
and actual checked OQASM compilation retains all per-coordinate scalar phases.
-/

@[expose] public section
namespace VQO.OQIMP

/-- Exact source mixed-mode `lt` branch selection, before circuit correctness. -/
theorem compileCExp_lt_quantum_classical (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (stack temp sn : Nat) (x y : CFac) (b : BType) (vx : QVar × Nat) (bits : Bits)
    (hx : typeFactor bv x = some (.q, b)) (hy : typeFactor bv y = some (.c, b))
    (he : qvarEq smap bv size r x y = some (.value false))
    (hpx : parFindVarCheck smap bv size r x = some (.value vx))
    (hpy : parEvalCFacCheck smap bv size r y = some (.value bits)) :
    compileCExp size smap vmap bv f r stack temp sn (.lt x y) =
      some (.value (some (cltCircuitLeft size f b vmap vx bits stack temp sn), sn+1, none)) := by
  simp [compileCExp, genCltC, genCompareC, withValue, hx, hy, he, hpx, hpy]

/-- Exact source mixed-mode `lt` branch selection, before circuit correctness. -/
theorem compileCExp_lt_classical_quantum (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (stack temp sn : Nat) (x y : CFac) (b : BType) (vx : QVar × Nat) (bits : Bits)
    (hx : typeFactor bv x = some (.c, b)) (hy : typeFactor bv y = some (.q, b))
    (he : qvarEq smap bv size r x y = some (.value false))
    (hpx : parEvalCFacCheck smap bv size r x = some (.value bits))
    (hpy : parFindVarCheck smap bv size r y = some (.value vx)) :
    compileCExp size smap vmap bv f r stack temp sn (.lt x y) =
      some (.value (some (cltCircuitRight size f b vmap bits vx stack temp sn), sn+1, none)) := by
  simp [compileCExp, genCltC, genCompareC, withValue, hx, hy, he, hpx, hpy]

/-- Exact source mixed-mode `eq` branch selection, before circuit correctness. -/
theorem compileCExp_eq_quantum_classical (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (stack temp sn : Nat) (x y : CFac) (b : BType) (vx : QVar × Nat) (bits : Bits)
    (hx : typeFactor bv x = some (.q, b)) (hy : typeFactor bv y = some (.c, b))
    (he : qvarEq smap bv size r x y = some (.value false))
    (hpx : parFindVarCheck smap bv size r x = some (.value vx))
    (hpy : parEvalCFacCheck smap bv size r y = some (.value bits)) :
    compileCExp size smap vmap bv f r stack temp sn (.eq x y) =
      some (.value (some (ceqCircuitLeft size f b vmap vx bits stack temp sn), sn+1, none)) := by
  simp [compileCExp, genCeqC, genCompareC, withValue, hx, hy, he, hpx, hpy]

/-- Exact source mixed-mode `eq` branch selection, before circuit correctness. -/
theorem compileCExp_eq_classical_quantum (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (stack temp sn : Nat) (x y : CFac) (b : BType) (vx : QVar × Nat) (bits : Bits)
    (hx : typeFactor bv x = some (.c, b)) (hy : typeFactor bv y = some (.q, b))
    (he : qvarEq smap bv size r x y = some (.value false))
    (hpx : parEvalCFacCheck smap bv size r x = some (.value bits))
    (hpy : parFindVarCheck smap bv size r y = some (.value vx)) :
    compileCExp size smap vmap bv f r stack temp sn (.eq x y) =
      some (.value (some (ceqCircuitRight size f b vmap bits vx stack temp sn), sn+1, none)) := by
  simp [compileCExp, genCeqC, genCompareC, withValue, hx, hy, he, hpx, hpy]

end VQO.OQIMP

namespace VQO.OQIMP.MixedConditions
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
open ClassicalCorrespondence QuantumConditions
set_option backward.isDefEq.respectTransparency false

/-- Structural no-alias requirements for both source comparator orientations. -/
structure MixedValid {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n data temp : Nat) (carry flag : RZArith.Raw.Position) : Prop where
  tempData : CLArith.ComparatorValid (sourceLayout wire n temp data carry) (wire flag)
  dataTemp : CLArith.ComparatorValid (sourceLayout wire n data temp carry) (wire flag)

namespace MixedValid
variable {m : Nat} {wire : RZArith.Raw.Position → Fin m} {n data temp : Nat}
    {carry flag : RZArith.Raw.Position}

theorem temp_injective (h : MixedValid wire n data temp carry flag)
    (i j : Nat) (hi : i < n) (hj : j < n) (he : wire (temp,i) = wire (temp,j)) : i = j := by
  have hinj := List.nodup_ofFn.mp
    ((sourceLayout wire n temp data carry).addend_nodup h.tempData.tail)
  have hfin : (⟨i,hi⟩ : Fin n) = ⟨j,hj⟩ := hinj he
  exact congrArg Fin.val hfin

theorem flag_fresh_temp (h : MixedValid wire n data temp carry flag)
    (i : Nat) (hi : i < n) : wire flag ≠ wire (temp,i) :=
  (comparator_flag_fresh _ _ h.tempData).2.1 ⟨i,hi⟩

theorem carry_fresh_temp (h : MixedValid wire n data temp carry flag)
    (i : Nat) (hi : i < n) : wire carry ≠ wire (temp,i) := by
  intro he
  apply (sourceLayout wire n temp data carry).carry_not_addend h.tempData.tail
  exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,he.symm⟩

theorem data_fresh_temp (h : MixedValid wire n data temp carry flag)
    (i : Fin n) (j : Nat) (hj : j < n) : wire (data,i.val) ≠ wire (temp,j) := by
  have hdis := (sourceLayout wire n temp data carry).disjoint_words h.tempData.tail
  exact (List.disjoint_iff_ne.mp hdis _ (List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩)
    _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).symm

end MixedValid

/-- Actual source initialization is fresh for every wire outside its finite word. -/
theorem initV_fresh {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n temp : Nat) (bits : Bits) (q : Fin m)
    (hq : ∀ i, i < n → q ≠ wire (temp,i)) :
    q ∉ (mapCircuit wire (initV n temp bits)).support := by
  induction n with
  | zero => simp [initV, Classical.initV, mapCircuit, Reversible.Circuit.support]
  | succ n ih =>
    have hp := ih (fun i hi => hq i (by omega))
    have hlast := hq n (by omega)
    cases hb : bits n <;>
      simp [initV, Classical.initV, hb, mapCircuit, Reversible.Circuit.support, hp, hlast]

/-- Initializing temporary data preserves the whole other source word. -/
theorem initV_data_read {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n data temp : Nat) (carry flag : RZArith.Raw.Position)
    (h : MixedValid wire n data temp carry flag) (bits : Bits) (s : Register m) :
    CLArith.read (fun i : Fin n => wire (data,i.val))
      ((mapCircuit wire (initV n temp bits)).eval s) =
      CLArith.read (fun i : Fin n => wire (data,i.val)) s := by
  unfold CLArith.read
  congr 1
  congr 1
  funext i
  exact initV_frame wire n temp bits s (wire (data,i.val)) (h.data_fresh_temp i)

/-- Uncomputing the actual initializer commutes with a fresh output update. -/
theorem initV_uncompute_flag {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n temp : Nat) (bits : Bits) (flag : RZArith.Raw.Position)
    (hf : ∀ i, i < n → wire flag ≠ wire (temp,i)) (s : Register m) (out : Bool) :
    (mapCircuit wire (initV n temp bits).inverse).eval
      (Function.update ((mapCircuit wire (initV n temp bits)).eval s) (wire flag) out) =
      Function.update s (wire flag) out := by
  rw [mapCircuit_inverse]
  have hfresh : wire flag ∉ (mapCircuit wire (initV n temp bits)).inverse.support := by
    simpa only [Reversible.Circuit.support_inverse] using initV_fresh wire n temp bits (wire flag) hf
  rw [Reversible.Circuit.eval_update_fresh _ _ _ _ hfresh,
    Reversible.Circuit.eval_inverse _ (initV_valid wire n temp bits)]

/-- Actual initialized comparator sandwich, before simplifying the two input words. -/
theorem initializedComparator_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n a b temp : Nat) (carry flag : RZArith.Raw.Position) (bits : Bits)
    (hn : 0 < n)
    (hv : CLArith.ComparatorValid (sourceLayout wire n a b carry) (wire flag))
    (hf : ∀ i, i < n → wire flag ≠ wire (temp,i))
    (hcarry : ∀ i, i < n → wire carry ≠ wire (temp,i))
    (s : Register m) (hc : s (wire carry) = false) :
    (mapCircuit wire (RZArith.Raw.sequence [initV n temp bits,
      Classical.comparator01 n a b carry flag, (initV n temp bits).inverse])).eval s =
      Function.update s (wire flag) (s (wire flag) ^^
        decide (CLArith.read (fun i : Fin n => wire (a,i.val))
          ((mapCircuit wire (initV n temp bits)).eval s) >
          CLArith.read (fun i : Fin n => wire (b,i.val))
            ((mapCircuit wire (initV n temp bits)).eval s))) := by
  have hcp := (initV_frame wire n temp bits s (wire carry) hcarry).trans hc
  have hfp := initV_frame wire n temp bits s (wire flag) hf
  change (mapCircuit wire (initV n temp bits).inverse).eval
    ((mapCircuit wire (Classical.comparator01 n a b carry flag)).eval
      ((mapCircuit wire (initV n temp bits)).eval s)) = _
  rw [ClassicalCorrespondence.comparator01_eval wire n a b carry flag hn hv _ hcp, hfp]
  exact initV_uncompute_flag wire n temp bits flag hf s _

/-- Actual initialized equality sandwich, using the proven two-comparator recipe. -/
theorem initializedEquality_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n a b temp : Nat) (carry flag : RZArith.Raw.Position) (bits : Bits)
    (hn : 0 < n)
    (hab : CLArith.ComparatorValid (sourceLayout wire n a b carry) (wire flag))
    (hba : CLArith.ComparatorValid (sourceLayout wire n b a carry) (wire flag))
    (hf : ∀ i, i < n → wire flag ≠ wire (temp,i))
    (hcarry : ∀ i, i < n → wire carry ≠ wire (temp,i))
    (s : Register m) (hc : s (wire carry) = false) :
    (mapCircuit wire (RZArith.Raw.sequence [initV n temp bits,
      Classical.comparator01 n a b carry flag,
      Classical.comparator01 n b a carry flag, .x flag, (initV n temp bits).inverse])).eval s =
      Function.update s (wire flag) (s (wire flag) ^^
        decide (CLArith.read (fun i : Fin n => wire (a,i.val))
          ((mapCircuit wire (initV n temp bits)).eval s) =
          CLArith.read (fun i : Fin n => wire (b,i.val))
            ((mapCircuit wire (initV n temp bits)).eval s))) := by
  let prepared := (mapCircuit wire (initV n temp bits)).eval s
  have hcp := (initV_frame wire n temp bits s (wire carry) hcarry).trans hc
  have hfp := initV_frame wire n temp bits s (wire flag) hf
  have heq :
      (mapCircuit wire (RZArith.Raw.sequence [Classical.comparator01 n a b carry flag,
        Classical.comparator01 n b a carry flag, .x flag])).eval prepared =
      Function.update prepared (wire flag) (prepared (wire flag) ^^
        decide (CLArith.read (fun i : Fin n => wire (a,i.val)) prepared =
          CLArith.read (fun i : Fin n => wire (b,i.val)) prepared)) := by
    let flag₁ := prepared (wire flag) ^^ decide
      (CLArith.read (fun i : Fin n => wire (a,i.val)) prepared >
        CLArith.read (fun i : Fin n => wire (b,i.val)) prepared)
    have fresh := comparator_flag_fresh (sourceLayout wire n b a carry) (wire flag) hba
    have hcarry₁ : Function.update prepared (wire flag) flag₁ (wire carry) = false := by
      have hne : wire carry ≠ wire flag := fresh.1.symm
      rw [Function.update_of_ne hne]
      exact hcp
    have hbRead := read_update (sourceLayout wire n b a carry).addend prepared
      (wire flag) flag₁ (fun i => (fresh.2.1 i).symm)
    have haRead := read_update (sourceLayout wire n b a carry).target prepared
      (wire flag) flag₁ (fun i => (fresh.2.2 i).symm)
    change (Reversible.Circuit.x (wire flag)).eval
      ((mapCircuit wire (Classical.comparator01 n b a carry flag)).eval
        ((mapCircuit wire (Classical.comparator01 n a b carry flag)).eval prepared)) = _
    rw [ClassicalCorrespondence.comparator01_eval wire n a b carry flag hn hab _ hcp]
    change (Reversible.Circuit.x (wire flag)).eval
      ((mapCircuit wire (Classical.comparator01 n b a carry flag)).eval
        (Function.update prepared (wire flag) flag₁)) = _
    rw [ClassicalCorrespondence.comparator01_eval wire n b a carry flag hn hba _ hcarry₁,
      hbRead, haRead]
    simp only [Reversible.Circuit.eval, Function.update_self, Function.update_idem]
    congr 1
    change (!(prepared (wire flag) ^^
      decide (CLArith.read (fun i : Fin n => wire (a,i.val)) prepared >
        CLArith.read (fun i : Fin n => wire (b,i.val)) prepared) ^^
      decide (CLArith.read (fun i : Fin n => wire (b,i.val)) prepared >
        CLArith.read (fun i : Fin n => wire (a,i.val)) prepared))) =
      (prepared (wire flag) ^^ decide
        (CLArith.read (fun i : Fin n => wire (a,i.val)) prepared =
          CLArith.read (fun i : Fin n => wire (b,i.val)) prepared))
    simpa only [Bool.xor_true] using equalityFlag (prepared (wire flag))
      (CLArith.read (fun i : Fin n => wire (a,i.val)) prepared)
      (CLArith.read (fun i : Fin n => wire (b,i.val)) prepared)
  change (mapCircuit wire (initV n temp bits).inverse).eval
    ((mapCircuit wire (RZArith.Raw.sequence [Classical.comparator01 n a b carry flag,
      Classical.comparator01 n b a carry flag, .x flag])).eval prepared) = _
  rw [heq]
  dsimp only [prepared]
  rw [hfp]
  exact initV_uncompute_flag wire n temp bits flag hf s _


/-- Actual source left mixed `<` comparison, with full cleanup. -/
theorem cltCircuitLeft_mapped_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (bits : Bits) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (hv : MixedValid wire (getSize size b) (vmap x) temp (stack,sn+1) (stack,sn))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wire (temp,i)) = false) :
    (mapCircuit wire (cltCircuitLeft size f b vmap x bits stack temp sn)).eval s =
      Function.update s (wire (stack,sn)) (s (wire (stack,sn)) ^^
        decide (CLArith.read (fun i : Fin (getSize size b) => wire (vmap x,i.val)) s <
          bitsToNat bits (getSize size b))) := by
  have hinit := initV_read wire (getSize size b) temp bits hv.temp_injective s ht
  have hdata := initV_data_read wire (getSize size b) (vmap x) temp
    (stack,sn+1) (stack,sn) hv bits s
  have h := initializedComparator_eval wire (getSize size b) temp (vmap x) temp
    (stack,sn+1) (stack,sn) bits hn hv.tempData
    hv.flag_fresh_temp hv.carry_fresh_temp s hc
  simpa only [cltCircuitLeft, hinit, hdata] using h

@[simp] theorem cltCircuitLeft_isClassical
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (bits : Bits) (stack temp sn : Nat) :
    IsClassical (cltCircuitLeft size f b vmap x bits stack temp sn) := by
  simp [cltCircuitLeft, initV, RZArith.Raw.sequence, IsClassical,
    initV_isClassical]

/-- Actual source right mixed `<` comparison, with full cleanup. -/
theorem cltCircuitRight_mapped_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (bits : Bits) (x : QVar × Nat) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (hv : MixedValid wire (getSize size b) (vmap x) temp (stack,sn+1) (stack,sn))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wire (temp,i)) = false) :
    (mapCircuit wire (cltCircuitRight size f b vmap bits x stack temp sn)).eval s =
      Function.update s (wire (stack,sn)) (s (wire (stack,sn)) ^^
        decide (bitsToNat bits (getSize size b) <
          CLArith.read (fun i : Fin (getSize size b) => wire (vmap x,i.val)) s)) := by
  have hinit := initV_read wire (getSize size b) temp bits hv.temp_injective s ht
  have hdata := initV_data_read wire (getSize size b) (vmap x) temp
    (stack,sn+1) (stack,sn) hv bits s
  have h := initializedComparator_eval wire (getSize size b) (vmap x) temp temp
    (stack,sn+1) (stack,sn) bits hn hv.dataTemp
    hv.flag_fresh_temp hv.carry_fresh_temp s hc
  simpa only [cltCircuitRight, hinit, hdata] using h

@[simp] theorem cltCircuitRight_isClassical
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (bits : Bits) (x : QVar × Nat) (stack temp sn : Nat) :
    IsClassical (cltCircuitRight size f b vmap bits x stack temp sn) := by
  simp [cltCircuitRight, initV, RZArith.Raw.sequence, IsClassical,
    initV_isClassical]

/-- Actual source left mixed `=` comparison, with full cleanup. -/
theorem ceqCircuitLeft_mapped_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (bits : Bits) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (hv : MixedValid wire (getSize size b) (vmap x) temp (stack,sn+1) (stack,sn))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wire (temp,i)) = false) :
    (mapCircuit wire (ceqCircuitLeft size f b vmap x bits stack temp sn)).eval s =
      Function.update s (wire (stack,sn)) (s (wire (stack,sn)) ^^
        decide (CLArith.read (fun i : Fin (getSize size b) => wire (vmap x,i.val)) s =
          bitsToNat bits (getSize size b))) := by
  have hinit := initV_read wire (getSize size b) temp bits hv.temp_injective s ht
  have hdata := initV_data_read wire (getSize size b) (vmap x) temp
    (stack,sn+1) (stack,sn) hv bits s
  have h := initializedEquality_eval wire (getSize size b) (vmap x) temp temp
    (stack,sn+1) (stack,sn) bits hn hv.dataTemp hv.tempData
    hv.flag_fresh_temp hv.carry_fresh_temp s hc
  simpa only [ceqCircuitLeft, hinit, hdata] using h

@[simp] theorem ceqCircuitLeft_isClassical
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (bits : Bits) (stack temp sn : Nat) :
    IsClassical (ceqCircuitLeft size f b vmap x bits stack temp sn) := by
  simp [ceqCircuitLeft, initV, RZArith.Raw.sequence, IsClassical,
    initV_isClassical]

/-- Actual source right mixed `=` comparison, with full cleanup. -/
theorem ceqCircuitRight_mapped_eval {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (bits : Bits) (x : QVar × Nat) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (hv : MixedValid wire (getSize size b) (vmap x) temp (stack,sn+1) (stack,sn))
    (s : Register m) (hc : s (wire (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wire (temp,i)) = false) :
    (mapCircuit wire (ceqCircuitRight size f b vmap bits x stack temp sn)).eval s =
      Function.update s (wire (stack,sn)) (s (wire (stack,sn)) ^^
        decide (bitsToNat bits (getSize size b) =
          CLArith.read (fun i : Fin (getSize size b) => wire (vmap x,i.val)) s)) := by
  have hinit := initV_read wire (getSize size b) temp bits hv.temp_injective s ht
  have hdata := initV_data_read wire (getSize size b) (vmap x) temp
    (stack,sn+1) (stack,sn) hv bits s
  have h := initializedEquality_eval wire (getSize size b) temp (vmap x) temp
    (stack,sn+1) (stack,sn) bits hn hv.tempData hv.dataTemp
    hv.flag_fresh_temp hv.carry_fresh_temp s hc
  simpa only [ceqCircuitRight, hinit, hdata] using h

@[simp] theorem ceqCircuitRight_isClassical
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (bits : Bits) (x : QVar × Nat) (stack temp sn : Nat) :
    IsClassical (ceqCircuitRight size f b vmap bits x stack temp sn) := by
  simp [ceqCircuitRight, initV, RZArith.Raw.sequence, IsClassical,
    initV_isClassical]


/-- Actual checked OQASM/native `<` with a classical right operand.
All temporary, carry, data and spectator coordinates, and every scalar phase, survive. -/
theorem cltCircuitLeft_native {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (bits : Bits) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (cltCircuitLeft size f b vmap x bits stack temp sn))
    (hv : MixedValid (wireOf L fallback) (getSize size b) (vmap x) temp
      (stack,sn+1) (stack,sn))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wireOf L fallback (temp,i)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        (Function.update s (wireOf L fallback (stack,sn)) (s (wireOf L fallback (stack,sn)) ^^
          decide (CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s <
            bitsToNat bits (getSize size b)))) phases) := by
  rw [checkedClassicalNative L fallback _
    (cltCircuitLeft_isClassical size f b vmap x bits stack temp sn) certificate s phases,
    cltCircuitLeft_mapped_eval _ size f b vmap x bits stack temp sn hn hv s hc ht]

/-- Actual checked OQASM/native `<` with a classical left operand.
All temporary, carry, data and spectator coordinates, and every scalar phase, survive. -/
theorem cltCircuitRight_native {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (bits : Bits) (x : QVar × Nat) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (cltCircuitRight size f b vmap bits x stack temp sn))
    (hv : MixedValid (wireOf L fallback) (getSize size b) (vmap x) temp
      (stack,sn+1) (stack,sn))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wireOf L fallback (temp,i)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        (Function.update s (wireOf L fallback (stack,sn)) (s (wireOf L fallback (stack,sn)) ^^
          decide (bitsToNat bits (getSize size b) <
            CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s))) phases) := by
  rw [checkedClassicalNative L fallback _
    (cltCircuitRight_isClassical size f b vmap bits x stack temp sn) certificate s phases,
    cltCircuitRight_mapped_eval _ size f b vmap bits x stack temp sn hn hv s hc ht]

/-- Actual checked OQASM/native `=` with a classical right operand.
All temporary, carry, data and spectator coordinates, and every scalar phase, survive. -/
theorem ceqCircuitLeft_native {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (bits : Bits) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (ceqCircuitLeft size f b vmap x bits stack temp sn))
    (hv : MixedValid (wireOf L fallback) (getSize size b) (vmap x) temp
      (stack,sn+1) (stack,sn))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wireOf L fallback (temp,i)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        (Function.update s (wireOf L fallback (stack,sn)) (s (wireOf L fallback (stack,sn)) ^^
          decide (CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s =
            bitsToNat bits (getSize size b)))) phases) := by
  rw [checkedClassicalNative L fallback _
    (ceqCircuitLeft_isClassical size f b vmap x bits stack temp sn) certificate s phases,
    ceqCircuitLeft_mapped_eval _ size f b vmap x bits stack temp sn hn hv s hc ht]

/-- Actual checked OQASM/native `=` with a classical left operand.
All temporary, carry, data and spectator coordinates, and every scalar phase, survive. -/
theorem ceqCircuitRight_native {k r : Nat} {sizes : Fin r → Nat}
    (L : OQASM.Layout sizes) (fallback : OQASM.Pos sizes)
    (size : Nat) (f : Flag) (b : BType) (vmap : (QVar × Nat) → Nat)
    (bits : Bits) (x : QVar × Nat) (stack temp sn : Nat) (hn : 0 < getSize size b)
    (certificate : RZArith.Raw.Checked sizes (fun _ => .nor)
      (ceqCircuitRight size f b vmap bits x stack temp sn))
    (hv : MixedValid (wireOf L fallback) (getSize size b) (vmap x) temp
      (stack,sn+1) (stack,sn))
    (s : Register (OQASM.width sizes)) (hc : s (wireOf L fallback (stack,sn+1)) = false)
    (ht : ∀ i, i < getSize size b → s (wireOf L fallback (temp,i)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (certificate.compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.ofBits L s phases)) =
      OQASM.State.denote L (OQASM.State.ofBits L
        (Function.update s (wireOf L fallback (stack,sn)) (s (wireOf L fallback (stack,sn)) ^^
          decide (bitsToNat bits (getSize size b) =
            CLArith.read (fun i : Fin (getSize size b) => wireOf L fallback (vmap x,i.val)) s))) phases) := by
  rw [checkedClassicalNative L fallback _
    (ceqCircuitRight_isClassical size f b vmap bits x stack temp sn) certificate s phases,
    ceqCircuitRight_mapped_eval _ size f b vmap bits x stack temp sn hn hv s hc ht]

end VQO.OQIMP.MixedConditions
