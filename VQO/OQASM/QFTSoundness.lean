/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Soundness
public import VQO.OQASM.FourierSemantics
public import SQIR.UnitaryOps.NativeSubregister

/-! # Exact physical Fourier execution on independent symbolic product states -/

@[expose] public section
namespace VQO.OQASM
open SQIR SQIR.Shor
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

/-- Reindex the independent source product using the explicit inverse layout. -/
theorem State.denote_physical (L : Layout sizes) (s : State k sizes) :
    State.denote L s = fun x => ∏ q : Fin (width sizes),
      (s (L.symm q)).amplitude (x q) := by
  funext x
  exact Fintype.prod_equiv L _ _ (fun p => by simp)

/-- A local product-state transition can be placed at any injective family of
source positions, with all complementary source factors preserved exactly. -/
theorem State.map_transition {m : Nat} (L : Layout sizes)
    (p : Fin m ↪ Pos sizes) (c : SymbolicNative.Circuit m) (s t : State k sizes)
    (hlocal : c.realize.matrix.val.mulVec (fun a => ∏ i, (s (p i)).amplitude (a i)) =
      fun a => ∏ i, (t (p i)).amplitude (a i))
    (hrest : ∀ j, j ∉ Set.range p → t j = s j) :
    (c.map (p.trans L.toEmbedding)).realize.matrix.val.mulVec (State.denote L s) =
      State.denote L t := by
  classical
  rw [State.denote_physical L s, State.denote_physical L t,
    SymbolicNative.Circuit.realize_map]
  funext x
  let f := p.trans L.toEmbedding
  have hsplit := NativeCircuit.mulVec_map_pi f ([] : NativeCircuit m)
    (fun q => (t (L.symm q)).amplitude) x
  simp only [NativeCircuit.map, List.map_nil, NativeCircuit.matrix_nil,
    Matrix.UnitaryGroup.one_val, Matrix.one_mulVec] at hsplit
  rw [NativeCircuit.mulVec_map_pi, hsplit]
  have ha : (fun a : Register m => ∏ i, (s (L.symm (f i))).amplitude (a i)) =
      fun a => ∏ i, (s (p i)).amplitude (a i) := by
    simp [f]
  change c.realize.matrix.val.mulVec
      (fun a => ∏ i, (s (L.symm (f i))).amplitude (a i)) (x ∘ f) * _ = _
  rw [ha, hlocal]
  congr 1
  · simp [f]
  · apply Finset.prod_congr rfl
    intro q _
    have hq : L.symm q.val ∉ Set.range p := by
      rintro ⟨i, hi⟩
      apply q.property
      refine ⟨i, ?_⟩
      exact (congrArg L hi).trans (L.apply_symm_apply q.val)
    rw [hrest _ hq]

private theorem hadamard_entry (a b : Bool) :
    (qubitUnitary Qubit.H).val a b = Examples.QFT.root *
      if a && b then -1 else 1 := by
  cases a <;> cases b <;>
    simp [qubitUnitary, Qubit.H, finTwoEquiv, Examples.QFT.root]

/-- Each step of the physical Fourier core produces precisely the next symbolic
binary-suffix amplitude, with its exact normalization and phase. -/
private theorem qft_first_factor {k n : Nat} (bits : Register (n+1))
    (a : Bool) (hk : n+1 ≤ k) :
    (qubitUnitary Qubit.H).val a (bits 0) *
      Examples.QFT.rotationPhase (Fin.cons a (fun q => bits q.succ)) =
      (Val.phi (0 : Phase k) (qftPhase (n+1) bits 0)).amplitude a := by
  rw [hadamard_entry, Examples.QFT.rotationPhase_value]
  simp only [Fin.cons_zero, Fin.cons_succ, Val.amplitude, Phase.factor_zero, one_mul]
  rw [qftPhase_factor_zero bits hk, Examples.QFT.fraction_succ, add_div,
    Examples.QFT.turn_add, Examples.QFT.fraction_value, div_div, ← pow_succ]
  have hhalf : Examples.QFT.turn (2 : ℝ)⁻¹ = -1 := by
    simpa only [one_div] using Examples.QFT.turn_half
  cases a <;> cases bits 0 <;>
    simp [hhalf]

/-- The ordinary physical Fourier core sends every computational basis vector
to the source's tensor product of finite binary-suffix phases. -/
theorem qftCore_entry_product {k n : Nat} (hk : n ≤ k) (bits out : Register n) :
    (Examples.QFT.circuit n).matrix.val out bits =
      ∏ i : Fin n, (Val.phi (0 : Phase k) (qftPhase n bits i)).amplitude (out i) := by
  induction n with
  | zero => simp [Examples.QFT.circuit, UnitaryProgram.matrix, Subsingleton.elim out bits]
  | succ n ih =>
    rw [Examples.QFT.circuit_entry_succ, Fin.prod_univ_succ,
      qft_first_factor bits (out 0) hk, ih (by omega)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [qftPhase_succ]

/-- Normal symbolic values form a computational basis vector multiplied by all
of their local scalar phases. -/
theorem nor_product {k n : Nat} (bits : Register n) (phases : Fin n → Phase k) :
    (fun x : Register n => ∏ i, (Val.nor (bits i) (phases i)).amplitude (x i)) =
      (∏ i, Phase.factor (phases i)) • Pi.single bits (1 : ℂ) := by
  classical
  funext x
  by_cases hx : x = bits
  · subst x
    simp [Val.amplitude]
  · have hi : ∃ i, x i ≠ bits i := by
      by_contra h
      apply hx
      funext i
      simpa using (not_exists.mp h) i
    obtain ⟨i, hi⟩ := hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Val.amplitude, hi])]
    simp [hx]

/-- The actual native Fourier core preserves every source local scalar phase. -/
theorem qftCore_nor_product {k n : Nat} (hk : n ≤ k) (bits : Register n)
    (phases : Fin n → Phase k) :
    (SymbolicQPE.fourierCore n).realize.matrix.val.mulVec
      (fun x => ∏ i, (Val.nor (bits i) (phases i)).amplitude (x i)) =
      fun out => ∏ i, (Val.phi (phases i) (qftPhase n bits i)).amplitude (out i) := by
  rw [nor_product, Matrix.mulVec_smul]
  funext out
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [SymbolicQPE.fourierCore_realize, UnitaryProgram.lower_correct,
    qftCore_entry_product hk]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Val.amplitude, Phase.factor_zero, one_mul]
  ring

/-- A one-bit Hadamard phase is exactly a half turn, even at larger finite precision. -/
theorem hadamard_phase_factor (bit : Bool) (hk : 0 < k) :
    Phase.factor (Phase.ofBits (fun i : Fin k => if i.val = 0 then bit else false)) =
      if bit then (-1 : ℂ) else 1 := by
  rw [Phase.factor_ofBits]
  have hf : Examples.QFT.fraction (fun i : Fin k => if i.val = 0 then bit else false) =
      if bit then (1/2 : ℝ) else 0 := by
    unfold Examples.QFT.fraction
    rw [Finset.sum_eq_single (⟨0,hk⟩ : Fin k)]
    · cases bit <;> simp
    · intro i _ hi
      have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hiv]
    · simp
  rw [hf]
  have hhalf : Examples.QFT.turn (2 : ℝ)⁻¹ = -1 := by
    simpa only [one_div] using Examples.QFT.turn_half
  cases bit <;> simp [hhalf]

private theorem hadamard_nor_entry (bit out : Bool) (phase : Phase k) (hk : 0 < k) :
    Phase.factor phase * (qubitUnitary Qubit.H).val out bit =
      (State.hadamard (Val.nor bit phase)).amplitude out := by
  rw [hadamard_entry]
  simp only [State.hadamard, Val.amplitude]
  rw [hadamard_phase_factor bit hk]
  cases bit <;> cases out <;> simp

/-- The actual parallel Hadamard list realizes the source's symbolic one-bit transforms. -/
theorem hadamards_nor_product {n : Nat} (hk : 0 < k) (bits : Register n)
    (phases : Fin n → Phase k) :
    (SymbolicQPE.hadamards n).realize.matrix.val.mulVec
      (fun x => ∏ i, (Val.nor (bits i) (phases i)).amplitude (x i)) =
      fun out => ∏ i, (State.hadamard (Val.nor (bits i) (phases i))).amplitude (out i) := by
  rw [nor_product, Matrix.mulVec_smul]
  funext out
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [SymbolicQPE.hadamards_realize, UnitaryProgram.lower_correct,
    Examples.BernsteinVazirani.hadamards_entry, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact hadamard_nor_entry (bits i) (out i) (phases i) hk

private def prefixPositions (reg : Fin r) (b : Nat) (hb : b ≤ sizes reg) :
    Fin b ↪ Pos sizes :=
  ⟨fun i => ⟨reg, i.castLE hb⟩, fun i j h => by
    apply Fin.ext
    exact congrArg (fun p : Pos sizes => p.2.val) h⟩

private def tailPositions (reg : Fin r) (b : Nat) :
    Fin (sizes reg-b) ↪ Pos sizes :=
  ⟨fun i => ⟨reg, ⟨b+i.val, by omega⟩⟩, fun i j h => by
    apply Fin.ext
    have hv := congrArg (fun p : Pos sizes => p.2.val) h
    dsimp at hv
    omega⟩

private def prefixState (s : State k sizes) (reg : Fin r) (b : Nat) : State k sizes :=
  State.updateRegister s reg fun i => if i.val < b then
    .phi (s ⟨reg,i⟩).phase (qftPhase b (fun j => (s ⟨reg,j⟩).bit) i) else s ⟨reg,i⟩

private theorem nor_canonical (v : Val k) (h : ∃ bit phase, v = .nor bit phase) :
    v = .nor v.bit v.phase := by
  obtain ⟨bit,phase,rfl⟩ := h
  rfl

private theorem prefix_correct (L : Layout sizes) (reg : Fin r) (b : Nat)
    (hb : b ≤ sizes reg) (hk : b ≤ k) (s : State k sizes)
    (hnor : ∀ i, ∃ bit phase, s ⟨reg,i⟩ = .nor bit phase) :
    ((SymbolicQPE.fourierCore b).map ((prefixPositions reg b hb).trans L.toEmbedding)).realize.matrix.val.mulVec
        (State.denote L s) = State.denote L (prefixState s reg b) := by
  apply State.map_transition
  · have hin : (fun a : Register b => ∏ i, (s (prefixPositions reg b hb i)).amplitude (a i)) =
        fun a => ∏ i : Fin b,
          (Val.nor (s (prefixPositions reg b hb i)).bit
            (s (prefixPositions reg b hb i)).phase).amplitude (a i) := by
      funext a
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun v : Val k => v.amplitude (a i))
        (nor_canonical _ (hnor (i.castLE hb)))
    rw [hin, qftCore_nor_product hk]
    funext a
    apply Finset.prod_congr rfl
    intro i _
    simp only [prefixState, prefixPositions, Function.Embedding.coeFn_mk, State.updateRegister_same, Fin.val_castLE,
      i.isLt, ite_true]
    rw [qftPhase_prefix]
  · intro p hp
    rcases p with ⟨y,i⟩
    by_cases hy : y = reg
    · subst y
      have hi : ¬i.val < b := by
        intro hi
        apply hp
        refine ⟨⟨i.val,hi⟩, ?_⟩
        rfl
      simp [prefixState,hi]
    · simp [prefixState,hy]

private theorem tail_correct (L : Layout sizes) (reg : Fin r) (b : Nat)
    (hb : b ≤ sizes reg) (hk : 0 < k) (s : State k sizes)
    (hnor : ∀ i, ∃ bit phase, s ⟨reg,i⟩ = .nor bit phase) :
    ((SymbolicQPE.hadamards (sizes reg-b)).map ((tailPositions reg b).trans L.toEmbedding)).realize.matrix.val.mulVec
        (State.denote L (prefixState s reg b)) = State.denote L (State.turnQft s reg b) := by
  apply State.map_transition
  · have hin : (fun a : Register (sizes reg-b) =>
        ∏ i, (prefixState s reg b (tailPositions reg b i)).amplitude (a i)) =
        fun a => ∏ i : Fin (sizes reg-b),
          (Val.nor (s (tailPositions reg b i)).bit
            (s (tailPositions reg b i)).phase).amplitude (a i) := by
      funext a
      apply Finset.prod_congr rfl
      intro i _
      have hi : ¬b+i.val < b := by omega
      simp only [prefixState, tailPositions, Function.Embedding.coeFn_mk,
        State.updateRegister_same, hi, ite_false]
      rw [nor_canonical _ (hnor _)]
      rfl
    rw [hin, hadamards_nor_product hk]
    funext a
    apply Finset.prod_congr rfl
    intro i _
    have hi : ¬b+i.val < b := by omega
    simp only [State.turnQft, tailPositions, Function.Embedding.coeFn_mk,
      State.updateRegister_same, hi, ite_false]
    rw [nor_canonical _ (hnor _)]
    rfl
  · intro p hp
    rcases p with ⟨y,i⟩
    by_cases hy : y = reg
    · subst y
      have hi : i.val < b := by
        by_contra hi
        apply hp
        refine ⟨⟨i.val-b, by omega⟩, ?_⟩
        change (⟨reg, ⟨b+(i.val-b), by omega⟩⟩ : Pos sizes) = ⟨reg,i⟩
        congr 1
        apply Fin.ext
        dsimp
        omega
      obtain ⟨bit,phase,hs⟩ := hnor i
      simp [State.turnQft, prefixState,hi,hs,Val.phase]
    · simp [State.turnQft,prefixState,hy]

/-- The actual emitted partial Fourier list realizes the independent source
suffix transform on its prefix and Hadamards on all remaining register bits. -/
theorem compile_qft_correct (L : Layout sizes) (reg : Fin r) (b : Nat)
    (hb : b ≤ sizes reg) (hk : b < k) (s : State k sizes)
    (hnor : ∀ i, ∃ bit phase, s ⟨reg,i⟩ = .nor bit phase) :
    (Compiler.qft L reg b hb).realize.matrix.val.mulVec (State.denote L s) =
      State.denote L ((Expr.qft reg b).eval s) := by
  have heq : Compiler.qft L reg b hb =
      (SymbolicQPE.fourierCore b).map ((prefixPositions reg b hb).trans L.toEmbedding) ++
      (SymbolicQPE.hadamards (sizes reg-b)).map ((tailPositions reg b).trans L.toEmbedding) := by
    simp only [Compiler.qft, SymbolicQPE.hadamards, SymbolicNative.Circuit.map,
      List.map_map, Function.comp_def, SymbolicNative.Gate.map, SymbolicQPE.hadamard,
      prefixPositions, tailPositions, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply]
    rfl
  rw [heq, SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    prefix_correct L reg b hb (by omega) s hnor,
    tail_correct L reg b hb (by omega) s hnor]
  rfl

/-- The emitted inverse list is the genuine adjoint, and exactly decodes every
consistent source Fourier product, retaining its local scalar phases. -/
theorem compile_rqft_correct (L : Layout sizes) (reg : Fin r) (b : Nat)
    (hb : b ≤ sizes reg) (hk : b < k) (s : State k sizes)
    (hphi : ∀ i, ∃ phase relative, s ⟨reg,i⟩ = .phi phase relative)
    (bits : Fin (sizes reg) → Bool)
    (hrel : ∀ i, (s ⟨reg,i⟩).relative = qftPhase b bits i) :
    (Compiler.qft L reg b hb).dagger.realize.matrix.val.mulVec (State.denote L s) =
      State.denote L ((Expr.rqft reg b).eval s) := by
  have hnor : ∀ i, ∃ bit phase,
      State.turnRqft s reg b ⟨reg,i⟩ = .nor bit phase := by
    intro i
    simp only [State.turnRqft, State.updateRegister_same]
    by_cases hi : i.val < b
    · simp only [hi, ite_true]
      exact ⟨_,_,rfl⟩
    · obtain ⟨phase,relative,hs⟩ := hphi i
      simp only [hi, ite_false, hs, State.hadamard]
      exact ⟨_,_,rfl⟩
  have hf := compile_qft_correct L reg b hb hk (State.turnRqft s reg b) hnor
  simp only [Expr.eval] at hf ⊢
  rw [State.turnQft_turnRqft s reg hk hb hphi bits hrel] at hf
  rw [SymbolicNative.Circuit.dagger_matrix, ← hf, Matrix.mulVec_mulVec,
    ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel, Matrix.UnitaryGroup.one_val,
    Matrix.one_mulVec]

end VQO.OQASM
