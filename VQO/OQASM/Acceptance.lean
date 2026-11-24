/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Compiler
public import VQO.OQASM.Typing

/-! # Acceptance of well-formed, typed OQASM programs

The executable layout and freshness checks succeed from the source contracts;
successful compilation is a conclusion rather than an input assumption.
-/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false
open SQIR
open SQIR.Shor

variable {r : Nat} {sizes : Fin r → Nat}

/-- Virtual source permutations fix every coordinate outside syntactic support. -/
theorem Expr.positionPerm_fixes (e : Expr sizes) (p : Pos sizes)
    (hp : p ∉ e.support) : e.positionPerm p = p := by
  induction e with
  | lshift x =>
    have hx : p.1 ≠ x := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [positionPerm, Layout.leftPositions, Layout.onRegister_other, hx]
  | rshift x =>
    have hx : p.1 ≠ x := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [positionPerm, Layout.rightPositions, Layout.onRegister_other, hx]
  | rev x =>
    have hx : p.1 ≠ x := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [positionPerm, Layout.reversePositions, Layout.onRegister_other, hx]
  | seq a b iha ihb =>
    have hs : p ∉ a.support ∧ p ∉ b.support := by simpa [support] using hp
    simp only [positionPerm, Equiv.trans_apply, ihb hs.2, iha hs.1]
  | _ => rfl

namespace Compiler

private theorem fresh_append {n : Nat} (q : Fin n) (a b : SymbolicNative.Circuit n) :
    (a ++ b).Fresh q ↔ a.Fresh q ∧ b.Fresh q := by
  simp [SymbolicNative.Circuit.Fresh, or_imp, forall_and]

private theorem map_fresh {m n : Nat} (f : Fin m ↪ Fin n)
    (c : SymbolicNative.Circuit m) (q : Fin n) (hq : ∀ i, f i ≠ q) :
    (c.map f).Fresh q := by
  intro g hg
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
  cases g with
  | single t a b d =>
    simpa [SymbolicNative.Gate.map, SymbolicNative.Gate.Fresh,
      SymbolicNative.Gate.support] using (hq t).symm
  | cnot a b hab =>
    simpa [SymbolicNative.Gate.map, SymbolicNative.Gate.Fresh,
      SymbolicNative.Gate.support] using And.intro (hq a).symm (hq b).symm

private theorem dagger_fresh {n : Nat} (q : Fin n) (c : SymbolicNative.Circuit n)
    (h : c.Fresh q) : c.dagger.Fresh q := by
  intro g hg
  obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp hg
  have hf := h g (List.mem_reverse.mp hmem)
  cases g <;> simpa [SymbolicNative.Gate.dagger, SymbolicNative.Gate.Fresh,
    SymbolicNative.Gate.support] using hf

private theorem series_fresh (L : Layout sizes) (x : Fin r) (q : Nat)
    (h : q+1 ≤ sizes x) (inverse : Bool) (p : Pos sizes)
    (hp : p ∉ (Expr.sr q x : Expr sizes).support) :
    (series L x q h inverse).Fresh (L p) := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  change L p ∉ {L ⟨x, ⟨i.val, lt_of_lt_of_le i.isLt h⟩⟩}
  simp only [Finset.mem_singleton]
  intro he
  have he := L.injective he
  apply hp
  rw [he]
  simp [Expr.support, Expr.register]
  omega

private theorem qft_fresh (L : Layout sizes) (x : Fin r) (b : Nat)
    (h : b ≤ sizes x) (p : Pos sizes) (hp : p.1 ≠ x) :
    (qft L x b h).Fresh (L p) := by
  rw [qft, fresh_append]
  constructor
  · apply map_fresh
    intro i he
    exact hp (congrArg Sigma.fst (L.injective he)).symm
  · intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    change L p ∉ {L ⟨x, ⟨b+i.val, by omega⟩⟩}
    simp only [Finset.mem_singleton]
    intro he
    exact hp (congrArg Sigma.fst (L.injective he))

/-- Successful lowering uses only physical coordinates in the source support,
even across virtual register permutations and nested coherent controls. -/
theorem compile_fresh (L : Layout sizes) (e : Expr sizes) (out : Compiled sizes)
    (h : compile L e = some out) (p : Pos sizes) (hp : p ∉ e.support) :
    out.gates.Fresh (L p) := by
  induction e generalizing L out with
  | skip =>
    cases Option.some.inj h
    simp [SymbolicNative.Circuit.Fresh]
  | x target =>
    cases Option.some.inj h
    have hne : p ≠ target := by simpa [Expr.support] using hp
    simp [SymbolicNative.Circuit.Fresh, SymbolicNative.Gate.Fresh,
      SymbolicNative.Gate.support, L.injective.ne hne]
  | rz q target =>
    cases Option.some.inj h
    have hne : p ≠ target := by simpa [Expr.support] using hp
    simp [SymbolicNative.Circuit.Fresh, SymbolicNative.Gate.Fresh,
      SymbolicNative.Gate.support, L.injective.ne hne]
  | rrz q target =>
    cases Option.some.inj h
    have hne : p ≠ target := by simpa [Expr.support] using hp
    simp [SymbolicNative.Circuit.Fresh, SymbolicNative.Gate.Fresh,
      SymbolicNative.Gate.support, L.injective.ne hne]
  | lshift x =>
    cases Option.some.inj h
    simp [SymbolicNative.Circuit.Fresh]
  | rshift x =>
    cases Option.some.inj h
    simp [SymbolicNative.Circuit.Fresh]
  | rev x =>
    cases Option.some.inj h
    simp [SymbolicNative.Circuit.Fresh]
  | sr q x =>
    simp only [compile] at h
    split at h
    · rename_i hbound
      cases Option.some.inj h
      exact series_fresh L x q hbound false p hp
    · contradiction
  | srr q x =>
    simp only [compile] at h
    split at h
    · rename_i hbound
      cases Option.some.inj h
      exact series_fresh L x q hbound true p hp
    · contradiction
  | qft x b =>
    simp only [compile] at h
    split at h
    · rename_i hbound
      cases Option.some.inj h
      exact qft_fresh L x b hbound p (by simpa [Expr.support, Expr.register] using hp)
    · contradiction
  | rqft x b =>
    simp only [compile] at h
    split at h
    · rename_i hbound
      cases Option.some.inj h
      apply dagger_fresh
      exact qft_fresh L x b hbound p (by simpa [Expr.support, Expr.register] using hp)
    · contradiction
  | cu control body ih =>
    have hs : p ≠ control ∧ p ∉ body.support := by simpa [Expr.support] using hp
    simp only [compile] at h
    cases hb : compile L body with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      split at h
      · split at h
        · rename_i hf
          cases Option.some.inj h
          apply (SymbolicNative.Circuit.fresh_realize _ _).mp
          rw [SymbolicNative.Circuit.realize_controlAt]
          apply NativeCircuit.controlAt_fresh
          · exact (SymbolicNative.Circuit.fresh_realize _ _).mpr (ih _ _ hb hs.2)
          · exact L.injective.ne hs.1
        · contradiction
      · contradiction
  | seq a b iha ihb =>
    have hs : p ∉ a.support ∧ p ∉ b.support := by simpa [Expr.support] using hp
    simp only [compile] at h
    cases ha : compile L a with
    | none => simp [ha] at h
    | some ca =>
      simp only [ha] at h
      cases hb : compile ca.layoutOut b with
      | none => simp [hb] at h
      | some cb =>
        simp only [hb] at h
        cases Option.some.inj h
        apply (fresh_append _ _ _).mpr
        refine ⟨iha _ _ ha hs.1, ?_⟩
        have hfix : ca.layoutOut p = L p := by
          rw [compile_layout L a ca ha]
          exact congrArg L (a.positionPerm_fixes p hs.1)
        rw [← hfix]
        exact ihb _ _ hb hs.2

end Compiler

/-- Every typed, well-formed expression passes every executable compiler check. -/
theorem Typed.compile_exists {env final : ModeEnv r} {e : Expr sizes}
    (typed : Typed sizes env e final) (wf : e.WellFormed) (L : Layout sizes) :
    ∃ out, Compiler.compile L e = some out := by
  induction typed generalizing L with
  | skip => exact ⟨_, rfl⟩
  | x => exact ⟨_, rfl⟩
  | rz => exact ⟨_, rfl⟩
  | rrz => exact ⟨_, rfl⟩
  | lshift => exact ⟨_, rfl⟩
  | rshift => exact ⟨_, rfl⟩
  | rev => exact ⟨_, rfl⟩
  | @sr env q x b mode bound =>
    have h : q+1 ≤ sizes x := Nat.succ_le_of_lt wf
    exact ⟨⟨Compiler.series L x q h false, L⟩, by simp [Compiler.compile, h]⟩
  | @srr env q x b mode bound =>
    have h : q+1 ≤ sizes x := Nat.succ_le_of_lt wf
    exact ⟨⟨Compiler.series L x q h true, L⟩, by simp [Compiler.compile, h]⟩
  | @qft env x b mode bound =>
    exact ⟨⟨Compiler.qft L x b bound, L⟩, by simp [Compiler.compile, bound]⟩
  | @rqft env x b mode bound =>
    exact ⟨⟨(Compiler.qft L x b bound).dagger, L⟩,
      by simp [Compiler.compile, bound]⟩
  | @cu env p body mode fresh neutral typed ih =>
    obtain ⟨out, ho⟩ := ih wf L
    have hl : out.layoutOut = L := by
      rw [Compiler.compile_layout L body out ho, neutral]
      rfl
    have hf := Compiler.compile_fresh L body out ho p fresh
    exact ⟨⟨out.gates.controlAt (L p) hf, L⟩,
      by simp [Compiler.compile, ho, hl, hf]⟩
  | @seq env middle final a b ta tb iha ihb =>
    obtain ⟨ca, ha⟩ := iha wf.1 L
    obtain ⟨cb, hb⟩ := ihb wf.2 ca.layoutOut
    exact ⟨_, Compiler.compile_seq L a b ca cb ha hb⟩

end VQO.OQASM
