/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Acceptance
public import VQO.OQASM.QFTSoundness
public import VQO.OQASM.Series
public import VQO.OQASM.TypeCheck

/-! # Local domains for exact symbolic execution

These local shape and finite-phase premises permit arbitrary spectator values.
They describe the independent source state, never the emitted native matrix.
-/

@[expose] public section
namespace VQO.OQASM
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

/-- A local domain sufficient for executing every source instruction exactly.
The inverse Fourier constructor checks an actual binary-suffix witness. -/
inductive Ready : Expr sizes → State k sizes → Prop where
  | skip (s) : Ready .skip s
  | x {p s} (normal : ∃ bit phase, s p = .nor bit phase) : Ready (.x p) s
  | rz {q p s} (precision : q ≤ k) : Ready (.rz q p) s
  | rrz {q p s} (precision : q ≤ k) : Ready (.rrz q p) s
  | sr {q x s} (bound : q+1 ≤ sizes x) (precision : q+1 ≤ k) : Ready (.sr q x) s
  | srr {q x s} (bound : q+1 ≤ sizes x) (precision : q+1 ≤ k) : Ready (.srr q x) s
  | lshift (x s) : Ready (.lshift x) s
  | rshift (x s) : Ready (.rshift x) s
  | rev (x s) : Ready (.rev x) s
  | qft {x b s} (bound : b ≤ sizes x) (precision : b < k)
      (normal : ∀ i, ∃ bit phase, s ⟨x,i⟩ = .nor bit phase) : Ready (.qft x b) s
  | rqft {x b s} (bound : b ≤ sizes x) (precision : b < k)
      (fourier : ∀ i, ∃ phase relative, s ⟨x,i⟩ = .phi phase relative)
      (consistent : ∃ bits : Fin (sizes x) → Bool,
        ∀ i, (s ⟨x,i⟩).relative = qftPhase b bits i) : Ready (.rqft x b) s
  | cu {p body s} (normal : ∃ bit phase, s p = .nor bit phase)
      (fresh : p ∉ body.support) (neutral : body.Neutral) (ready : Ready body s) :
      Ready (.cu p body) s
  | seq {a b s} (first : Ready a s) (second : Ready b (a.eval s)) : Ready (.seq a b) s

namespace Ready

/-- Every local domain certificate passes the actual executable lowerer. -/
theorem compile_exists {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : Layout sizes) : ∃ out, Compiler.compile L e = some out := by
  induction ready generalizing L with
  | skip | x | rz | rrz | lshift | rshift | rev => exact ⟨_, rfl⟩
  | @sr q x s bound precision => exact ⟨⟨Compiler.series L x q bound false,L⟩, by simp [Compiler.compile, bound]⟩
  | @srr q x s bound precision => exact ⟨⟨Compiler.series L x q bound true,L⟩, by simp [Compiler.compile, bound]⟩
  | @qft x b s bound precision normal => exact ⟨⟨Compiler.qft L x b bound,L⟩, by simp [Compiler.compile, bound]⟩
  | @rqft x b s bound precision fourier consistent =>
    exact ⟨⟨(Compiler.qft L x b bound).dagger,L⟩, by simp [Compiler.compile, bound]⟩
  | @cu p body s normal fresh neutral ready ih =>
    obtain ⟨out, ho⟩ := ih L
    have hl : out.layoutOut = L := by
      rw [Compiler.compile_layout L body out ho, neutral]
      rfl
    have hf := Compiler.compile_fresh L body out ho p fresh
    exact ⟨⟨out.gates.controlAt (L p) hf,L⟩, by simp [Compiler.compile, ho, hl, hf]⟩
  | @seq a b s first second iha ihb =>
    obtain ⟨ca, ha⟩ := iha L
    obtain ⟨cb, hb⟩ := ihb ca.layoutOut
    exact ⟨_, Compiler.compile_seq L a b ca cb ha hb⟩

/-- Closed exact native execution from local source-state certificates. -/
theorem compile_correct {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : Layout sizes) (out : Compiled sizes)
    (compiled : Compiler.compile L e = some out) :
    out.gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote out.layoutOut (e.eval s) := by
  induction ready generalizing L out with
  | skip =>
    cases Option.some.inj compiled
    exact compile_skip_correct L _
  | x normal =>
    cases Option.some.inj compiled
    obtain ⟨bit,phase,hp⟩ := normal
    exact compile_x_correct L _ _ bit phase hp
  | rz precision =>
    cases Option.some.inj compiled
    exact compile_rz_correct L _ _ _ precision
  | rrz precision =>
    cases Option.some.inj compiled
    exact compile_rrz_correct L _ _ _ precision
  | sr bound precision =>
    simp only [Compiler.compile, dite_eq_left bound, Option.some.injEq] at compiled
    subst out
    exact compile_sr_correct L _ _ bound _ precision
  | srr bound precision =>
    simp only [Compiler.compile, dite_eq_left bound, Option.some.injEq] at compiled
    subst out
    exact compile_srr_correct L _ _ bound _ precision
  | lshift =>
    cases Option.some.inj compiled
    exact compile_lshift_correct L _ _
  | rshift =>
    cases Option.some.inj compiled
    exact compile_rshift_correct L _ _
  | rev =>
    cases Option.some.inj compiled
    exact compile_rev_correct L _ _
  | qft bound precision normal =>
    simp only [Compiler.compile, dite_eq_left bound, Option.some.injEq] at compiled
    subst out
    exact compile_qft_correct L _ _ bound precision _ normal
  | rqft bound precision fourier consistent =>
    simp only [Compiler.compile, dite_eq_left bound, Option.some.injEq] at compiled
    subst out
    obtain ⟨bits, hbits⟩ := consistent
    exact compile_rqft_correct L _ _ bound precision _ fourier bits hbits
  | @cu p body s normal fresh neutral ready ih =>
    obtain ⟨bodyOut, ho⟩ := ready.compile_exists L
    have hl : bodyOut.layoutOut = L := by
      rw [Compiler.compile_layout L body bodyOut ho, neutral]
      rfl
    have hf := Compiler.compile_fresh L body bodyOut ho p fresh
    have he : Compiler.compile L (.cu p body) =
        some ⟨bodyOut.gates.controlAt (L p) hf,L⟩ := by
      simp [Compiler.compile, ho, hl, hf]
    rw [he, Option.some.injEq] at compiled
    subst out
    obtain ⟨bit, phase, hp⟩ := normal
    exact compile_cu_correct L p body bodyOut s bit phase hp hl hf (ih L bodyOut ho)
  | @seq a b s first second iha ihb =>
    obtain ⟨ca, ha⟩ := first.compile_exists L
    obtain ⟨cb, hb⟩ := second.compile_exists ca.layoutOut
    rw [Compiler.compile_seq L a b ca cb ha hb, Option.some.injEq] at compiled
    subst out
    exact compile_seq_correct L a b ca cb s (iha L ca ha) (ihb ca.layoutOut cb hb)

end Ready

namespace Domain

/-- Decode exactly the word used by the independent inverse Fourier evaluator. -/
def decodedBits (s : State k sizes) (x : Fin r) (b : Nat) (i : Fin (sizes x)) : Bool :=
  if i.val < b then State.phaseBit (State.firstRelative s x) i.val
  else State.phaseBit (s ⟨x,i⟩).relative 0

/-- Executable local checks; Fourier acceptance re-encodes the decoded word. -/
def check : (e : Expr sizes) → State k sizes → Bool
  | .skip, _ => true
  | .x p, s => (s p).isNor
  | .rz q _, _ | .rrz q _, _ => decide (q ≤ k)
  | .sr q x, _ | .srr q x, _ => decide (q+1 ≤ sizes x ∧ q+1 ≤ k)
  | .lshift _, _ | .rshift _, _ | .rev _, _ => true
  | .qft x b, s => decide (b ≤ sizes x ∧ b < k) &&
      (List.finRange (sizes x)).all (fun i => (s ⟨x,i⟩).isNor)
  | .rqft x b, s => decide (b ≤ sizes x ∧ b < k) &&
      (List.finRange (sizes x)).all (fun i => !(s ⟨x,i⟩).isNor) &&
      decide (∀ i, (s ⟨x,i⟩).relative = qftPhase b (decodedBits s x b) i)
  | .cu p body, s => (s p).isNor && decide (p ∉ body.support ∧ body.Neutral) && check body s
  | .seq a b, s => check a s && check b (a.eval s)

private theorem nor_of_check (v : Val k) (h : v.isNor = true) :
    ∃ bit phase, v = .nor bit phase := by
  cases v with
  | nor bit phase => exact ⟨bit,phase,rfl⟩
  | phi phase relative => cases h

private theorem phi_of_check (v : Val k) (h : (!v.isNor) = true) :
    ∃ phase relative, v = .phi phase relative := by
  cases v with
  | nor bit phase => cases h
  | phi phase relative => exact ⟨phase,relative,rfl⟩

/-- Successful checks construct local source-domain proofs, with no native premise. -/
theorem check_sound {e : Expr sizes} {s : State k sizes} (h : check e s = true) : Ready e s := by
  induction e generalizing s with
  | skip => exact .skip s
  | x p => exact .x (nor_of_check _ h)
  | rz q p => exact .rz (of_decide_eq_true h)
  | rrz q p => exact .rrz (of_decide_eq_true h)
  | sr q x =>
    obtain ⟨hb,hk⟩ : q+1 ≤ sizes x ∧ q+1 ≤ k := of_decide_eq_true h
    exact .sr hb hk
  | srr q x =>
    obtain ⟨hb,hk⟩ : q+1 ≤ sizes x ∧ q+1 ≤ k := of_decide_eq_true h
    exact .srr hb hk
  | lshift x => exact .lshift x s
  | rshift x => exact .rshift x s
  | rev x => exact .rev x s
  | qft x b =>
    obtain ⟨hb, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨bound, precision⟩ : b ≤ sizes x ∧ b < k := of_decide_eq_true hb
    apply Ready.qft bound precision
    intro i
    exact nor_of_check _ ((List.all_eq_true.mp hn) i (List.mem_finRange i))
  | rqft x b =>
    obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp hb
    obtain ⟨bound, precision⟩ : b ≤ sizes x ∧ b < k := of_decide_eq_true hb
    refine .rqft bound precision (fun i => ?_) ⟨decodedBits s x b, of_decide_eq_true hr⟩
    exact phi_of_check _ ((List.all_eq_true.mp hp) i (List.mem_finRange i))
  | cu p body ih =>
    obtain ⟨hc,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hn,hc⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf,hl⟩ : p ∉ body.support ∧ body.Neutral := of_decide_eq_true hc
    exact .cu (nor_of_check _ hn) hf hl (ih hb)
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact .seq (iha ha) (ihb hb)

/-- Consistent Fourier suffixes decode to their actual source Boolean witness. -/
theorem decodedBits_eq (s : State k sizes) (x : Fin r) (b : Nat) (precision : b < k)
    (bits : Fin (sizes x) → Bool)
    (consistent : ∀ i, (s ⟨x,i⟩).relative = qftPhase b bits i) :
    decodedBits s x b = bits := by
  funext i
  by_cases hi : i.val < b
  · have hn : 0 < sizes x := by omega
    simp only [decodedBits, hi, ite_true, State.firstRelative, dite_eq_left hn]
    rw [consistent]
    exact qftPhase_read_prefix bits i hi precision
  · simp only [decodedBits, hi, ite_false]
    rw [consistent]
    exact qftPhase_read_tail bits i (by omega) (by omega)

/-- The finite local checker accepts every domain certificate. -/
theorem check_complete {e : Expr sizes} {s : State k sizes} (ready : Ready e s) :
    check e s = true := by
  induction ready with
  | skip | lshift | rshift | rev => rfl
  | x normal => obtain ⟨bit,phase,hp⟩ := normal; simp [check, hp, Val.isNor]
  | rz precision | rrz precision => simp [check, precision]
  | sr bound precision | srr bound precision => simp [check, bound, precision]
  | qft bound precision normal =>
    simp only [check, bound, precision, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨bit,phase,hp⟩ := normal i
    simp [hp, Val.isNor]
  | @rqft x b s bound precision fourier consistent =>
    obtain ⟨bits,hbits⟩ := consistent
    have hd := decodedBits_eq s x b precision bits hbits
    simp only [check, bound, precision, and_self, decide_true, Bool.true_and,
      hd, hbits, implies_true, decide_true, Bool.and_true]
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨phase,relative,hp⟩ := fourier i
    simp [hp, Val.isNor]
  | cu normal fresh neutral ready ih =>
    obtain ⟨bit,phase,hp⟩ := normal
    simp [check, hp, Val.isNor, fresh, neutral, ih]
  | seq first second iha ihb => simp [check, iha, ihb]

/-- Checking characterizes exactly this local source domain. -/
theorem check_iff {e : Expr sizes} {s : State k sizes} : check e s = true ↔ Ready e s :=
  ⟨check_sound, check_complete⟩

end Domain
end VQO.OQASM
