/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.BooleanCompilation.Syntax

/-! # Eager Boolean compilation restores its shared scratch space

The correctness theorem allows an arbitrary initial result bit. Only the scratch suffix must be
zero. Conjunction reuses the same deeper workspace for both children, then executes their cleanup
in reverse order. Equality of complete assignments proves that every nontarget position is kept.
-/

@[expose] public section
namespace VOQC.BooleanCompilation

@[simp] theorem Expr.interpret_update {n} (e : Expr n) (f : Nat → Bool) (k : Nat) (v : Bool)
    (h : n ≤ k) : e.interpret (Function.update f k v) = e.interpret f := by
  induction e with
  | const => rfl
  | var q =>
    have hq : q.val ≠ k := by have := q.isLt; omega
    simp [interpret,eval,hq]
  | and a b ih jh => simpa [interpret,eval] using congrArg₂ Bool.and ih jh
  | xor a b ih jh => simpa [interpret,eval] using congrArg₂ Bool.xor ih jh

/-- Initial scratch suffix, including positions outside any eventual finite register. -/
def CleanFrom (j : Nat) (f : Nat → Bool) : Prop := ∀ k,j ≤ k → f k = false

theorem CleanFrom.mono {j k : Nat} {f : Nat → Bool} (h : CleanFrom j f) (hjk : j ≤ k) :
    CleanFrom k f := fun x hx => h x (hjk.trans hx)

theorem CleanFrom.update {j : Nat} {f : Nat → Bool} (h : CleanFrom j f)
    (i : Nat) (v : Bool) (hi : i < j) : CleanFrom j (Function.update f i v) := by
  intro k hk
  have hki : k ≠ i := by omega
  simp [Function.update_of_ne hki,h k hk]

/-- The generated circuit toggles exactly the result bit and restores every scratch bit. -/
theorem compileInstructions_correct {n} (e : Expr n) (f : Nat → Bool) (i j : Nat)
    (hni : n ≤ i) (hij : i < j) (hc : CleanFrom j f) :
    run (compileInstructions e i j) f = Function.update f i (f i ^^ e.interpret f) := by
  induction e generalizing f i j with
  | const b => cases b <;> simp [compileInstructions,run,Instruction.eval,Expr.interpret,Expr.eval]
  | var q => rfl
  | xor a b ih jh =>
    let f₁ := Function.update f i (f i ^^ a.interpret f)
    have hc₁ : CleanFrom j f₁ := hc.update i _ hij
    have ha := ih f i j hni hij hc
    have hb := jh f₁ i j hni hij hc₁
    simp only [compileInstructions,run_append]
    rw [ha]
    change run (compileInstructions b i j) f₁ = _
    rw [hb]
    change Function.update f₁ i (f₁ i ^^ b.interpret f₁) =
      Function.update f i (f i ^^ (a.interpret f ^^ b.interpret f))
    simp [f₁,Expr.interpret_update,hni]
  | and a b ih jh =>
    have hnj : n ≤ j := by omega
    have hnj₁ : n ≤ j+1 := by omega
    have hijne : i ≠ j := by omega
    have hij₁ne : i ≠ j+1 := by omega
    have hjine : j ≠ i := Ne.symm hijne
    have hj₁ine : j+1 ≠ i := Ne.symm hij₁ne
    have hj₁jne : j+1 ≠ j := by omega
    have hjj₁ne : j ≠ j+1 := Ne.symm hj₁jne
    let av := a.interpret f
    let bv := b.interpret f
    let result := f i ^^ (av && bv)
    let f₁ := Function.update f j av
    let f₂ := Function.update f₁ (j+1) bv
    let f₃ := Function.update f₂ i result
    let f₄ := Function.update f₃ (j+1) false
    have hc₀ : CleanFrom (j+2) f := hc.mono (by omega)
    have hc₁ : CleanFrom (j+2) f₁ := hc₀.update j av (by omega)
    have hc₂ : CleanFrom (j+2) f₂ := hc₁.update (j+1) bv (by omega)
    have hc₃ : CleanFrom (j+2) f₃ := hc₂.update i result (by omega)
    have hc₄ : CleanFrom (j+2) f₄ := hc₃.update (j+1) false (by omega)
    have ha : run (compileInstructions a j (j+2)) f = f₁ := by
      rw [ih f j (j+2) hnj (by omega) hc₀]
      simp [f₁,av,hc j (by omega)]
    have hb : run (compileInstructions b (j+1) (j+2)) f₁ = f₂ := by
      rw [jh f₁ (j+1) (j+2) hnj₁ (by omega) hc₁]
      simp [f₂,f₁,bv,Expr.interpret_update,hnj,hc (j+1) (by omega)]
    have hg : Instruction.eval (.ccx j (j+1) i) f₂ = f₃ := by
      simp [Instruction.eval,f₃,f₂,f₁,result,hijne,hij₁ne]
    have hb' : run (compileInstructions b (j+1) (j+2)) f₃ = f₄ := by
      rw [jh f₃ (j+1) (j+2) hnj₁ (by omega) hc₃]
      simp [f₄,f₃,f₂,f₁,bv,Expr.interpret_update,hni,hnj,hnj₁,hj₁ine]
    have ha' : run (compileInstructions a j (j+2)) f₄ = Function.update f₄ j false := by
      rw [ih f₄ j (j+2) hnj (by omega) hc₄]
      simp [f₄,f₃,f₂,f₁,av,Expr.interpret_update,hni,hnj,hnj₁,hjine]
    simp only [compileInstructions,run_append]
    rw [ha,hb]
    change run (compileInstructions a j (j+2))
      (run (compileInstructions b (j+1) (j+2)) (Instruction.eval (.ccx j (j+1) i) f₂)) = _
    rw [hg,hb',ha']
    funext k
    by_cases hki : k = i
    · subst k; simp [f₄,f₃,f₂,f₁,result,av,bv,Expr.interpret,Expr.eval,hijne,hij₁ne]
    · by_cases hkj : k = j
      · subst k; simp [f₄,f₃,f₂,f₁,hjine,hc j (by omega)]
      · by_cases hkj₁ : k = j+1
        · subst k; simp [f₄,f₃,f₂,f₁,hj₁ine,hc (j+1) (by omega)]
        · simp [f₄,f₃,f₂,f₁,hki,hkj,hkj₁]

/-- Every nontarget coordinate is unchanged, including all clean shared ancillas. -/
theorem compileInstructions_other {n} (e : Expr n) (f : Nat → Bool) (i j k : Nat)
    (hni : n ≤ i) (hij : i < j) (hc : CleanFrom j f) (hki : k ≠ i) :
    run (compileInstructions e i j) f k = f k := by
  rw [compileInstructions_correct e f i j hni hij hc]
  simp [hki]

end VOQC.BooleanCompilation
