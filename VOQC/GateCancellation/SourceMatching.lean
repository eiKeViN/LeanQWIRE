/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.SourceMoves

/-! # Deterministic source-family propagation matchers

Each matcher follows the first gate referencing the relevant wire. Unrelated instructions are
retained as guarded gaps. Runtime matching emits a syntactic source-rule certificate; no complex
matrix is calculated or compared by the executable optimizer.
-/

@[expose] public section
namespace VOQC
open SQIR

def phaseHRule {n} (a : ℚ) (t : Fin n) (input : Circuit n) :
    Option (MoveResult (.phase a t) input) := do
  let m₁ ← nextOn t input
  match hg₁ : m₁.gate with
  | .h q =>
    if hq : q = t then do
      let m₃ ← nextOn t m₁.rest
      match hg₃ : m₃.gate with
      | .cx c v hcv =>
        if hv : v = t then do
          let m₅ ← nextOn t m₃.rest
          match hg₅ : m₅.gate with
          | .h u =>
            if hu : u = t then
              let hct : c ≠ t := by simpa only [hv] using hcv
              some ⟨m₁.before ++ [.h t] ++ m₃.before ++ [.cx c t hct] ++
                  m₅.before ++ [.h t], m₅.rest, by
                have hs := SourceMove.phaseH a c t hct m₁.before m₃.before m₅.before
                  m₅.rest m₁.skipped m₃.skipped m₅.skipped
                simpa only [m₁.reconstruct, hg₁, hq, m₃.reconstruct, hg₃, hv,
                  m₅.reconstruct, hg₅, hu, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
            else none
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

def phaseCRule {n} (a : ℚ) (t : Fin n) (input : Circuit n) :
    Option (MoveResult (.phase a t) input) := do
  let m₁ ← nextOn t input
  match hg₁ : m₁.gate with
  | .cx c v hcv =>
    if hv : v = t then do
      let m₃ ← nextOn t m₁.rest
      match hg₃ : m₃.gate with
      | .phase b u =>
        if hu : u = t then do
          let m₅ ← nextOn t m₃.rest
          match hg₅ : m₅.gate with
          | .cx d w hdw =>
            if hd : d = c then
              if hw : w = t then
                if hc : NoRef c (m₃.before ++ m₅.before) then
                  let hct : c ≠ t := by simpa only [hv] using hcv
                  some ⟨m₁.before ++ [.cx c t hct] ++ m₃.before ++ [.phase b t] ++
                      m₅.before ++ [.cx c t hct], m₅.rest, by
                    have hs := SourceMove.phaseC a b c t hct m₁.before m₃.before m₅.before
                      m₅.rest m₁.skipped m₃.skipped m₅.skipped
                      ((noRef_append _ _ _).mp hc).1 ((noRef_append _ _ _).mp hc).2
                    simpa only [m₁.reconstruct, hg₁, hv, m₃.reconstruct, hg₃, hu,
                      m₅.reconstruct, hg₅, hd, hw, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
                else none
              else none
            else none
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

def phaseControlRule {n} (a : ℚ) (c : Fin n) (input : Circuit n) :
    Option (MoveResult (.phase a c) input) := do
  let m ← nextOn c input
  match hg : m.gate with
  | .cx u t hut =>
    if hu : u = c then
      let hct : c ≠ t := by simpa only [hu] using hut
      some ⟨m.before ++ [.cx c t hct], m.rest, by
        have hs := SourceMove.phaseControl a c t hct m.before m.rest m.skipped
        simpa only [m.reconstruct, hg, hu, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
    else none
  | _ => none

def xTargetRule {n} (t : Fin n) (input : Circuit n) :
    Option (MoveResult (.x t) input) := do
  let m ← nextOn t input
  match hg : m.gate with
  | .cx c v hcv =>
    if hv : v = t then
      let hct : c ≠ t := by simpa only [hv] using hcv
      some ⟨m.before ++ [.cx c t hct], m.rest, by
        have hs := SourceMove.xTarget c t hct m.before m.rest m.skipped
        simpa only [m.reconstruct, hg, hv, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
    else none
  | _ => none

def cnotPhaseRule {n} (c t : Fin n) (hct : c ≠ t) (input : Circuit n) :
    Option (MoveResult (.cx c t hct) input) := do
  let m ← nextOn c input
  match hg : m.gate with
  | .phase a u =>
    if hu : u = c then
      some ⟨[.phase a c], m.before ++ m.rest, by
        have hs := SourceMove.cnotPhase a c t hct m.before m.rest m.skipped
        simpa only [m.reconstruct, hg, hu, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
    else none
  | _ => none

def cnotTargetRule {n} (c t : Fin n) (hct : c ≠ t) (input : Circuit n) :
    Option (MoveResult (.cx c t hct) input) := do
  let m ← nextOn t input
  match hg : m.gate with
  | .cx d v hdv =>
    if hv : v = t then
      if hc : NoRef c m.before then
        let hdt : d ≠ t := by simpa only [hv] using hdv
        some ⟨m.before ++ [.cx d t hdt], m.rest, by
          have hs := SourceMove.cnotTarget c d t hct hdt m.before m.rest m.skipped hc
          simpa only [m.reconstruct, hg, hv, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
      else none
    else none
  | _ => none

def cnotControlRule {n} (c t : Fin n) (hct : c ≠ t) (input : Circuit n) :
    Option (MoveResult (.cx c t hct) input) := do
  let m ← nextOn c input
  match hg : m.gate with
  | .cx v u hvu =>
    if hv : v = c then
      if ht : NoRef t m.before then
        let hcu : c ≠ u := by simpa only [hv] using hvu
        some ⟨m.before ++ [.cx c u hcu], m.rest, by
          have hs := SourceMove.cnotControl c t u hct hcu m.before m.rest m.skipped ht
          simpa only [m.reconstruct, hg, hv, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
      else none
    else none
  | _ => none

def cnotHRule {n} (c t : Fin n) (hct : c ≠ t) (input : Circuit n) :
    Option (MoveResult (.cx c t hct) input) := do
  let m₁ ← nextOn t input
  match hg₁ : m₁.gate with
  | .h v =>
    if hv : v = t then do
      let m₃ ← nextOn t m₁.rest
      match hg₃ : m₃.gate with
      | .cx w u hwu =>
        if hw : w = t then
          if hcu : c ≠ u then
            if hc : NoRef c (m₁.before ++ m₃.before) then do
              let m₅ ← nextOn t m₃.rest
              match hg₅ : m₅.gate with
              | .h z =>
                if hz : z = t then
                  let htu : t ≠ u := by simpa only [hw] using hwu
                  some ⟨m₁.before ++ [.h t] ++ m₃.before ++ [.cx t u htu] ++ [.h t],
                    m₅.before ++ m₅.rest, by
                      have hs := SourceMove.cnotH c t u hct htu hcu
                        m₁.before m₃.before m₅.before m₅.rest m₁.skipped m₃.skipped m₅.skipped
                        ((noRef_append _ _ _).mp hc).1 ((noRef_append _ _ _).mp hc).2
                      simpa only [m₁.reconstruct, hg₁, hv, m₃.reconstruct, hg₃, hw,
                        m₅.reconstruct, hg₅, hz, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
                else none
              | _ => none
            else none
          else none
        else none
      | _ => none
    else none
  | _ => none

def cnotSwapRule {n} (c t : Fin n) (hct : c ≠ t) (input : Circuit n) :
    Option (MoveResult (.cx c t hct) input) := do
  let m₁ ← nextOn t input
  match hg₁ : m₁.gate with
  | .phase a v =>
    if hv : v = t then do
      let m₃ ← nextOn t m₁.rest
      match hg₃ : m₃.gate with
      | .cx w u hwu =>
        if hw : w = c then
          if hu : u = t then
            if hc : NoRef c (m₁.before ++ m₃.before) then do
              let m₅ ← nextOn t m₃.rest
              match hg₅ : m₅.gate with
              | .phase b z =>
                if hz : z = t then
                  some ⟨m₁.before ++ [.phase b t] ++ m₃.before ++ [.cx c t hct] ++ [.phase a t],
                    m₅.before ++ m₅.rest, by
                      have hs := SourceMove.cnotSwap a b c t hct m₁.before m₃.before m₅.before
                        m₅.rest m₁.skipped m₃.skipped m₅.skipped
                        ((noRef_append _ _ _).mp hc).1 ((noRef_append _ _ _).mp hc).2
                      simpa only [m₁.reconstruct, hg₁, hv, m₃.reconstruct, hg₃, hw, hu,
                        m₅.reconstruct, hg₅, hz, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs⟩
                else none
              | _ => none
            else none
          else none
        else none
      | _ => none
    else none
  | _ => none

/-- The complete named rule-family dispatch, in the order of the reference module. -/
def sourceMove {n} (g : Gate n) (input : Circuit n) : Option (MoveResult g input) :=
  match g with
  | .phase a q => (phaseHRule a q input).orElse fun _ =>
      (phaseCRule a q input).orElse fun _ => phaseControlRule a q input
  | .x q => xTargetRule q input
  | .cx c t hct => (cnotPhaseRule c t hct input).orElse fun _ =>
      (cnotTargetRule c t hct input).orElse fun _ =>
      (cnotControlRule c t hct input).orElse fun _ =>
      (cnotHRule c t hct input).orElse fun _ => cnotSwapRule c t hct input
  | _ => none

end VOQC
