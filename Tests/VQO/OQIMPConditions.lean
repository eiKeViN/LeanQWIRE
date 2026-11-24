/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQIMP.VerifiedConditions

/-! # Actual condition compilation and arbitrary-history correspondence -/

namespace Tests.VQO.OQIMPConditions
open VQO.OQIMP

private def histories (r : CStore) (old : List Bits) : Store :=
  r.map fun (k, v) => (k, v :: old)

private theorem history_head (r : CStore) (old : List Bits) (key : QVar × Nat) :
    (FMap.find key (histories r old)).bind List.head? = FMap.find key r := by
  induction r with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨k, v⟩
      simp only [histories] at ih
      by_cases hk : key = k <;> simp [histories, FMap.find, hk, ih]

private theorem histories_agree (env : BEnv) (r : CStore) (old : List Bits) :
    ClassicalAgreement env r (histories r old) := by
  intro x t i _ _
  exact history_head r old (x, i)

private def env : BEnv :=
  [(.g 0, .nor .c .nat), (.g 1, .nor .c .nat), (.g 2, .array .c .nat 2),
   (.g 3, .nor .q .nat)]
private def store : CStore :=
  [((.g 0, 0), natToBits 3), ((.g 1, 0), natToBits 6),
   ((.g 2, 0), natToBits 3), ((.g 2, 1), natToBits 6)]
private def smap : QVar → Nat := fun _ => 2
private def vmap : (QVar × Nat) → Nat := fun _ => 4
private def x : CFac := .nor (.var (.g 0))
private def y : CFac := .nor (.var (.g 1))
private def arrayZero : CFac := .index (.g 2) (.num .nat (natToBits 0))

-- The general proof applies with any number of arbitrary older history values.
example (old : List Bits) (flag : Flag) (sn : Nat) :
    compileCExp 3 smap vmap env flag store 7 8 sn (.lt x y) =
      (semCExp smap env 3 (histories store old) (.lt x y)).map
        (fun v => match v with | .error => .error | .value b => .value (none, sn, some b)) := by
  apply compileCExp_classical_compare_sem false 3 smap vmap env flag store
    (histories store old) 7 8 sn x y .nat (natToBits 3) (natToBits 6) (.g 0, 0) (.g 1, 0)
  · exact histories_agree env store old
  all_goals rfl

-- Alias optimization is proved from lookup determinism, including array slots.
example (old : List Bits) (flag : Flag) (sn : Nat) :
    compileCExp 3 smap vmap env flag store 7 8 sn (.eq arrayZero arrayZero) =
      some (.value (none, sn, some true)) := by
  simpa using compileCExp_classical_compare true 3 smap vmap env flag store
    (histories store old) 7 8 sn arrayZero arrayZero .nat (natToBits 3) (natToBits 3)
    (.g 2, 0) (.g 2, 0) (histories_agree env store old) rfl rfl rfl rfl rfl rfl

example (old : List Bits) (flag : Flag) (sn : Nat) :
    compileCExp 3 smap vmap env flag store 7 8 sn (.isEven y) =
      (semCExp smap env 3 (histories store old) (.isEven y)).map
        (fun v => match v with | .error => .error | .value b => .value (none, sn, some b)) := by
  exact compileCExp_classical_isEven_sem 3 smap vmap env flag store
    (histories store old) 7 8 sn y (natToBits 6) (histories_agree env store old) rfl rfl

-- The all-outcomes theorem also covers absent reads and explicit bounds errors.
example (flag : Flag) (sn : Nat) :
    compileCExp 3 smap vmap env flag [] 7 8 sn (.isEven x) =
      (semCExp smap env 3 [] (.isEven x)).map
        (fun v => match v with | .error => .error | .value b => .value (none, sn, some b)) := by
  exact compileCExp_classical_isEven_all 3 smap vmap env flag [] [] 7 8 sn x
    (histories_agree env [] []) rfl

example (old : List Bits) (flag : Flag) (sn : Nat) :
    compileCExp 3 smap vmap env flag store 7 8 sn
      (.isEven (.index (.g 2) (.num .nat (natToBits 2)))) =
      (semCExp smap env 3 (histories store old)
        (.isEven (.index (.g 2) (.num .nat (natToBits 2))))).map
        (fun v => match v with | .error => .error | .value b => .value (none, sn, some b)) := by
  exact compileCExp_classical_isEven_all 3 smap vmap env flag store
    (histories store old) 7 8 sn _ (histories_agree env store old) rfl

example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9 (.lt x y) =
    some (.value (none, 9, some true)) := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9 (.eq x y) =
    some (.value (none, 9, some false)) := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9 (.lt x x) =
    some (.value (none, 9, some false)) := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9 (.eq x x) =
    some (.value (none, 9, some true)) := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9 (.isEven x) =
    some (.value (none, 9, some false)) := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9 (.isEven y) =
    some (.value (none, 9, some true)) := rfl

example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9
    (.isEven (.nor (.var (.g 3)))) = none := by
  exact compileCExp_quantum_isEven 3 smap vmap env flag store 7 8 9 _ .nat rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9
    (.eq x (.nor (.num .nat (natToBits 3)))) = none := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag store 7 8 9
    (.lt (.index (.g 2) (.num .nat (natToBits 2))) y) = some .error := rfl
example (flag : Flag) : compileCExp 3 smap vmap env flag [] 7 8 9 (.lt x y) = none := rfl

end Tests.VQO.OQIMPConditions
