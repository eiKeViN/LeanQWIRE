module

public import VQO.OQIMP.Native
public import VQO.OracleExample.Compilation
public import VQO.CLArith
public import VQO.RZArith

/-! # Actual native extraction entry points

The source alternate gate-set adapter is represented by the existing exact
U3/CNOT compiler. Arithmetic constructors, checked raw recipes, whole-program
entry points and oracle adapters share that compiler. Commands and literal
source/refinement boundaries are documented in `docs/contracts/ImperativeCompilation.md`.
-/
