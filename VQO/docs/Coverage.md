# VQO source correspondence and contract index

Reference: [inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).
The initial implementation covers oracle assembly, classical/Fourier arithmetic, the imperative
front end, oracle examples and PQASM. Choose the owning guide below for exact premises,
proved guarantees, source adaptations and tested scope.

## Source groups and contract owners

Paths are relative to `VQO/` unless stated otherwise. `X/*` includes that group's Lean
implementations and subdirectories; individual paths identify partial or shared responsibilities.

| Source responsibility | Lean home | Canonical contract |
| --- | --- | --- |
| `BasicUtility.v`, `MathSpec.v` responsibilities used by VQO | Existing Mathlib/SQIR and `OQASM/{Phase,FourierArithmetic}` | [Finite phases and words](OQASM.md#source-state-and-execution); foundations are reused rather than copied wholesale. |
| `OQASM.v`, `OQASMProof.v` | `OQASM/*` | [Source state, typing, invariants, inverse and actual native lowering](OQASM.md) |
| `CLArith.v` | `CLArith/*`; reused `OQASM/{Reversible,ReversibleNative}` | [Arithmetic formulas, workspace/native contracts and source adaptations](ClassicalArithmetic.md) |
| `RZArith.v` | `RZArith/*` | [Word conventions, arithmetic guarantees and literal source issues](FourierArithmetic.md) |
| `OQIMP.v` | `OQIMP/*` | [Execution, compiler branches and program-assembly refinements](ImperativeCompilation.md) |
| `OracleExample.v` | `OracleExample/*` | [Source examples and extraction boundaries](ImperativeCompilation.md#example-and-extraction-boundaries) |
| `ExtrOQASM.v` | `Extraction`, existing `SQIR.Shor.SymbolicNative`, `OQIMP/Native`, `OracleExample/Compilation` and `scripts/vqo/` | [Checked actual-native extraction](ImperativeCompilation.md#compiler-and-program-assembly), reusing [OQASM lowering](OQASM.md#native-compiler-and-final-theorem) |
| `PQASM.v` | `PQASM/*` | [Had-prefix typing, local execution domain, native proofs and the three source constructions](PQASM.md) |
| `Testing.v`, `ArithTesting.v` | Repository `Tests/VQO/*` and `scripts/vqo/` | [Lean regression responsibilities](../../Tests/VQO/docs/Coverage.md) and [independent actual-output checks](Validation.md) |

These groups express maintenance ownership and reuse, not independent dependency layers.
OQASM's reversible/native bridges serve classical arithmetic, and its local-domain/Hadamard
bridges serve PQASM. The consumer guides link to these shared implementations.
The [public aggregate](../../VQO.lean) selects the group facades.

## Scope and evidence

`Completed` records the initial implementation stage defined in the [project overview](../../README.md#overview).
Each capability's guide distinguishes universal proofs, independently checked instances and
literal rejected or incorrect source behavior. Auxiliary Coq proof scripts are not standalone
APIs, and source conjectures/property tests do not become universal theorems by being transported.
Source correspondence is reviewed; there is no machine-checked Coq-to-Lean equivalence theorem.

`Estimate.v` is outside the pinned `_CoqProject` default build and this initial scope. Generated
OCaml/QASM experiment files are outputs rather than additional proof libraries. Current check
procedures belong in [validation](Validation.md); dated evidence belongs in
[project history](../../docs/history/README.md).
