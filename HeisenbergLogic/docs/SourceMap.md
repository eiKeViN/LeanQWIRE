# Heisenberg logic source map

The pinned reference is
[`inQWIRE/Heisenberg-Logic@1eee6d7faa7b1d3363974850533998b19592b7e3`](https://github.com/inQWIRE/Heisenberg-Logic/tree/1eee6d7faa7b1d3363974850533998b19592b7e3).
This map covers the semantic core and executable additive-propagation packages, rather than
the complete upstream library.
Lean paths below are relative to `HeisenbergLogic/` unless an owning component is named.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `Predicates.v`: Pauli atoms, strings, multiplication and operator interpretation | `Pauli/*` | [Operators](Contracts.md#operators-and-conventions), [signed products](contracts/Symbolic.md#exact-coefficients-and-assertions) | Intrinsic string width; tensor-local matrices reuse SQIR and Physlib; scalar phases are retained. |
| `HoareHeisenbergLogic.v`: `prog` and `translate_prog`; `Preamble.v`: indexed gate placement | Reuses `SQIR/Syntax/Basic.lean` and `SQIR/UnitarySem/Basic.lean` | [Circuit domain](Contracts.md#circuit-domain-and-source-boundaries) | Bounded operands and distinct CNOT positions replace the source's identity fallback on invalid operands. |
| `HoareHeisenbergLogic.v`: H/S/T/CNOT operator rules | `Conjugation.lean` | [Gate rules](Contracts.md#gate-rules) | Exact forward intertwining; T outputs linear combinations of Paulis. |
| `HoareHeisenbergLogic.v`: satisfaction, triples and sound algebraic/composition rules | `Logic.lean` | [Logical guarantees](Contracts.md#logical-guarantees) | Algebraic rules use a stronger intertwining judgment; no unrestricted converse from eigenstate triples. |
| `examples_and_benchmarks/Examples.v`, `Benchmark_GHZ.v`, `Benchmark_T_gate_repeat.v`: Bell/GHZ and T reasoning | `Examples.lean`; reuses `SQIR/Examples/GHZ.lean` | [Examples](Contracts.md#examples) | Selected explicit stabilizer examples, with existing actual SQIR circuit semantics; no benchmark or complete example-suite parity. |
| `ReflexiveAutomation.v`: `QC`, `QC2C`, exact coefficient addition/multiplication/negation | `Symbolic/Coefficient.lean` | [Exact coefficients](contracts/Symbolic.md#exact-coefficients-and-assertions) | Reuses Mathlib quadratic algebras in a √2 basis; source coordinates use 1/√2. |
| `Predicates.v`: `TType`, `AType`, `gMulT`, `gMulA`, `gScaleA`, `translateA`; `ReflexiveAutomation.v`: `QT_QA_plus`, `QA_plus`, `QA_reduce` | `Symbolic/Assertion.lean`; reuses `Pauli/Product.lean` | [Additive assertions](contracts/Symbolic.md#exact-coefficients-and-assertions) | Typed-width lists, exact coefficient arithmetic, signed products and denotation-preserving term collection. |
| `ReflexiveAutomation.v`: `H_P/S_P/T_P/CNOT_P`, their additive lifts, `prog_A/prog_A_correct` and executable `*_PQ/*_AQ/prog_AQ/compute_PCQ` | `Symbolic/Propagation.lean` | [Supported propagation and checking](contracts/Symbolic.md#supported-circuits-and-soundness) | Uses actual SQIR syntax and returns failure on unsupported rational phases; successful results have an intertwining theorem. |
| GHZ and repeated-T automatic reasoning responsibilities | `Symbolic/Examples.lean`; reuses `SQIR/Examples/GHZ.lean` | [Computed examples](contracts/Symbolic.md#computed-examples-and-evidence) | Exact computed assertions, with finite independent small-register output checks. |

`Pauli/*` denotes Lean implementation files under that directory, excluding documentation and
the sibling facade. Physlib's gate matrices and the existing local-unitary infrastructure keep
their original maintenance homes. The upstream `QuantumLib-fork/` is not copied.

The older `Automation.v` single-term helper's T branch is not used as a general transport
rule: its nonadditive correctness domain excludes T. The supported T implementation corresponds
to additive propagation. `Normalization.v` performs stabilizer-generator/pivot elimination;
collecting additive terms does not implement that responsibility.

Excluded are the complete Cap/Cup/Sep predicate language, reverse completeness, coefficient
division, measurement and classical control, stabilizer-generator normalization, separability,
pivot rules, the remaining source tactics, and graph-state, Toffoli and error-correction examples.
This responsibility map records mathematical correspondence; it is not a machine-checked
Coq-to-Lean equivalence or a claim to reproduce every source theorem.
