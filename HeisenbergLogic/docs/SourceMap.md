# Heisenberg logic source map

The pinned reference is
[`inQWIRE/Heisenberg-Logic@1eee6d7faa7b1d3363974850533998b19592b7e3`](https://github.com/inQWIRE/Heisenberg-Logic/tree/1eee6d7faa7b1d3363974850533998b19592b7e3).
This map covers the first implementation package, rather than the complete upstream library.
Lean paths below are relative to `HeisenbergLogic/` unless an owning component is named.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `Predicates.v`: Pauli atoms, strings and operator interpretation | `Pauli/*` | [Operators](Contracts.md#operators-and-conventions) | Intrinsic string width; tensor-local matrices reuse SQIR and Physlib. |
| `HoareHeisenbergLogic.v`: `prog` and `translate_prog`; `Preamble.v`: indexed gate placement | Reuses `SQIR/Syntax/Basic.lean` and `SQIR/UnitarySem/Basic.lean` | [Circuit domain](Contracts.md#circuit-domain-and-source-boundaries) | Bounded operands and distinct CNOT positions replace the source's identity fallback on invalid operands. |
| `HoareHeisenbergLogic.v`: H/S/T/CNOT operator rules | `Conjugation.lean` | [Gate rules](Contracts.md#gate-rules) | Exact forward intertwining; T outputs linear combinations of Paulis. |
| `HoareHeisenbergLogic.v`: satisfaction, triples and sound algebraic/composition rules | `Logic.lean` | [Logical guarantees](Contracts.md#logical-guarantees) | Algebraic rules use a stronger intertwining judgment; no unrestricted converse from eigenstate triples. |
| `examples_and_benchmarks/Examples.v`, `Benchmark_GHZ.v`, `Benchmark_T_gate_repeat.v`: Bell/GHZ and T reasoning | `Examples.lean`; reuses `SQIR/Examples/GHZ.lean` | [Examples](Contracts.md#examples) | Selected explicit stabilizer examples, with existing actual SQIR circuit semantics; no benchmark or complete example-suite parity. |

`Pauli/*` denotes Lean implementation files under that directory, excluding documentation and
the sibling facade. Physlib's gate matrices and the existing local-unitary infrastructure keep
their original maintenance homes. The upstream `QuantumLib-fork/` is not copied.

Excluded from this package are the complete predicate/type syntax, reverse-completeness
development, measurement and classical control, normalization, separability, pivot rules,
reflective automation, and the remaining graph-state, Toffoli and error-correction examples.
This responsibility map records mathematical correspondence; it is not a machine-checked
Coq-to-Lean equivalence or a claim to reproduce every source theorem.
