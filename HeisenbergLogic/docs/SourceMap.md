# Heisenberg logic source map

The pinned reference is
[`inQWIRE/Heisenberg-Logic@1eee6d7faa7b1d3363974850533998b19592b7e3`](https://github.com/inQWIRE/Heisenberg-Logic/tree/1eee6d7faa7b1d3363974850533998b19592b7e3).
This map covers the semantic core, executable additive propagation and phase-aware generator
normalization and measured classical-quantum programs, rather than the complete upstream library.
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
| `Normalization.v`: `CB`, `CBmult`, `CBtoC`, `TTypeB`, `gMulTB` | `Stabilizer/Row.lean`; reuses existing word products and exact coefficients | [Phase-aware rows](contracts/Stabilizer.md#client-representations-and-ownership) | Project-local finite phase/word representation, with exact matrix and additive-assertion bridges. |
| `Normalization.v`: elementary row products and `normalize_PauliMult_listT_chain_Permutation` | `Stabilizer/Tableau.lean`, `Stabilizer/Normalization.lean` | [Row operations](contracts/Stabilizer.md#row-operations-and-source-sweep) | Fixed row counts and valid row indices; direct preservation of the complete common +1 space. |
| `loop_j_return_QPLB`, `loop_replaceTB_XY`, `loop_replaceTB_Z`, `loop_normalizationB`, `pivots_normalizeB`, `normalizeB` | `Stabilizer/Normalization.lean` | [Source sweep and output order](contracts/Stabilizer.md#row-operations-and-source-sweep) | Same pivot priority, left-product clearing and phase-ignoring word order; typed wire/row metadata replaces unchecked indices. |
| `PivotRule.v`: `FirstColInv`, `FirstQubitNormalized_out`, `pivots_normalize_first_qubit_ok` | `Stabilizer/Structure.lean`; reuses `Stabilizer/Certificate.lean` | [First-wire structural guarantees](contracts/Stabilizer.md#checked-forms-client-bridges-and-contradictions) | Universal checker success, cyclic starts and annotated-output form; typed indices remove unchecked length bookkeeping. |
| `HoareHeisenbergLogic.v`: `normalization_admissible` and variants | `Stabilizer/Certificate.lean` | [Symbolic clients](contracts/Stabilizer.md#checked-forms-client-bridges-and-contradictions) | Checked phase-only monomial decoding and exact `TripleAll` postcondition transport. |
| Bell/GHZ normalization clients | `Stabilizer/Examples.lean`; reuses actual `Symbolic.forward` and SQIR GHZ circuits | [Examples](contracts/Stabilizer.md#examples-and-independent-evidence) | Exact computed normalized generators and independent small-register checks. |
| `Measurement.v`: classical registers, `cpred`, evaluation and register support | `Measurement/Classical.lean` | [Stores and outcomes](contracts/Measurement.md#stores-outcomes-and-execution) | Option-valued lookup functions retain absence; arbitrary stores have no finite-map invariant. |
| `Measurement.v`: measured programs and classical-quantum branch execution | `Measurement/Program.lean`; reuses actual SQIR circuit matrices and projectors | [Execution](contracts/Measurement.md#stores-outcomes-and-execution) | Both unnormalized outcomes remain present, with source true mapped to SQIR computational bit false; executable paths have a denotation bridge. |
| `Measurement.v`: `apply_MEAS'` and generator measurement rules | `Measurement/Projector.lean`, `Measurement/Update.lean`; reuses existing row products | [Generator updates](contracts/Measurement.md#projectors-and-generator-updates) | One measured-column clearing replaces the full cyclic sweep; an empty input also gains the sound outcome row. Projected-input satisfaction is proved. |
| `Measurement.v`: branch satisfaction, unitary/sequence/conditional rules and `MEAS_RULE` | `Measurement/Logic.lean` | [Branch Hoare rules](contracts/Measurement.md#branch-assertions-and-hoare-rules) | Zero-vector branch vacuity, witnessed disjunction and fresh classical-destination premise are explicit. |
| `Predicates.v`: `Predicate`, `Cap`, `Cup`, `Sep`; semantic implication and structural rules | `Predicate/*` | [Structured predicates](contracts/Predicates.md#predicate-forms-and-wire-partitions) | Operator atoms, intrinsic wire partitions, exact tensor/reindexing transport and bridges to the existing triple interfaces. |
| `Predicates.v`: well-formed observables; `HoareHeisenbergLogic.v`: `Eigenvector_Heisenberg_semantics` | `WellFormed.lean`; reuses `Pauli/Trace.lean` | [Restricted reverse semantics](contracts/Predicates.md#well-formedness-and-reverse-semantics) | Semantic Hermitian involutions and trace premises; a Frobenius-trace proof replaces source spectral bookkeeping. |
| `Separability.v`: binary check matrices, symplectic commutation and independent families | `Stabilizer/Binary.lean`; reuses Mathlib `ZMod` and linear independence | [Binary coordinates](contracts/StabilizerSpaces.md#binary-coordinates-and-phases) | Intrinsic coordinate equivalence, exact matrix signs and finite independence/commutation certificates. |
| `Separability.v`: `projectorListT`, `dimension_stabilizeByListT` | `Stabilizer/Dimension.lean` | [Actual fixed-space dimension](contracts/StabilizerSpaces.md#the-actual-common-fixed-space) | Product projector, trace expansion and Mathlib projection trace; binary independence discharges trace cancellation. |
| `HoareHeisenbergLogic.v`: `separability_proof_n` and partitioned predicate semantics | `Separability/Product.lean`, `Predicate/Product.lean` | [Pure product characterization](contracts/StabilizerSpaces.md#actual-partitioned-product-vectors) | Per-block full independent real-sign commuting families replace the global padded-family premise packaging. |

`Pauli/*` denotes Lean implementation files under that directory, excluding documentation and
the sibling facade. Physlib's gate matrices and the existing local-unitary infrastructure keep
their original maintenance homes. The upstream `QuantumLib-fork/` is not copied.

The older `Automation.v` single-term helper's T branch is not used as a general transport
rule: its nonadditive correctness domain excludes T. The supported T implementation corresponds
to additive propagation. `Normalization.v` performs stabilizer-generator/pivot elimination;
collecting additive terms is separate from the generator-normalization layer above.

Excluded are coefficient division, the remaining measurement automation and source tactics,
and graph-state, Toffoli and error-correction examples.
This responsibility map records mathematical correspondence; it is not a machine-checked
Coq-to-Lean equivalence or a claim to reproduce every source theorem.
