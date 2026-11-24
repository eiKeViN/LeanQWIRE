# VQO source map

Reference: [inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).
The included scope covers oracle assembly, classical/Fourier arithmetic, the imperative
front end, oracle examples and PQASM. This page owns upstream responsibilities and their
Lean maintenance homes; [contracts](Contracts.md) owns the guarantee reading path.

## Source groups

Lean paths are relative to `VQO/` unless a full project path is given. `X/*` denotes Lean
implementation files in that directory and its subdirectories, excluding documentation and
the sibling facade. Explicit files identify partial correspondences or reused infrastructure.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `BasicUtility.v`, `MathSpec.v` responsibilities used by VQO | Existing Mathlib/SQIR; `OQASM/Phase.lean`, `OQASM/FourierArithmetic.lean` | [Finite phases and words](contracts/OQASM.md#source-state-and-execution) | Reuse foundations rather than copy the source helpers wholesale. |
| `OQASM.v`, `OQASMProof.v` | `OQASM/*` | [State, typing, invariants, inverse and native lowering](contracts/OQASM.md) | Bounded coordinates, finite phases, exact layout neutrality and explicit compiler precision premises. |
| `CLArith.v` | `CLArith/*`; reused `OQASM/Reversible.lean`, `OQASM/ReversibleNative.lean` | [Classical arithmetic](contracts/ClassicalArithmetic.md) | Actual reversible/native bridges; [physical arithmetic adaptations](contracts/ClassicalArithmetic.md#physical-arithmetic-adaptations). |
| `RZArith.v` | `RZArith/*`; [detailed responsibilities](#fourier-arithmetic-responsibilities) | [Fourier arithmetic](contracts/FourierArithmetic.md) | Literal raw recipes, explicit endian conventions, checked bounds/modes and preserved [source issues](contracts/FourierArithmetic.md#literal-source-issues). |
| `OQIMP.v` | `OQIMP/*`; [detailed responsibilities](#imperative-and-oracle-responsibilities) | [Imperative execution and compilation](contracts/ImperativeCompilation.md) | Literal APIs remain separate from named executable program-assembly refinements. |
| `OracleExample.v` | `OracleExample/*`; [detailed responsibilities](#imperative-and-oracle-responsibilities) | [Example and extraction boundaries](contracts/ImperativeCompilation.md#example-and-extraction-boundaries) | Source example entry failures and valid demonstration schemas remain distinct. |
| `ExtrOQASM.v` | `Extraction.lean`; reused `SQIR/Shor/ExtrShor/SymbolicNative.lean`, `OQIMP/Native.lean`, `OracleExample/Compilation.lean`, `scripts/vqo/` | [Checked actual-native extraction](contracts/ImperativeCompilation.md#compiler-and-program-assembly) | Reuse [OQASM lowering](contracts/OQASM.md#native-compiler-and-final-theorem); source metadata and executable assembly repairs are separate adaptations. |
| `PQASM.v` | `PQASM/*`; reused `OQASM/Domain.lean`, `OQASM/Hadamard.lean`; [detailed responsibilities](#pqasm-responsibilities) | [Had-prefix rules and native execution domains](contracts/PQASM.md) | Literal source typing and three constructions are retained; local-domain/native proofs add explicit physical premises. |
| `Testing.v`, `ArithTesting.v` | `Tests/VQO/*`, `scripts/vqo/` | [Regression responsibilities](../../Tests/VQO/docs/Coverage.md), [independent checks](Validation.md) | Deterministic regressions and actual-output fixtures replace source test-generation plumbing; conjectures/property tests are not universal theorems. |

These groups express maintenance ownership and reuse, not independent dependency layers.
OQASM's reversible/native bridges serve classical arithmetic, and its local-domain/Hadamard
bridges serve PQASM. The consumer contracts link to these shared implementations.
The [public aggregate](../../VQO.lean) selects the group facades.

## Fourier arithmetic responsibilities

The following rows refine `RZArith.v`; source line ranges refer to the pinned reference above.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| Constant/full variable add/sub and normal wrappers (41–55, 2950–2957, 2990–4435) | `RZArith/Word.lean`, `RZArith/Constant.lean`, `RZArith/Variable.lean` | [Words, phases and compilation](contracts/FourierArithmetic.md#words-phases-and-compilation), [arithmetic guarantees](contracts/FourierArithmetic.md#arithmetic-guarantees) | Source rotations, finite-word arithmetic, endian bridges and structural contracts. |
| High-bit comparisons and Fourier flag extraction (57–66, proofs through 1012) | `RZArith/Compare.lean`, `RZArith/Arithmetic.lean` | [Signed and truncated arithmetic](contracts/FourierArithmetic.md#signed-and-truncated-arithmetic) | Sign-bit extraction and its signed-range interpretation. |
| Modular addition, flag cleanup and multiplication (69–128, proofs through 2890) | `RZArith/Modular.lean`, `RZArith/ModularMultiply.lean`, `RZArith/WeightedSum.lean` | [Arithmetic guarantees](contracts/FourierArithmetic.md#arithmetic-guarantees) | Literal Fourier constructions and modular arithmetic. |
| Natural/fixed-point products and add/multiply benchmarks (2892–2987, 4512–4550) | `RZArith/Products.lean` | [Arithmetic guarantees](contracts/FourierArithmetic.md#arithmetic-guarantees), [literal source issues](contracts/FourierArithmetic.md#literal-source-issues) | Literal loops, shifts, copies and uncomputation. |
| Constant/full comparison, remainder/division wrappers (4436–4508) | `RZArith/Division.lean`, `RZArith/Raw.lean` | [Arithmetic guarantees](contracts/FourierArithmetic.md#arithmetic-guarantees), [literal source issues](contracts/FourierArithmetic.md#literal-source-issues) | Checked constructions, including rejection of invalid source endpoints. |
| Partial-QFT arithmetic and approximate division (4556–4666) | `RZArith/Approximate.lean` | [Signed and truncated arithmetic](contracts/FourierArithmetic.md#signed-and-truncated-arithmetic) | Literal retained-prefix construction and checked operands. |
| `exp_scope`, type/state/frame proof helpers | Reused `OQASM/*`; `RZArith/Word.lean`, `RZArith/Checked.lean`, `RZArith/ConstantStructural.lean`, `RZArith/ModularStructural.lean`, `RZArith/ModularMultiplyStructural.lean` | [Words, phases and compilation](contracts/FourierArithmetic.md#words-phases-and-compilation) | OQASM support, exact whole-state updates, inference and existing invariant/inverse theorems. |
| `vars_for_*`, `avs_for_*`, `*_out`, `real_*`, `trans_*` | Corresponding `RZArith/*` constructor; `RZArith/Raw.lean`, `RZArith/RawModular.lean`, `RZArith/Checked.lean` | [Words, phases and compilation](contracts/FourierArithmetic.md#words-phases-and-compilation), [literal source issues](contracts/FourierArithmetic.md#literal-source-issues) | Explicit finite schemas/layouts, checked elaboration and actual native compilation. Source allocation inconsistencies are retained as rejected cases. |

## Imperative and oracle responsibilities

The following rows refine `OQIMP.v`, `OracleExample.v` and extraction/testing responsibilities.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| Tagged global/local variables; C/Q modes; scalar/array types; all twelve operators; expressions/functions/programs | `OQIMP/Syntax.lean` | [Values, stores and execution](contracts/ImperativeCompilation.md#values-stores-and-execution), [proof contracts](contracts/ImperativeCompilation.md#proof-contracts) | Source syntax and accepted/rejected cases remain explicit. |
| Finite stores, histories, environment generation and initialization | `OQIMP/Store.lean`, `OQIMP/Typing.lean` | [Values, stores and execution](contracts/ImperativeCompilation.md#values-stores-and-execution) | Finite-map APIs and ordinary Lean equality replace ordered-map/equality/update proof plumbing. |
| Type inference, subtyping and statement/function/program checking | `OQIMP/Typing.lean` | [Values, stores and execution](contracts/ImperativeCompilation.md#values-stores-and-execution), [proof contracts](contracts/ImperativeCompilation.md#proof-contracts) | Acceptance alone is not type safety or compiler completeness. |
| Unbounded bit functions, explicit finite cuts, source value evaluation and classical partial evaluation | `OQIMP/Values.lean`, `OQIMP/Evaluation.lean`, `OQIMP/PartialEvaluation.lean` | [Values, stores and execution](contracts/ImperativeCompilation.md#values-stores-and-execution) | Preserve distinct missing-data and source-error outcomes. |
| Source statement/loop/program relations and executable interpreters | `OQIMP/Semantics.lean` | [Values, stores and execution](contracts/ImperativeCompilation.md#values-stores-and-execution) | Literal/corrected binary evaluators and explicit interpreter fuel remain separate. |
| Actual classical MAJ/UMA circuits and both arithmetic compiler flags | `OQIMP/RawClassical.lean`, `OQIMP/Arithmetic.lean` | [Compiler and program assembly](contracts/ImperativeCompilation.md#compiler-and-program-assembly), [proof contracts](contracts/ImperativeCompilation.md#proof-contracts) | Emit actual classical or Fourier syntax rather than abstract arithmetic nodes. |
| Comparison construction, constant condition evaluation and statement compilation | `OQIMP/Conditions.lean`, `OQIMP/Compiler.lean` | [Compiler and program assembly](contracts/ImperativeCompilation.md#compiler-and-program-assembly), [proof contracts](contracts/ImperativeCompilation.md#proof-contracts) | Conditions use the source classical comparator under both flags; guards cover selected defects. |
| Function maps, allocation, program construction and actual native lowering | `OQIMP/Layout.lean`, `OQIMP/Program.lean`, `OQIMP/Native.lean` | [Compiler and program assembly](contracts/ImperativeCompilation.md#compiler-and-program-assembly) | Source allocation tables become explicit finite schemas and bijective layouts; named executable wrappers repair program assembly. |
| Arithmetic/condition correctness interfaces | `OQIMP/Verified*.lean`, `OQIMP/ClassicalEvaluation.lean`, `OQIMP/ClassicalCorrespondence.lean` | [Proof contracts](contracts/ImperativeCompilation.md#proof-contracts) | Branch-specific correctness interfaces retain their premises. |
| SHA initialization constants, ChaCha quarter/double/core rounds, collision recipe, Taylor/power and division examples | `OracleExample/*` | [Example and extraction boundaries](contracts/ImperativeCompilation.md#example-and-extraction-boundaries) | Explicit Pi/4 input; literal rejected entry points and valid schemas remain separate. |
| Alternate extraction gate-set responsibility | Reused `OQASM/Compiler.lean`, `OQIMP/Native.lean`, `OracleExample/Compilation.lean`; `Extraction.lean` | [Compiler and program assembly](contracts/ImperativeCompilation.md#compiler-and-program-assembly) | Existing exact OQASM compiler supplies actual native lowering. |
| Source semantic/property-test responsibilities | `Tests/VQO/OQIMP*.lean`, `Tests/VQO/OracleExamples.lean`, `scripts/vqo/` | [Regression responsibilities](../../Tests/VQO/docs/Coverage.md), [independent checks](Validation.md#imperative-compilation-and-oracles) | Deterministic regressions and actual-output checks; no claim of recorded successful source test runs. |

## PQASM responsibilities

The following rows refine `PQASM.v`, whose pinned source defines the extension and three
constructions without correctness lemmas. Lean adds the proof contracts linked here.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `pexp` | `PQASM/Syntax.lean` | [PQASM representations and typing](contracts/PQASM.md#source-typing-and-invariants) | Embedded OQASM, H and sequencing over bounded logical coordinates. |
| `inv_pexp` | `PQASM/Syntax.lean`, `PQASM/Examples.lean` | [Native lowering and execution domain](contracts/PQASM.md#native-lowering-and-execution-domain) | Reverse order, invert embedded instructions, retain H; syntactic inverse is involutive. |
| `pexp_sem` | `PQASM/Syntax.lean` | [Native lowering and execution domain](contracts/PQASM.md#native-lowering-and-execution-domain) | Independent symbolic execution, including the literal `State.hadamard` rule. |
| `well_typed_pexp` | `PQASM/Typing.lean`, `PQASM/TypeCheck.lean` | [Source typing and invariants](contracts/PQASM.md#source-typing-and-invariants) | Extended Nor/Phi/Had modes, lifted OQASM rules and exact standalone Had rotation rules; inference is sound and complete for these rules. |
| `pexp_WF` | `PQASM/Syntax.lean` | [Source typing and invariants](contracts/PQASM.md#source-typing-and-invariants) | Intrinsic bounded coordinates and embedded OQASM well-formedness; explicit finite phase precision. |
| `many_CR` | `PQASM/Examples.lean` | [Source typing and invariants](contracts/PQASM.md#source-typing-and-invariants), [validation and scope](contracts/PQASM.md#validation-and-scope) | Literal control-distance cutoff, recursive order and rotation indices. |
| `appx_QFT` | `PQASM/Examples.lean` | [Source typing and invariants](contracts/PQASM.md#source-typing-and-invariants), [validation and scope](contracts/PQASM.md#validation-and-scope) | Literal partial recursion, including omitted initial Hadamards for positive cutoffs. |
| `half_k_graph` | `PQASM/Examples.lean` | [Source typing and invariants](contracts/PQASM.md#source-typing-and-invariants), [validation and scope](contracts/PQASM.md#validation-and-scope) | Literal descending H/RZ sequence. |

## Scope and evidence

`Completed` records the initial implementation stage defined in the [project overview](../../README.md#overview).
Each [capability contract](Contracts.md) distinguishes universal proofs, independently checked
instances and literal rejected or incorrect source behavior. Auxiliary Coq proof scripts are
not standalone APIs, and source conjectures/property tests do not become universal theorems
by being transported. Source correspondence is reviewed; there is no machine-checked
Coq-to-Lean equivalence theorem.

`Estimate.v` is outside the pinned `_CoqProject` default build and this initial scope. Generated
OCaml/QASM experiment files are outputs rather than additional proof libraries. Current check
procedures belong in [validation](Validation.md); dated evidence belongs in
[project history](../../docs/history/README.md).
