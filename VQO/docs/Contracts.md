# VQO contracts

This is the entry point for VQO representations, arithmetic and compiler guarantees, and
source refinements. Use the topic matching the capability being changed; the
[source map](SourceMap.md) owns the pinned reference and complete responsibility ledger.

## Shared representations and execution

OQASM supplies the bounded logical positions, finite full-turn phases, symbolic product states
and actual rational-angle U3/CNOT compiler shared by the quantum arithmetic and compiler
consumers. Its [state conventions](contracts/OQASM.md#source-state-and-execution),
[global typed compiler theorem](contracts/OQASM.md#native-compiler-and-final-theorem) and
[local execution certificates](contracts/OQASM.md#local-execution-certificates) have distinct
premises. PQASM reuses the local certificate and OQASM's physical H transitions.

Word order is capability-specific: [classical words](contracts/ClassicalArithmetic.md#words-gates-and-arithmetic-guarantees)
use little-endian BitVec interpretation; [Fourier arithmetic](contracts/FourierArithmetic.md#words-phases-and-compilation)
explicitly connects little-endian controls and big-endian transformed targets. The imperative
front end retains [unbounded source bit functions and histories](contracts/ImperativeCompilation.md#values-stores-and-execution)
with explicit finite cuts and missing-data/error outcomes.

## Capability contracts

| Task | Owning contract |
| --- | --- |
| Change source state, modes, inverse behavior, layout or native lowering | [Oracle assembly and native compilation](contracts/OQASM.md) |
| Change classical word arithmetic, workspace, native action or resources | [Classical arithmetic](contracts/ClassicalArithmetic.md) |
| Change Fourier arithmetic, endian bridges, finite truncation or source recipes | [Fourier arithmetic](contracts/FourierArithmetic.md) |
| Change imperative execution, compiler branches, program assembly or oracles | [Imperative compilation and oracle examples](contracts/ImperativeCompilation.md) |
| Change Had-prefix typing, physical H domains, inverses or the three PQASM constructions | [PQASM extension](contracts/PQASM.md) |

## Guarantee and source boundaries

The topic tables distinguish universal theorems, checked executable interfaces with soundness
proofs and finite independent evidence. Exact native semantics concerns the actual emitted
circuit under its stated precision, state and workspace premises. Source typing, bounds
acceptance, numeric arithmetic and a closed high-level compiler theorem remain separate
contracts. Literal-source defects and separately named executable refinements remain explicit.

A native circuit theorem does not establish cross-language equivalence; the
[source correspondence boundary](SourceMap.md#scope-and-evidence) applies throughout.
Choose [regressions](../../Tests/VQO/docs/Coverage.md) for the behavior under review and
[validation procedures](Validation.md) for actual-output checks and their evidence limits.
