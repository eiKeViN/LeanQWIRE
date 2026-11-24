# QWIRE regression coverage

This index maps Lean regression modules to the maintained behaviors they exercise. Module paths
are relative to `Tests/QWIRE/`; public declaration namespaces need not match these paths. See
[architecture](../../../QWIRE/docs/Architecture.md#regression-locations-and-declaration-namespaces)
for the distinction and [validation](../../../QWIRE/docs/Validation.md) for commands and independent
export checks.

| Module | Responsibility | Contract |
| --- | --- | --- |
| [`Semantics.lean`](../Semantics.lean) | Cross-cutting cleanup, unnormalized dynamic branches, off-diagonal inputs and outer circuit contexts. | [Density and ancilla semantics](../../../QWIRE/docs/Contracts.md#density-semantics-and-ancilla-validity) |
| [`Contexts/Controls.lean`](../Contexts/Controls.lean) | Coherent controls versus dynamic dephasing on arbitrary matrices. | [Semantic conventions](../../../QWIRE/docs/Contracts.md#representations-and-semantic-conventions) |
| [`Frontend/Regression.lean`](../Frontend/Regression.lean) | Named/positional resource checking, routing, fresh allocation, binder elimination and renaming. | [Frontend and composition](../../../QWIRE/docs/Contracts.md#frontend-and-composition) |
| [`Oracle/Boolean.lean`](../Oracle/Boolean.lean) | Actual recursive compiler/local lowering, scratch restoration, gate counts and exact export instructions. | [Reversible synthesis](../../../QWIRE/docs/Contracts.md#reversible-synthesis-and-workspace), [QASM export](../../../QWIRE/QASM/docs/Contracts.md) |
| [`Oracle/Ancilla.lean`](../Oracle/Ancilla.lean) | Prepared workspace and coherent full oracle cleanup. | [Workspace contract](../../../QWIRE/docs/Contracts.md#reversible-synthesis-and-workspace) |
| [`Oracle/Arithmetic.lean`](../Oracle/Arithmetic.lean) | Physical ripple arithmetic, carry cleanup and actual named export. | [Ripple arithmetic](../../../QWIRE/docs/Contracts.md#reversible-synthesis-and-workspace), [QASM export](../../../QWIRE/QASM/docs/Contracts.md) |
| [`UnitarySemantics/Amplitude.lean`](../UnitarySemantics/Amplitude.lean) | Rectangular amplitudes, density bridge and source-style preparation/assertion behavior. | [Unitary and amplitude semantics](../../../QWIRE/docs/Contracts.md#unitary-and-amplitude-semantics) |
| [`Symmetric.lean`](../Symmetric.lean) | Feedback-control counterexample and corrected cleanup restrictions; named proofs remain under `QWIRETests.SourceSymmetry`. | [Source symmetry](../../../QWIRE/docs/contracts/SourceSymmetry.md) |
| [`Examples/Integration.lean`](../Examples/Integration.lean) | Mixed tensor lifting, coherent share and Deutsch–Jozsa width-zero acceptance. | [Examples and conditional interfaces](../../../QWIRE/docs/Contracts.md#examples-and-conditional-interfaces) |
| [`Axioms.lean`](../Axioms.lean) | Transitive axiom dependencies of imported QWIRE implementation, regression and staging declarations. | [Project validation and axiom policy](../../../docs/Validation.md) |

Use the [QWIRE validation guide](../../../QWIRE/docs/Validation.md) for component builds and
independent export checks, and [whole-project validation](../../../docs/Validation.md) for final
acceptance, the project audit and historical result links.
