# QASM export contracts

These contracts cover OpenQASM 2 surface syntax, named static and recursively controlled gates,
closed dynamic export and backend adapters. Import `QWIRE.QASM` for the public interface;
internal adapters import concrete leaves. Source correspondence belongs to the
[parent source map](../../docs/SourceMap.md).

## Named inputs and logical interfaces

[Static export](../Export.lean) uses `Static`, typed physical `Ports` and a `Serializable`
certificate. `Serializable.correct` relates the named elaboration to the actual input circuit
in both safe and asserted density semantics; a supplied elaboration may be semantically equal
without being definitionally identical. Opaque complex matrices are not automatically synthesized.
The raw syntax audit rejects unsupported gates, preparation/effects and dynamic lifting.

Static export returns `source`, `qubits` and `outputPorts`. Structural routing can emit no gate,
so the final logical output order is part of the interface. OpenQASM declares zero-initialized
registers; the arbitrary-input semantic interface belongs to the emitted gate block. Consumers
must supply the intended input preparation and interpret final output ports. Boolean and ripple
physical bodies include their scratch wires and require the verified clean workspace input.

[Named recursively controlled gates](../Unitary.lean) retain quantum/classical control kinds and
exact phase expressions. Phase constructors require a closed expression and an
[`Expr.Defined` domain certificate](../Expression.lean); raw surface syntax alone supplies neither.
The domain contract excludes zero divisors, nonpositive logarithm/power inputs, negative square
root inputs and tangent poles. Positive-base powers deliberately use a conservative domain.
For caller-supplied layouts, successful `NamedUnitary.compile` certifies distinct and bounded
quantum arguments, bounded classical guards and valid instruction operands. Emission uses fresh
scratch initialized by reset, with a compute–uncompute CCX chain for multiple quantum controls.

## Closed dynamic export and assertions

[Dynamic export](../Dynamic.lean) accepts `Dynamic .unit b`: a closed, serializable circuit.
It allocates quantum/classical positions monotonically, retains branch histories and returns
path-conditioned `outputs`. Consumers must retain those guards when interpreting logical output
resources. Whole-register guard expansion has an explicit configurable budget; the budget bounds
classical valuation enumeration rather than quantum execution paths. Unsupported opaque gates,
out-of-range guards, budget exhaustion and rendering failures are explicit errors.

Assertions compile as safe discard. `Dynamic.toOpenQASMAsserted` additionally requires the source
circuit's `ValidAncilla` certificate, establishing safe/asserted source equality. The certificate
is conditional on that premise and is not an external execution theorem.

## Guarantees and evidence boundaries

| Interface or evidence | Established result | Boundary |
| --- | --- | --- |
| `Serializable.correct`, `exportCircuit_correspondence` in [static export](../Export.lean) | Exact named/source density-map equality in both assertion modes. | Relates Lean circuits, not an external assembly interpreter. |
| `Reversible.toStatic_correct` in [the reversible adapter](../Reversible.lean) | Every purely quantum elementary reversible circuit has an exact named elaboration. | The caller supplies the physical body's required clean workspace. |
| `NamedUnitary.lower_denote`, `NamedUnitary.inverse_matrix` in [named controls](../Unitary.lean) | Exact nested-control lowering and adjoints, including controlled phases and correlated input matrices. | Checked emitted operand validity is separate from external instruction semantics. |
| `Dynamic.Checked.correct`, `Dynamic.Checked.denote` in [dynamic export](../Dynamic.lean) | Successful raw-core classification reconstructs the source exactly and preserves both matrix interpretations. | Reconstruction does not prove emitted dynamic OpenQASM execution. |
| `emitted_instructions_valid`, `exported_output_layout` in [layout validation](../Validation.lean) | Static instructions use bounded, distinct operands and outputs retain a bounded, nonduplicating wire layout. | These are operand/layout theorems. |
| [Surface rendering](../Syntax.lean) | Checked local syntax, including identifiers, positive register sizes and nonempty operands; errors fail rendering. | No full declaration/scope typing, parser roundtrip or external execution theorem. |
| [Independent export checks](../../docs/Validation.md) | Finite parser and numerical evidence for the actual exported fixtures. | Dynamic fixtures receive parser checks rather than external dynamic simulation. |

Exact symbolic parameters avoid numerical approximation in the Lean exporter. Static
operand/layout proofs and source reconstruction do not establish an end-to-end theorem against
an external OpenQASM interpreter. Shor has its own
[typed codec and measurement adapter](../../../SQIR/Shor/docs/contracts/Execution.md).

Select regressions through [QWIRE test coverage](../../../Tests/QWIRE/docs/Coverage.md) and run
[export validation](../../docs/Validation.md). Dated findings remain in the
[source-review snapshots](../../../docs/history/SourceReviews.md).
