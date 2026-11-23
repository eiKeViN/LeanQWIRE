# QASM export contract

Consumers: changes to QASM syntax, named elaboration, static/dynamic export and backend adapters.
`QWIRE.QASM` is the public group entry. Internal adapters import concrete `QASM/*` leaves;
public declaration namespaces remain unchanged by the source-group organization.

- Static export returns `outputPorts`; a terminal structural swap may emit no gate, so the
  returned logical output order is part of the interface.
- Dynamic export accepts closed serializable circuits, retains branch histories and guarded
  output layouts, and bounds whole-register guard expansion with an explicit budget.
- Assertions are exported in safe discard semantics. External static input states, clean
  scratch, final permutations and dynamic output guards must be interpreted as specified.
- Opaque matrix gates need a supplied named elaboration; they are not automatically synthesized.
  Named phase parameters need closed expressions and domain certificates. Raw surface syntax
  alone does not supply such a certificate.
- `Serializable.correct` relates static source circuits to named elaborations;
  `Dynamic.Checked.denote` relates reconstructed dynamic sources to core circuits. Rendering
  checks local syntax, not full declaration/scope typing or external parser roundtrips.
- Static operand/layout proofs and source reconstruction are not external OpenQASM execution
  theorems. Shor adds its own [typed codec and measurement adapter](../../../SQIR/Shor/docs/Implementation.md).

Run the relevant [export validation](../../docs/Validation.md). Historical review findings are
in the [source-review snapshots](../../../docs/history/SourceReviews.md).
