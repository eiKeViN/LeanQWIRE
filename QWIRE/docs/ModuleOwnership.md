# Ownership of cross-source modules

Each implementation has one home; a source correspondence may also name its consumers.
Use complete component-relative paths before deciding that two rows refer to the same file.

## Physical soundness and ancilla acceptance

`Soundness.lean` remains the public import facade. Its former declarations now have two homes:

| Home | Responsibility |
| --- | --- |
| `Denotation/Soundness.lean` | Primitive/circuit CP, safe TP, the bundled safe channel, positive safe-minus-asserted residuals and asserted trace bounds. It imports circuit denotation, not ancilla validity. |
| `Ancilla/Characterizations.lean` | Validity iff asserted TP, success probabilities and validity iff certain success. It imports the physical soundness results and the existing `Ancilla.lean` validity definition. |

The dependency points from ancilla characterizations to physical denotation laws. The
physical layer does not depend on the ancilla contract it helps characterize. Generic gate
equations and QFT soundness now import that physical layer directly. Declaration names and
the `QWIRE.Soundness` import interface are retained; statements and proofs are unchanged.

## Similar basenames are different modules

- `Ancilla.lean` defines general circuit validity; `Oracle/Ancilla.lean` assembles a Boolean
  oracle with prepared workspace and its checked cleanup contract.
- `Unitary.lean` defines unitary circuit syntax and inverses;
  `QASM/Unitary.lean` supplies named serializable unitaries and their emitted interface.

These are distinct implementations, not reasons to split a shared file. The
[source ledger](SourceCorrespondence.md) therefore spells out their directory prefixes.

## Rows that group several source files

The frontend groups `HOASCircuits.v`, `HOASLib.v` and `TypeChecking.v` because intrinsic Lean
resource typing and the named/first-order interfaces reorganize those responsibilities.
Keep each resource representation and its invariants once; a separate source typing proof
does not require a duplicate Lean language. Composition/repetition, example definitions/proofs
and QASM syntax/printer/example groups likewise describe combined source coverage, not a rule
requiring copies of their shared representations. Assign concrete modules by their existing
frontend, denotation, oracle or export role when those groups are reorganized.
