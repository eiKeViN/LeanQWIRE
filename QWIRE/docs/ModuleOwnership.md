# Ownership of cross-source modules

Each implementation has one home; a source correspondence may also name its consumers.
Use complete component-relative paths before deciding that two rows refer to the same file.

## Physical soundness and ancilla acceptance

`Soundness.lean` remains the public import facade. Its former declarations now have two homes:

| Home | Responsibility |
| --- | --- |
| `Denotation/Soundness.lean` | Primitive/circuit CP, safe TP, the bundled safe channel, positive safe-minus-asserted residuals and asserted trace bounds. It imports circuit denotation, not ancilla validity. |
| `Ancilla/Characterizations.lean` | Validity iff asserted TP, success probabilities and validity iff certain success. It imports the physical soundness results and the existing `Ancilla/Basic.lean` validity definition. |

The dependency points from ancilla characterizations to physical denotation laws. The
physical layer does not depend on the ancilla contract it helps characterize. Generic gate
equations and QFT soundness now import that physical layer directly. Declaration names and
the `QWIRE.Soundness` import interface are retained; statements and proofs are unchanged.

## Similar basenames are different modules

- `Ancilla/Basic.lean` defines general circuit validity; `Oracle/Ancilla.lean` assembles a Boolean
  oracle with prepared workspace and its checked cleanup contract.
- `UnitarySemantics/Unitary.lean` defines unitary circuit syntax and inverses;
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

## Current groups and entry points

The public group entries are `Contexts`, `Denotation`, `Composition`, `Equations`,
`UnitarySemantics`, `Ancilla`, `Frontend`, `Oracle`, `QASM` and `Examples`. A same-named directory
contains the implementation leaves; the `.lean` file re-exports the group. `Oracle/Arithmetic`,
`Examples/HOASExamples` and `Examples/GHZ` likewise have local group entries. Single-file
examples and `Symmetric.lean` stay single files. `Soundness.lean` remains the earlier compatibility
facade over physical soundness and ancilla characterizations.

Internal imports select concrete leaves. Ownership groups are not an assertion that every
member of one group must precede every member of another: for example primitive `Contexts/Gate`
precedes `Denotation/Circuit`, while derived `Contexts/Gates/Basic` uses that circuit language.
Importing the whole opposite facade inside these leaves would create a cycle. Package/public
aggregators use the group entries; shared definitions have one home and are reused by imports.
No separate `Shared/` or `Facades/` implementation directory is needed.

## Retained semantic names

- `Frontend/` keeps the named/intrinsically typed and positional interfaces together, covering
  the combined HOAS/type-checking/DeBruijn responsibilities instead of duplicating a language.
- `Denotation/` groups the denotation and SemanticLib responsibilities. `Composition/` also
  owns repetition/lifting from the source HOAS library; `Equations/` owns equation proofs.
- `Oracle/` is the established semantic name for the `Oracles.v` responsibility. Its nested
  `Arithmetic/` group owns the arithmetic specification, physical implementation and export adapter.
- `QASM/` keeps syntax, expression certificates, printing, export and checked adapters together.
- `Examples/HOASExamples/` groups elementary and repeated-coin examples; `Examples/GHZ/` groups
  GHZ preparation and coherent share. A separate source proof file does not require a second
  copy of the corresponding Lean example.

## Executable reversibility and logical source symmetry

`Oracle/Reversible.lean` owns the typed elementary IR `QWIRE.Oracle.Reversible`, its basis
permutation, dagger and physical circuit interpretation. Its compiler/provenance dependencies
belong to the oracle layer. `Symmetric.lean` instead defines source-preservation certificates
under the `QWIRE.Reversible` namespace; it does not import the oracle IR. These are distinct
interfaces despite the shared word Reversible. The source correspondence records their
respective responsibilities and does not imply an unproved conversion between them.

## Test locations and public names

Regression modules mirror the implementation groups under `Tests/QWIRE/`, while the deliberately
cross-cutting semantic regression and axiom audit remain at its root. The old test-only
`QWIRE/Frontend/Regression.lean` is now `Tests/QWIRE/Frontend/Regression.lean` and is loaded only
by test/audit aggregates. Its declaration namespace remains `QWIRE.Frontend.Regression`.
Likewise the source-symmetry regression is imported as `Tests.QWIRE.Symmetric`, while its named
proofs retain the `QWIRETests.SourceSymmetry` namespace. File/module paths and declaration
namespaces are recorded separately.
