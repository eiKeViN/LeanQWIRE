# SQIR tests

Tests for the [fixed-register core](../SQIR/README.md).

| Module | Responsibility |
| --- | --- |
| `Frontend.lean` | Accept valid nonadjacent operands; reject out-of-range operands and aliased CNOT; preserve empty and zero-width boundary behavior; round-trip every typed circuit. |
| `Semantics.lean` | Independently stated register assignments, nonadjacent CNOT matrix action, coherence, and execution-order checks. |

Run `lake build SQIRTests` from the repository root. The default project build also runs these
regressions and audits the transitive axiom dependencies of imported project declarations.
