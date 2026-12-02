# Development

## Read for your task

Start with the nearest relevant README and follow its task links. Read the relevant existing
contracts for implementation work and the source map when changing source correspondence.
Use architecture and validation guides for module ownership and checks; dated material in
`docs/history/` is not default context.

For regression work, also read [Tests guidance](Tests/README.md); for executable checks,
read [tool guidance](scripts/README.md).

- For Lean design, APIs, proofs and review, follow [Lean code quality](docs/LeanCodeQuality.md).
- For foundation work, follow [Foundation placement](docs/FoundationPlacement.md) and the
  area's reuse/placement record.
- For documentation, follow [the documentation standard](docs/Documentation.md). Keep README/AGENTS
  entry points short and link to canonical guidance.

## Implementation

- Reuse the pinned Mathlib, Physlib/QuantumInfo and CSlib facilities before adding infrastructure.
- Develop toward a meaningful problem or example. Coherent extensions, reusable constructions
  and useful automation may go beyond a source port's immediate needs. Mark proposed uses
  as proposed.
- Keep implementation syntax and current contracts in the owning component; put regressions
  in the matching directory under `Tests/`.
- Source groups express maintenance ownership, not dependency layers. Internal imports target
  concrete leaves; group facades are public entry points.
- Preserve explicit semantic bridges and public contracts. No proof holes, new axioms or
  `native_decide`.

## Validation

Keep toolchain/dependency pins stable. Follow [validation](docs/Validation.md) for setup,
component checks and whole-project procedures. Before claiming success, run `lake build`
with all configured default targets and the transitive axiom audit.

Validate existing consumers through their semantic bridges and new APIs at their intended
abstraction level. Measure claimed performance improvements. Update the matching source
contract when coverage changes.
