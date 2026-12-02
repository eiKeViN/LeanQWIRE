# Development

## Read for your task

Start with the nearest relevant README.

- For Lean design, APIs, proofs and review, follow [Lean code quality](docs/LeanCodeQuality.md).
- For foundation work, follow [Foundation placement](docs/FoundationPlacement.md) and the
  area's reuse/placement record.
- For documentation, follow [the documentation standard](docs/Documentation.md). Keep README/AGENTS
  entry points short and link to canonical guidance.
- For setup, component checks and whole-project procedures, follow [validation](docs/Validation.md).

## Implementation

- Reuse the pinned Mathlib, Physlib/QuantumInfo and CSlib facilities before adding infrastructure.
- Develop toward a meaningful problem or example. Coherent extensions, reusable constructions
  and useful automation may go beyond a source port's immediate needs. Mark proposed uses
  as proposed.
- Keep implementation syntax and current contracts in the owning component; put regressions
  in the matching directory under `Tests/`.
