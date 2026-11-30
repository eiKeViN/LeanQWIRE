# Development

- Reuse the pinned Mathlib, Physlib/QuantumInfo and CSlib facilities before adding infrastructure.
- Develop toward a meaningful problem or example; coherent extensions, reusable constructions and
  useful automation may go beyond a source port's immediate needs. Mark proposed uses as proposed.
- Prefer native APIs, choose assumptions that support meaningful uses and provide lemmas for new
  definitions. Justify additional parameters or parallel hierarchies.
- Keep implementation syntax/contracts in the owning component directory; regressions in the matching directory under `Tests/`.
- Read the touched component's README and task-linked local guidance. Keep current contracts near code;
  dated review/results belong in `docs/history/` and are not default context.
- Source groups express maintenance ownership. Internal imports target concrete leaves; group facades are public entry points.
- Preserve explicit semantic bridges and public contracts. No proof holes, new axioms or `native_decide`.
- Keep README/AGENTS entry points short; link to one canonical explanation rather than copying it.
- For documentation changes follow [the documentation standard](docs/Documentation.md).

## Foundations

Before adding, generalizing or moving foundational content, read
[Foundation placement](docs/FoundationPlacement.md). It owns placement principles, development
standards and evolving examples for `ForMathlib`, `ForPhyslib`, `ForCSlib` and component-local
foundations. Follow the destination area's reuse/placement record as well.

## Validation

Keep toolchain/dependency pins stable. Before claiming success run `lake build`, including all
configured default targets and the transitive axiom audit. See [validation](docs/Validation.md) for checks,
local validation guides and cache setup; update the matching source contract when coverage changes.
Validate existing consumers through their semantic bridges and exercise new APIs at their intended
abstraction level. Measure claimed performance improvements.
