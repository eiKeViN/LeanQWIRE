# Development

- Reuse the pinned Mathlib, Physlib/QuantumInfo and CSlib facilities before adding infrastructure.
- Keep implementation syntax/contracts in the owning component directory; regressions in the matching directory under `Tests/`.
- Read the touched component's README and task-linked local guidance. Keep current contracts near code;
  dated review/results belong in `docs/history/` and are not default context.
- Source groups express maintenance ownership. Internal imports target concrete leaves; group facades are public entry points.
- Preserve explicit semantic bridges and public contracts. No proof holes, new axioms or `native_decide`.
- Keep README/AGENTS entry points short; link to one canonical explanation rather than copying it.
- For documentation changes follow [the documentation standard](docs/Documentation.md).

## Foundations

Choose placement by intended generality and consumers. Mathematical types, representations
and specialized bridges that serve this project's clients stay in the owning component when
they do not fit an upstream library's abstraction level. Proofs using only `simp`, `rw` or
`rfl` are still useful project APIs; proof length does not determine placement. Staging areas
hold genuine upstream-facing gaps rather than all mathematical content.

| Area | Intended upstream paths |
| --- | --- |
| `ForMathlib/` | `Mathlib/...` |
| `ForPhyslib/` | Physlib / `QuantumInfo/...` |
| `ForCSlib/` | `Cslib/...` |

For each foundational addition, search the pinned upstream recursively through relevant subject
directories and inspect candidate declarations. Reuse a suitable API; otherwise mirror the closest
path, use upstream namespaces and record the genuine gap, searches, destination and consumer in
that staging area's placement record (README while empty). Add only content needed by a proof.
Staging modules never import implementations. `ForMathlib` imports only Mathlib;
other staging areas use their intended upstream and appropriate `ForMathlib` additions.

## Validation

Keep toolchain/dependency pins stable. Before claiming success run `lake build`, including all
configured default targets and the transitive axiom audit. See [validation](docs/Validation.md) for checks,
local validation guides and cache setup; update the matching source contract when coverage changes.
