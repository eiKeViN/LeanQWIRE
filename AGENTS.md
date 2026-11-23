# LeanQWIRE development

## Scope and approach

Develop Lean counterparts to the inQWIRE ecosystem, with explicit source correspondence and
checked proofs. Current implementation areas are QWIRE/ReQWIRE, SQIR unitary/measured programs and extraction gates,
the VOQC optimization, compilation, layout and routing modules, and SQIR algorithm/QEC examples. Capability boundaries and source responsibilities are
recorded in `docs/CapabilityCompletion.md`, `docs/SQIRCoreCompletion.md`, `docs/VOQCCompletion.md`, `docs/SQIRExamples.md`, `docs/ShorMathematics.md`, `docs/ShorCompletion.md` and each implementation README.
Use the circuit work to develop reusable foundations and experience for larger, integrated quantum
computing formalizations.

- Work in one repository. Let concrete verification tasks and actual dependencies guide module boundaries.
- Reuse Mathlib, Physlib (including QuantumInfo), and CSLib before adding new infrastructure.
- Establish explicit semantic contracts and connect alternative representations through proved correspondence theorems.
- Develop mathematical interfaces and proof automation alongside applications that exercise them.
- Record upstream sources and revisions, intended coverage, and the precise statements established in Lean.

## Code placement

Keep the root README as the repository overview. Each implementation directory has its own
README with its component inventory, usage, and implementation-specific evidence links.

Keep implementation-specific syntax, contracts, and applications in their matching directories
(`QWIRE/`, `SQIR/`, `VOQC/`), with regressions in the corresponding `*Tests/` directories.
Stage missing project-independent foundational content according to its intended upstream:

| Staging area | Content | Mirrored path example |
| --- | --- | --- |
| `ForMathlib/` | General mathematics | `ForMathlib/LinearAlgebra/Matrix/...` → `Mathlib/LinearAlgebra/Matrix/...` |
| `ForPhyslib/` | Physics and quantum information | `ForPhyslib/QuantumInfo/Channels/...` → `QuantumInfo/Channels/...` |
| `ForCSLib/` | General computer-science infrastructure | `ForCSLib/Foundations/Syntax/...` → `Cslib/Foundations/Syntax/...` |

Use upstream namespaces for staged declarations; the staging prefix is a local file location.
Add content only when needed by an actual task. Empty staging areas may retain a README until a
genuine gap is found.

## Recursive upstream search

For each proposed foundational addition:

1. Search the pinned upstream libraries for an existing definition, theorem, or suitable abstraction.
2. Select the intended upstream by subject, then inspect its relevant top-level directories.
3. Descend recursively through the appropriate child directories, inspecting candidate module
   documentation and declarations.
4. Reuse an existing declaration when possible. Otherwise mirror the closest appropriate existing
   file path. When the directory search reaches a genuinely missing level, create the smallest
   suitable new directory/file there.
5. Record the searched paths, missing functionality, selected destination, and consuming task in
   `docs/UpstreamPlacement.md`.

The initial extensions are in `ForPhyslib/QuantumInfo/Channels/MatrixMap.lean`; consult the placement
record before extending them or introducing another foundational module.

## Dependencies

- Upstream staging modules must not import implementation modules (`QWIRE`, `SQIR`, `VOQC`).
- `ForMathlib` must not import Physlib or CSLib.
- `ForPhyslib` and `ForCSLib` should depend only on their intended upstream prerequisites and
  appropriate `ForMathlib` additions.
- Keep Lean and all dependency revisions pinned to a compatible set in `lean-toolchain`,
  `lakefile.toml`, and `lake-manifest.json`.

## Verification and records

Use documented definitions and proofs in upstream style. Do not introduce `sorry`, proof holes,
or new axioms.

Before claiming success, build all project targets and run the semantic regression and headline
axiom checks included in the default build:

```sh
lake exe cache get
lake build
```

Use the cache command when setting up or refreshing dependencies. Document supported syntax,
semantic contracts, and remaining coverage explicitly.

- `docs/Sources.md`: upstream source correspondence, semantic conventions, and coverage.
- `docs/UpstreamPlacement.md`: concrete reuse searches and placement decisions.
- `docs/Validation.md`: checks performed and results established.
