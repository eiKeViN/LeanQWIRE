# Shor architecture

This page locates maintained source groups, public entry points and real dependencies.
Use the [source map](SourceMap.md) to review upstream responsibilities and
[contracts](Contracts.md) to select mathematical, arithmetic, resource or execution guarantees.

## Module layout and imports

Implementation paths below are relative to `SQIR/Shor/`; `X/*` denotes all Lean implementation
files under `X/`, including subdirectories, rather than documentation or the sibling `X.lean` facade.
Partial-directory correspondences retain explicit filenames. Multi-file source responsibilities
have one directory and a same-name public import facade: `RCIR`, `QPEGeneral`, `ContFrac`,
`Reduction`, `ExtrShor` and `Main`. The source `Shor.v` group uses the descriptive name
`OrderFinding` to avoid `Shor/Shor/`; the established `Arithmetic/` directory remains the
`ModMult.v` counterpart. Its resource proofs stay beside the arithmetic they count.

`Registers.lean`, `Widths.lean` and `Probability.lean` remain shared root interfaces.
`Resources.lean` and `CompleteResources.lean` are the single-file `Resource.v` and
`ResourceShor.v` counterparts. General `NumTheory.v` / `EulerTotient.v` mathematics remains
in its Mathlib staging homes, located by the [source map](SourceMap.md).

Import `SQIR` or a source-group facade such as `SQIR.Shor.Main` for public use. Internal
implementations import specific leaves, for example `SQIR.Shor.Main.Algorithm`. File/module
paths do not rename declarations: that file still defines `SQIR.Shor.Algorithm.body` and
`SQIR.Shor.Algorithm.success`.

The file dependency graph, rather than a total ordering of source groups, is authoritative.
For example, `OrderFinding/OrderRecovery` uses `Main/SourceBounds`, while the constructed Main
body uses lower OrderFinding leaves. Arithmetic endian transport uses orbit-state interfaces,
while constructed order finding uses the multiplier. Importing complete group facades inside
these implementations would introduce cycles; leaf imports preserve the actual acyclic graph.

## Shared implementations

Reversible compilation reuses SQIR's X/SWAP/CNOT/Toffoli definitions,
`UnitaryOps/NativeControlAt`, `UnitaryOps/NativeLowering` and extraction facilities. RCIR syntax,
application wire layouts and arithmetic remain Shor-specific. `ExtrShor/SymbolicNative` reuses
native gate conventions; `ExtrShor/SymbolicQPE` reuses the actual Fourier/QPE leaves in
`SQIR/Examples/QPE/`; the export adapter reuses QWIRE `QASM/{Syntax,Expression,Export,Validation}`.
Gate profiles count actual emitted lists. Receipt sampling reuses the existing PMF/body/
first-success definitions. General mathematical searches are recorded with the corresponding
[Mathlib](../../../ForMathlib/docs/UpstreamPlacement.md) and
[Physlib](../../../ForPhyslib/docs/UpstreamPlacement.md) staging modules.
