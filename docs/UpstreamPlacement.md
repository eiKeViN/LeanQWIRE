# Upstream placement decisions

Searches use the revisions pinned in lakefile.toml and lake-manifest.json. A staging prefix is a
local location, not part of the eventual declaration namespace.

## Recursive placement rule

For every foundational addition:

1. Select the upstream by subject: mathematics, physics/quantum information, or computer science.
2. List its relevant top-level directories and choose the closest subject area(s).
3. Descend through their children, reading candidate module documentation and declarations.
4. Reuse a matching declaration. Otherwise mirror the closest matching file in the staging area.
   If the path runs out, create the smallest missing child/file at that point.
5. Record the search, genuine gap, destination, and the consuming LeanQWIRE task here.

## Initial decisions

| Search route | Result | Local destination / consumer |
| --- | --- | --- |
| Mathlib → LinearAlgebra → Matrix; LinearAlgebra → UnitaryGroup; Data → Fintype | Reuse genuine finite-index matrices, matrix operations, trace, basis entries, finite products and unitary groups. No missing general theorem required by this increment. | Existing imports; ForMathlib/ stays available without placeholder Lean declarations. |
| Physlib → QuantumInfo → Channels → MatrixMap.lean; Unbundled.lean; CPTP.lean | Reuse MatrixMap, submatrix selection, conjugation and tensor/composition. CPTPMap already offers normalized channels, but assertion semantics requires unnormalized postselected branches. Missing convenient linear basis preparation, trace-to-unit, basis measurement, their cancellation identities, and conjugation composition are added at the matrix-map level. | ForPhyslib/QuantumInfo/Channels/MatrixMap.lean; consumed by primitive gate semantics. |
| CSLib → Foundations → Syntax → Context.lean | Reuse HasHContext for heterogeneous single-hole contexts. It is an interface for syntactic holes, not a linear-resource typing context. No missing general CS lemma required by this increment. | LeanQWIRE/Context.lean supplies the domain-specific instance and semantic congruence theorem. ForCSLib/ remains available. |

New declarations in ForPhyslib use the MatrixMap namespace. No staged module imports LeanQWIRE.
Circuit-specific wire shapes, gates, syntax, ancilla contracts and examples remain in LeanQWIRE/.
