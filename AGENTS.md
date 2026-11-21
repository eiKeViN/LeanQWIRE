# LeanQWIRE development

Reimplement QWIRE and ReQWIRE in Lean, with explicit source correspondence and checked proofs.

## Reuse and upstream placement

1. Search Mathlib, Physlib (including QuantumInfo), and CSLib before adding foundational definitions or lemmas.
2. Put project-independent missing mathematics in ForMathlib/, physics or quantum information in ForPhyslib/, and general computer-science infrastructure in ForCSLib/.
3. Mirror the intended upstream module path after the staging prefix. Examples: ForMathlib/LinearAlgebra/Matrix/... for Mathlib/LinearAlgebra/Matrix/...; ForPhyslib/QuantumInfo/Channels/... for QuantumInfo/Channels/...; ForCSLib/Foundations/Syntax/... for Cslib/Foundations/Syntax/....
4. Select paths recursively: inspect candidate top-level directories, descend through the relevant children, then inspect the closest existing files. Extend a matching file path when possible; create a new child/file at the first genuinely missing level. Record the searched paths and reason in docs/UpstreamPlacement.md.
5. Use upstream namespaces for staged declarations. Keep QWIRE-specific syntax, contracts and applications in LeanQWIRE/.
6. Keep dependencies directed: upstream staging modules must not import LeanQWIRE. ForMathlib must not import Physlib or CSLib. ForPhyslib and ForCSLib should depend only on their intended upstream prerequisites and appropriate ForMathlib additions.
7. Add content only when needed by an actual task; empty staging areas may contain a README until a genuine gap is found.

## Verification

Use documented definitions and proofs in upstream style. Do not introduce sorry, proof holes or new axioms. Build all project targets and run semantic regression checks before claiming success. Check the axiom dependencies of headline results. Document supported syntax, semantic contracts and remaining coverage explicitly. Keep dependency versions pinned together.
