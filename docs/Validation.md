# Validation — initial QWIRE/ReQWIRE increment

Checked locally on 2026-11-21 with Lean 4.36.0 and the committed dependency manifest.

## Checks

- `lake build` succeeds for both default targets: LeanQWIRE and LeanQWIRETests.
- All Lean files added by this increment contain no proof holes or new axiom declarations.
- LeanQWIRETests/Axioms.lean uses Lean.collectAxioms to inspect the transitive axiom dependencies of
  seven headline results. It fails the build for anything outside propext, Classical.choice,
  and Quot.sound. All seven checks pass.

## Semantic regressions

- Preparing false then asserting true preserves scalar weight 1 in safe semantics, produces
  scalar weight 0 in asserted semantics, and consequently fails the ancilla-validity contract.
- Dynamic lifting retains arbitrary diagonal branch weights and removes off-diagonal terms;
  branches are summed without normalization.
- Matching initialization/assertion can be replaced by identity inside arbitrary typed contexts.

## General results

- Assertion-free circuits satisfy the ancilla contract, including sequential composition,
  tensor composition and dynamic lifting.
- Ancilla validity is closed under sequential and tensor composition.
- Every unitary followed by its group inverse preserves arbitrary input matrices.
- Initializing an ancilla, applying an arbitrary joint unitary and its inverse, then asserting
  the initial ancilla value preserves the data block in either interpretation. The statement
  retains the explicit Unit tensor factor in its input/output type.
- Denotationally equal subcircuits are interchangeable in every supported typed context.

The validation covers the matrix-map statements above. Additional physical invariants and missing
frontend/compiler coverage are recorded in Sources.md. No build of the historical Coq project, Coq
to Lean equivalence proof, or performance comparison is claimed.
