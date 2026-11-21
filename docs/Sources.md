# Sources and coverage

## Fixed inputs

- QWIRE/ReQWIRE source: inQWIRE/QWIRE at
  [6cb3e5acdf3cc7351ac839c2339f5124a160cc31](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31).
- Language and implementation: [QWIRE Practice](https://arxiv.org/abs/1803.00699).
- Ancilla assertions and reversible computation: [ReQWIRE](https://arxiv.org/abs/1901.10118).
- Lean, Mathlib, Physlib and CSLib revisions are fixed by lean-toolchain, lakefile.toml and
  lake-manifest.json. Physlib and the selected CSLib revision both target Lean 4.36.0 and Mathlib 4.36.0.

## First implementation increment

| Source responsibility | Lean implementation |
| --- | --- |
| Wire types distinguish unit, bit, qubit and tensor | LeanQWIRE/Types.lean, with genuinely finite bases |
| Primitive quantum/classical gates and assertion interpretations | LeanQWIRE/Gate.lean |
| Sequential/parallel circuit composition and dynamic lifting | LeanQWIRE/Circuit.lean, as a typed block core |
| Compositional substitution | LeanQWIRE/Context.lean, implementing CSLib HasHContext |
| valid_ancillae contract and assertion-free sufficient condition | LeanQWIRE/Ancilla.lean |
| Matching initialization/assertion and compute–uncompute cleanup | LeanQWIRE/Ancilla.lean |

The extension path decisions are recorded in UpstreamPlacement.md.

## Semantic conventions

Matrices and linear maps come from Mathlib and Physlib's QuantumInfo. A classical bit uses a
two-element basis, distinguished from a qubit by the syntax. Dynamic lifting consumes a bit and
sums the outputs of its two unnormalized diagonal branches. Safe assertions discard by taking the
trace. Asserted semantics selects only the claimed basis outcome, without renormalization.

Ancilla validity is equality of the two linear maps on **all** input matrices. Cancellation
theorems consequently apply to arbitrary input scaling. Tensor factors retain their stated
association; this increment does not silently identify Unit × A with A.

## Current boundary

This is a first checked semantic core, not complete coverage of the original projects. It does not
yet implement named-wire patterns and linear contexts, the HOAS/de-Bruijn frontends and their
translation, QWIRE box/unbox syntax, general source-symmetry certificates, reversible Boolean
oracle compilation, the adder, or QASM output. No equivalence theorem to the Coq implementation is
claimed. A shape-indexed block core is the starting representation.

Global complete-positivity/trace-preservation and classical-diagonality invariants for the full
circuit language require separate theorems. The currently established statements are the precise
matrix-map equalities and ancilla contracts listed above. The original repository has proof gaps;
those are not imported as axioms here. Headline Lean results are checked for axiom dependencies.
