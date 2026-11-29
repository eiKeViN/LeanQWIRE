# VyZX validation

Use the fixed project environment described by [whole-project validation](../../docs/Validation.md).
From the repository root, focused verification builds the actual public and test entries:

```sh
lake build VyZX +Tests.VyZX
```

Whole-project acceptance requires `lake build`, generated audit wiring, the transitive
axiom audit, fresh audit coverage and the project audit regression tests described in
the root guide. The component and its regression leaves must be imported by the public
facades. New facade or library changes use the existing audit generator.

[Regression coverage](../../Tests/VyZX/docs/Coverage.md) records semantic responsibilities.
The independent checker under `scripts/vyzx/` compares actual Lean semantic outputs
with independently written primitive matrices; its concrete commands and numerical
budgets are recorded with the accepted fixtures. Finite checks supplement universal
kernel-checked matrix theorems and do not prove Coq-to-Lean equivalence.

Dated run results and independent review conclusions live in
[project history](../../docs/history/README.md), tied to the reviewed source revision.

## Independent actual-output matrix checks

```sh
python -B -m scripts.vyzx.check_semantics
```

This standard-library Python checker runs the Lean exporter and parses its actual
`ZX.denote` entries. Export uses kernel-justified simplification; unsupported residual
arithmetic is rejected. The checker independently defines primitive matrices, tensor
and sequence operations, then evaluates the exported exact arithmetic expressions
numerically. Labels put coordinate zero first (big endian). The bounded corpus and
entry count are printed by the checker; its maximum absolute entry error must be at
most `1e-10`. Wrong sequence order and nonunit scalar factors have explicit negative
checks. This tolerance is finite evidence only; the universal statements are Lean
matrix theorems. Optional `--output PATH` checks an already saved exporter transcript.

The scalar fixtures use explicit primitive graphs for zero, one, negative one, i,
1/√2, 2 and a mixed-angle complex scalar. Arbitrary `ZX.ofConst c` uses noncomputable
exact-real choices; review its actual graph construction and universal semantic theorem,
then check the named exact clients in `Tests.VyZX.Scalars`. The numerical checker does
not provide an executable implementation of that mathematical choice.

Compact fixtures distinguish same-order blocks, reversed blocks and adjacent pairs.
Rectangular process/state conversions use independently reshaped input-first matrices;
complex examples distinguish bilinear transpose from conjugation. Width-zero fixtures
retain the one vacuum amplitude and compact closure retains the factor `2^n`.

Spider fixtures distinguish positive-width fusion from disconnected tensor terms,
include integer phase periods and zero-output copying, and retain bialgebra/Hopf
normalization factors. General shared-width and spectator guarantees come from the
universal Lean statements; the finite corpus does not establish unrestricted fusion.

Gate/import fixtures compare raw factors with separately normalized exact SQIR
operators. Coordinate labels remain explicit, including both CNOT directions,
nonadjacent operands and rational multiples of π. Circuit fixtures accumulate the
factor for every raw CNOT. Bell/teleportation fixtures evaluate the literal selected
linear branches; numerical identity does not establish a measured-program probability.

Controlizer checks distinguish the prescribed all-ones zero-control column from
the normalized Choi one-control column. Addition checks must also distinguish its
zero-control column from the number two; a correct sum of one-control columns
alone does not establish the controlled-state contract. Matrix synthesis and
Euler angle selection use noncomputable exact-real choices, so their unrestricted
guarantees are checked through the universal Lean theorems and public clients.
Numerical fixtures use explicit finite graphs and angles and do not execute those
mathematical choices. Completeness-named rule fixtures retain source scalar factors
and N's complex premise; they supplement the semantic equations rather than a
general derivability theorem.
