# ZX diagram contracts

The [source map](SourceMap.md) owns the fixed source version and current scope.

## Graphs and matrices

`VyZX.ZX n m` is the source's intrinsically typed grammar: empty diagram, cup, cap,
swap, wire, Hadamard box, X/Z spiders with arbitrary real angles, stack and compose.
It has no arbitrary-matrix, arbitrary-permutation, scalar or addition primitive.
Diagrams denote general complex linear maps; cups, caps and spiders need not be unitary.

`Operator n m` is a matrix with output rows `SQIR.Register m` and input columns
`SQIR.Register n`, where a register is `Fin n → Bool`. `tensor` juxtaposes contiguous
coordinate blocks through the existing `SQIR.Register.splitAdd` equivalence.
`(d.compose e).denote = e.denote * d.denote`: graphs execute left to right.
The matrix API proves multiplication/tensor interchange and scalar, addition,
transpose, conjugate and adjoint compatibility.

Angles are radians. Green spiders have two rank-one computational-basis contributions.
In the vacuum case both contributions occur at the same entry, so a 0→0 spider is
`1 + exp(iα)`. Red spiders conjugate green spiders by normalized Hadamards on all
incident wires. Cup/cap are unnormalized Bell amplitudes. Empty registers have one
basis assignment. No positive-width condition is silently imposed.

Transpose reverses graph composition and boundary direction. Conjugation negates
spider angles; adjoint combines conjugation with transpose. Color swapping exchanges
red and green spiders; its semantic bridge inserts Hadamards on both boundaries.
Source triangle definitions remain expanded basic graphs.

## Three distinct relations

`ZX.Exact d e` means equality of actual matrices. `ZX.ProportionalBy c d e` means
`d.denote = c • e.denote` and `c ≠ 0`. `ZX.Proportional d e` existentially quantifies
that nonzero factor. A factor may have modulus different from one; proportionality
is not a probability-preserving circuit equality or merely a global phase.

Exact and existential proportionality are equivalence relations. Their context laws
propagate through stack and composition. Specified factors multiply; transpose keeps
them and adjoint conjugates them. Proportionality preserves whether the matrix is zero.

The source finite `last_nonzero` search is adapted to `ZX.matrixPivot`, a classical
choice of a nonzero denominator entry. `ZX.quotient` takes the entry ratio and falls
back to one when it vanishes. Every proportional pair has this nonzero quotient as
a witness, including the zero/zero case. `proportionalWitness` exposes the witness
with its proof. This is a noncomputable mathematical API, not an executable real-number
equality decision procedure. Internal source arithmetic/search helpers are absorbed
by finite-index matrices and Mathlib.

## Structural clients

Boundary transport has an explicit matrix reindexing theorem. Parallel identity wires
are ordinary syntax; associativity, tensor interchange and disjoint-block composition
are exact matrix equations. The permutation APIs use forward wire renaming:
old position `q` moves to `e q`, and a new basis assignment reads `x (e.symm q)`.
The source's extracted permutation uses a pullback convention, so the inverse is an
explicit source adaptation. The regression suite includes a non-self-inverse 3-cycle.
`PermutationWitness d` retains a proved equality of possibly differently written
input/output widths and a structural certificate after boundary transport. Thus
block exchanges with types `ZX (p+q) (q+p)` are included in the extraction domain.

Finite permutation construction must lower to swap, stack, compose and transports.
Correctness is proved for arbitrary finite widths. Finite enumeration and independent
matrix checks supplement these theorems. They do not establish cross-language
Coq-to-Lean equivalence.

## Trust and current boundaries

The full project axiom audit checks transitive dependencies and permits only the
project's standard foundational axioms. There are no added proof holes or unproved
rewrite rules. General cup/cap reasoning, arbitrary scalar synthesis, general spider
rules, circuit ingestion and higher universality/completeness-rule packages follow
according to the source map. Exact-real semantic definitions do not by themselves
provide efficient numerical execution.
