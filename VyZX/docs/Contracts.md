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

## Scalar graphs

`ZX.ofConst c : ZX 0 0` represents every `c : ℂ`, with the unconditional theorem
`denote_ofConst`; zero is included. Its graph uses a finite power of the derived
√2 scalar, a nullary Z spider and a derived phase scalar. The magnitude bound is
chosen classically, and the real angles use arccos and complex argument. This is
an exact, noncomputable mathematical construction, not a numerical graph compiler.
There is no added scalar constructor or assumed scalar-representability premise.

Named graphs represent √2, 1/√2, 1/2, 2, arbitrary phases and natural √2 powers.
`ZX.constValue` extracts the sole matrix entry of any closed scalar graph.
`ZX.scale c d` stacks `ofConst c` with `d` and transports the empty boundary;
its matrix is exactly `c • d.denote`. `ZX.zero n m` has the zero matrix at every
rectangular arity. Scaling, tensor, composition and graph transformations obey
complex scalar algebra. Adjoint conjugates the factor; transpose preserves it.
Cancellation requires a nonzero factor. Semantic proportionality still excludes
zero factors even though zero is a valid scalar graph.

## Compact duality

`ZX.pairState n : ZX 0 (n+n)` has amplitude one precisely when its two contiguous
Boolean-register blocks are equal. `pairEffect` is its bilinear transpose.
Their closed loop has value `2^n`; they are unnormalized. `nestedPairState/Effect`
reverse one block. `stackedCups/Caps` use adjacent interleaved pairs. These three
layouts differ already at width two and have distinct contracts.
Pair splitting uses an actual four-block shuffle graph. Naturality holds for four
independent rectangular maps; adjacent-pair recurrence and operator-level bending
retain arbitrary widths and the empty product. Operator contraction laws do not
assume that an arbitrary matrix already has a ZX representation.

`ZX.procToState d` bends inputs into the state's first block; outputs occupy its
second block. Its amplitude at `(x,y)` is `d.denote y x`, with no conjugation.
`stateToProc` is the inverse bending operation. Both constructions are ordinary
ZX graphs. Both semantic roundtrips hold for arbitrary rectangular arities,
including zero. Exact equality, specified-factor proportionality and existential
proportionality are preserved and reflected. Matrix vectorization is explicitly
bridged to these graph constructions; it does not replace them with a primitive.

## Basis states

Computational basis states use Boolean-register labels. The one-wire states |0⟩,
|1⟩, |+⟩ and |−⟩ have their exact standard amplitudes; normalization is supplied by
the derived 1/√2 scalar where required. General basis and uniform states include
width zero. Basis evaluation, splitting, merging and extensionality expose matrix
entries to downstream graph proofs without changing the core representation.

## Generator computations

Small-generator formulas include arbitrary-phase nullary and one-output spiders,
π two-output red spiders, green four-input spiders, parity merges, both colors of
phase-general Hopf and copy equations, and the π-red-state row-product contraction.
These are exact complex-matrix identities. Finite numerical regressions supplement
their universally quantified Lean proofs.

## Spider rules

Same-color fusion holds for arbitrary external arities and real phases when the
connecting block has positive width. The zero-connection case retains the two
independent rank-two terms; it cannot be rewritten to one fused spider. Growth,
phase appendices, splitting, dominated and crossing fusion preserve spectator
blocks and explicit arithmetic boundary transports. The red families follow from
the exact Hadamard/color-swap bridge.

Arbitrary wire-equivalence matrices and certified structural permutations are
absorbed at either spider boundary. Compact wrapping, internal cup/cap absorption,
single-wire bending and self-loop removal retain their exact unnormalized semantics.
Arbitrary state/effect operands pass through spiders bilinearly, using transpose
without complex conjugation. Angles are periodic under every integer multiple of
2π, including negative multiples. All these interfaces include empty external blocks.

## Mixed-color rules

Copying a state with phase `r * π` retains the source's coefficient depending on
the natural multiplier, output width and arbitrary target phase. `ZX.stateCopyFactor`
names that specified coefficient, and its nonzero property is proved. Output width zero
is included. π-phase movement negates the opposite spider's phase and exposes its
specified nonzero scalar rather than dropping it.

Bialgebra equations concern actual graphs and retain their √2 or inverse-√2 factors.
Hopf contraction has a factor 1/2 for each pair of shared wires; general parity
and vertical forms retain external arities, real phases and spectator bypasses.
Basis-state actions, NOT/Hadamard duality, uniform-state splitting/permutation and
triangle cancellation are exact matrix identities. Repeated merging includes the
empty tensor product and arbitrary finite wire reorderings.

## Gate graphs

`ZX.rzGate α` uses the source phase-shift convention `diag(1, exp(iα))`.
The source ZXZ Hadamard has the specified factor `exp(iπ/4)` relative to the
normalized H box. Raw forward/reverse CNOT graphs, including their source R forms,
denote `1/√2` times the corresponding unitary matrices. `cnotNormalized` and its
reverse form add an explicit finite √2 scalar graph and denote the exact SQIR CNOT.
Control reversal, swap conjugation and basis-action laws retain these factors.

## SQIR import

`ZX.ingestGate` and `ingestCircuit` reuse actual `SQIR.Gate` and `SQIR.Circuit`.
Their matrices equal the existing SQIR matrices exactly. Rational phase parameter
`q` is converted to the real angle `q * π`. Local placement also accepts arbitrary
one-wire graphs, including real-angle phase gates, nonunitary maps and zero maps.
Generated finite wire permutations implement placement at actual coordinates;
CNOT accepts any distinct finite control/target pair, in either direction, with
arbitrary spectators. Empty circuits are identity maps, including width zero.

`ingestGateRaw` and `ingestCircuitRaw` retain the source CNOT graph normalization.
For any circuit the raw matrix is `(1/√2)^cnotCount` times its SQIR matrix. Append
and dagger laws preserve that distinction. Checked raw circuits and opcode/operand
lists accept exactly the required arity, in-range positions and distinct CNOT
operands. Failure returns `none`; unlike the source natural-number fallback, an
invalid operand is not silently interpreted as an identity gate.

## Source examples

The Bell resource is exactly the unnormalized cup. Both literal source teleportation
graphs equal an identity wire for every natural outcome label, including the
Boolean measurement labels. Bell-effect and general rectangular yanking equations
are proved separately. These contracts concern selected linear branches and
unnormalized resources; they do not assert measured-program probabilities or CPTP
semantics. The raw three-CNOT graph is `1/(2√2)` times swap, while the composition
of three normalized gates is exactly swap.

## Controlizers

`ZX.controlizer d` is a recursively constructed ordinary graph with one control input
and `n+m` outputs for `d : ZX n m`. Its zero-control column is the uniform state
with every amplitude equal to one. Its one-control column is exactly
`(√2)^(n+m)` times the input-first Choi vector of `d`. `IsControlledState`,
`IsControlledScalar` and `IsControlized` distinguish these contracts; neither
branch is left implicit. `isControlized_iff_source` recovers the source's
inverse-normalized process equation after unbending the one-control column.
Exact equality of compiled controlizers is equivalent to exact equality of the
original processes. Conjugation, transpose and adjoint have corresponding
clients; transpose explicitly exchanges the Choi boundary blocks.

Composition uses a factor `(1/2)^m` when contracting an internal width `m`;
parallel composition routes the four input/output blocks explicitly. Seed graphs,
arbitrary spider arities and phases, recursion, and width zero preserve both
control branches. These contracts describe linear maps controlled in the source
sense, rather than unitary controlled gates or measured-program branches.

## Addition and universality

`ZX.add d e` is an ordinary graph with matrix `d.denote + e.denote`. It selects
the one-control column of `sumControlizer`, supplies the explicit inverse-√2
normalization for each boundary wire, and unbends the resulting state. For
controlled inputs, the sum constructor's zero-control column is still one,
while its one-control column is the sum of the operands' one-control columns.
The derived splitter and register merge are constructed independently of
universality, so this construction does not assume its own matrix-representation
theorem. Finite sums include empty and singleton cases and obey ordinary linear
algebra under composition, stack and scalar multiplication.

`stateOfVector` prepares every complex vector. `ofMatrix` bends such a vector
into a process; `ofMatrixDirect` independently sums scaled rank-one basis maps.
Both have unconditional exact matrix theorems for every `Operator n m`, including
zero, nonunitary, rectangular and vacuum operators. No arbitrary-matrix constructor
or representability premise is added to `ZX`. The scalar coefficients use the
existing exact-real mathematical synthesis; these theorems do not provide an
efficient executable numerical compiler.

## Euler decomposition

`eulerAngles` and `eulerGraph` decompose every complex 2×2 matrix satisfying
`Aᴴ * A = 1`. `denote_ofUnitaryOne` exposes the same guarantee on Boolean-register
operators. The construction removes half the argument of the determinant, recovers
the SU(2) matrix from its first row, and uses complex argument and arccos to choose
the angles. Complex argument is total, so diagonal and antidiagonal cases require
no nonzero-entry premise. The final global phase is retained by a derived scalar
graph. Color-exchanged ZXZ/XZX words have corresponding semantic conversion laws.

This is a unitary decomposition contract, distinct from arbitrary-matrix
universality. Its exact-real angle selection is noncomputable; finite matrix
examples supplement the universally quantified proof.

## Named completeness rules

SUP, E, C, BW and N concern the actual parameterized source graphs. Their helper
calculations retain the nine C/N source stages and exact scalar factors. C retains
three independent real angles. N retains six independent real parameters and the
premise
`2 * phase θ₃ * cos γ = phase θ₁ * cos α + phase θ₂ * cos β`.
In particular, N is not restricted to positive cosines, equal phases or a
single-angle special case. The two reduced state vectors are respectively
`phase (π/4) * [√2, phase θ₁*cos α + phase θ₂*cos β]` and
`phase (π/4) * [√2, 2*phase θ₃*cos γ]`, making the role of that premise explicit.

These are proved semantic equations. There is no defined inductive rule calculus
whose derivations are shown complete, and no claim here that every semantically
equal pair of diagrams is derivable using these five rules.

## Trust and current boundaries

The full project axiom audit checks transitive dependencies and permits only the
project's standard foundational axioms. There are no added proof holes or unproved
rewrite rules. The source map distinguishes responsibility coverage from
cross-language equivalence and a completeness metatheorem. Exact-real semantic definitions do not by themselves
provide efficient numerical execution.
