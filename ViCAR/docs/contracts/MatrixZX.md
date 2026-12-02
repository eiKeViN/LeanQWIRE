# Finite matrices and ZX interpretation

The matrix model and the two ZX models provide concrete, closed instances for
ViCAR's categorical interfaces. Their proofs apply to arbitrary finite indices
or wire widths; finite examples supplement those universal proofs.

## Matrix indices and structural maps

`ForMathlib/CategoryTheory/Monoidal/Mat.lean` extends the existing Mathlib `Mat R`
category over a commutative semiring. A morphism from `X` to `Y` is a matrix with
source rows and target columns. Left-first composition is `A * B`.
The Kronecker tensor uses product index types; its unit is the singleton type.
Associators, unitors and braiding are graph matrices of the corresponding index
equivalences, with inverse, naturality, pentagon, triangle, both hexagons and
symmetry proved. The structures are explicit values, selected locally by consumers.

Finite index types include `Fin n` for every natural `n`, empty types, singleton
types and products of different sizes. Morphisms include rectangular, zero and
nonunitary matrices. This removes the source's out-of-range entries and
well-formedness bookkeeping: equality is on exactly the represented finite domain.
Flattening product indices can use Mathlib's `finProdFinEquiv` rather than adding
a parallel matrix representation.

Permutation and basis calculations reuse `PEquiv.toMatrix`, equivalence-matrix
multiplication, `Matrix.single` and basis extensionality. Column vectorization
uses `Matrix.vec`, whose index order is `(column, row)`; transpose swaps those
indices. Native trace identities and Kronecker/vec formulas retain all scalar
factors. The source map identifies these explicit reuse responsibilities.

## ZX relations and boundary transports

`ZXModel.data .exact` uses the existing `ZX.Exact`: equality of complete complex
amplitude matrices. `ZXModel.data .projective` uses `ZX.Proportional`: equality
up to a nonzero complex scalar. Their separate quotients reflect exactly these
relations. No arbitrary zero scalar is admitted, and the class of zero diagrams
remains present. The exact-to-projective raw functor forgets the scalar distinction
explicitly; its reverse is not asserted.

Both models use the original `ZX.wires`, `compose`, `stack`, casts and synthesized
block swaps. Objects count wires, the tensor adds widths, and its unit is zero
wires. Zero wires have a singleton register space, distinct from a zero-dimensional
matrix object. Associators and unitors are identity wires transported along
the appropriate natural-number equality. Their laws and the block-swap hexagons
are exact equalities before being weakened to the projective relation.

## Matrix interpretation

VyZX's `denote` uses output rows and input columns, with
`denote (d.compose e) = denote e * denote d`. `ZXModel.matrixMap` transposes that
matrix to the native `Mat` convention. The raw exact interpretation descends to
the faithful functor `toMat`, and matrix equality reflects back to `ZX.Exact`.
Stack uses Kronecker tensor with the contiguous-block equivalence
`SQIR.Register.splitAdd`. Its comparison isomorphism joins the two registers;
`toMatMonoidal` and `toMatBraided` are explicit Mathlib structures proving exact
interpretation preserves tensor, unit, arithmetic transports and braiding.

`MatrixProjective` uses the native action of the field's units on arbitrary finite
matrices, retaining the zero orbit. Its hom relation is precisely multiplication
by a nonzero scalar and is compatible with composition, transpose and Kronecker
tensor. The faithful ordinary functor `toProjectiveMat` interprets projective ZX
classes in this matrix quotient. `matrixMap_stack` and `rel_kronecker` supply its
tensor compatibility at the level of representatives and their scalar relations.

## Source block-sum convention

The pinned `MatrixExampleBase.v` defines `direct_sum'` with second guard
`(¬ (i <? n) || (j <? m)) && (i <? n+o) && (j <? m+p)`.
QuantumLib [declares `¬` at precedence level 75](https://github.com/inQWIRE/QuantumLib/blob/main/Prelim.v#L29),
so the [tighter disjunction](https://github.com/rocq-prover/rocq/blob/V8.19.2/theories/Init/Notations.v#L55) is
inside the negation: this means `!((i < n) || (j < m))` in Lean Boolean notation.
It selects the lower-right block, as intended.

The corresponding Lean responsibility uses `Matrix.fromBlocks A 0 0 B`, with
typed disjoint-sum indices. Boundary regressions check the source guard's actual
parse and the standard zero off-diagonal behavior. Source correspondence remains
an implementation review rather than a verified cross-language translation.

See [source correspondence](../SourceMap.md),
[regression coverage](../../../Tests/ViCAR/docs/Coverage.md) and
[validation](../Validation.md) for their separate responsibilities.
