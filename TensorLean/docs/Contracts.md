# TensorLean contracts

TensorLean supplies tensor operations, verified symbolic transformations, interpreted
boundary hypergraphs, typed diagrams, generated scalar theories and checked automation.
The core public entry point is `import TensorLean`; automation uses `import TensorLean.Tactic`.
The source scope is recorded in
[Source map](SourceMap.md).

## Scalars and domains

[`Domain A`](../Domain.lean) stores a finite list of selected values of an arbitrary carrier.
`Domain.sum` counts repeated entries repeatedly. `Domain.Supported` is membership in that
list; `Domain.WellFormed` means it has no duplicates. Completeness in `A` is not assumed.
`support` forgets multiplicity, and `sum_eq_sum_support` identifies raw and native finite-set
sums only under the no-duplicates premise. `power n` enumerates every ordered assignment
to `n` ports with raw multiplicities; `power 0` always has one empty assignment.

The scalar APIs reuse native additive monoids and semirings, with the requirements stated
on each theorem. Symbolic products use a commutative semiring. Scalar equality is Lean equality;
a native quotient semiring can instantiate the same operations. No separate global scalar
relation or competing domain instance is installed.
The [abstract theory contract](contracts/Theory.md) describes native polynomial scalars,
generated congruences and models with supplied non-exact coefficient relations.

## Tensor operations

[`Tensor A R n m`](../Tensor/Basic.lean) is a matrix-shaped function from input and output
assignments to scalars. Inputs index rows and outputs index columns: `compose d f g` means
first `f`, then `g`, and sums `f v u * g u w` over the raw shared-boundary enumeration.
`stack` puts the left tensor's ports before the right tensor's ports. `cup` and `cap` use
equality of the two boundary blocks; `permutation` and `swap` preserve ordered port data.
`contract` sums a shared final block of input/output ports.

[`permuteInput`, `permuteOutput` and `repartition`](../Tensor/Reindex.lean) accept arbitrary
port functions, so ordinary reindexing does not impose bijectivity. `bendOutput` changes the
input/output partition without conjugating scalars. Native permutation/transpose operations
express the source's associator and reverse-function conveniences.
[`extend`](../Tensor/Dimensionless.lean) embeds a fixed-arity tensor in an arity-polymorphic
family and gives zero at either mismatched arity. `stackCopies` uses the native finite product;
its successor theorem exposes the head-before-tail order.

`Tensor.EqOn d f g` compares values on supported input/output assignments. It permits the
functions to disagree elsewhere. Composition, stacking and contraction respect this relation.
Composition is associative even for domains with duplicates. Identity composition laws require
well-formedness and conclude supported equivalence. In particular, on the raw domain `[0, 0]`,
composing one-wire identity tensors gives `2` at the selected value, so the no-duplicates
premise cannot simply be removed.

[`compose_stack`](../Tensor/Monoidal.lean) proves interchange over a well-formed selected
domain by splitting its finite sum. It is literal tensor equality for arbitrary external
assignments. [`compose_swap`, `swap_compose`, `permutation_compose` and `swap_naturality`](../Tensor/Symmetric.lean)
eliminate boundary deltas directly and conclude supported equivalence. These laws allow
symbolic boundary sizes and infinite ambient carriers. Interchange and swap naturality use
commutative scalars; delta elimination itself only needs a semiring.

[`toMatrix`](../Tensor/Matrix.lean) restricts the tensor to the finite subtype of supported
boundary assignments. `eqOn_iff_toMatrix_eq` is exact in both directions.
`toMatrix_compose` requires well-formedness because ordinary matrix multiplication counts
each intermediate index once. The matrix representation does not identify globally unequal
functions unless they agree on the selected support.

[`compose_eq_contract_stack`](../Tensor/Contraction.lean) realizes sequential composition
as contraction of a parallel product with explicitly reordered output blocks. This equality
preserves raw multiplicity and requires no well-formedness premise.

## Symbolic expressions

[`Var F n` and `Expr G F n`](../Expr/Syntax.lean) distinguish free names from `Fin n` bound
indices. Sum introduces the newest bound variable at index zero. Atom labels have ordered
lower and upper port lists; repeated ports remain repeated. Renaming/substitution lift under
each binder, shifting old indices to avoid capture. This representation covers well-scoped
terms; malformed missing identifiers are excluded by the type.

[`Expr.eval`](../Expr/Eval.lean) takes an explicit domain, an interpretation of abstract labels
on ordered value lists, and a total valuation of available variables. `eval_rename` transports
the valuation through an arbitrary simultaneous variable substitution. `eval_instantiate`
specializes this to removal of the newest bound variable. These results hold for raw domains,
including duplicates and empty domains.

[`Expr.normalize`](../Expr/Normalize.lean) produces a spine of sum binders followed by a flat
list of atomic tensors and deltas. It moves sums out of products while shifting independent
factors under the new binders. `eval_normalize` and `normalize_correct` prove universal
semantic preservation for every interpretation and valuation. The output type ensures that
no product or sum remains inside a factor. This is a prenex representation, not a canonical
decision procedure for all tensor equations.
`normalize_binders` and `normalize_factorsCount` prove that every original binder and atomic
factor is retained exactly once.

[`Expr.simplify`](../Expr/Delta.lean) recursively removes units and reflexive deltas for any
raw domain. `contractBoundLeft`/`contractBoundRight` supply capture-free substitution for a
newest-bound delta constraint. `simplifySupported` also recognizes a head delta constraining
the newest bound variable and removes that binder recursively. `eval_simplifySupported`
proves its correctness for well-formed domains and supported surrounding valuations.
[`Expr.simplifyConstraints`](../Expr/Constraints.lean) adds constraint discovery at arbitrary
factor positions and in either delta orientation. It contracts exposed binders from the
inside outward; an unconstrained inner binder can still obstruct an outer contraction.
The [automation contract](contracts/Automation.md#expression-constraints) owns this pipeline
and its tactic interface.

Delta elimination requires a well-formed domain and membership of the substituted value.
A reflexive delta under a sum still contributes the raw enumeration length; eliminating
that entire sum as `1` would change the tensor. The transformation API retains such scalars.

[`Expr.toTensor`](../Expr/Tensor.lean) interprets tagged free input/output ports as an actual
tensor. `toTensor_normalize` transports normalization to pointwise tensor equality;
`toTensor_eqOn` transports a preservation theorem conditional on supported valuations to
the exact supported relation used by tensor composition. `toTensor_renameFree` relates port
renaming to precomposition of boundary assignments. `toTensor_simplifySupported` transfers
the automatic constrained-binder elimination to supported tensor equivalence.

## Boundary hypergraphs

[`Hypergraph G V E n m`](../Graph/Basic.lean) stores a directed labelled edge for each identity
in `E`, ordered input/output port lists, and boundaries `Fin n → V` and `Fin m → V`.
Ports may repeat vertices. The whole carrier `V` belongs to the graph, including unreferenced
vertices. Incidence is well scoped by its types; injectivity, disjointness and monogamy are
not required. Source vertices are the union of references and extras; this representation
absorbs redundant extras while preserving every genuinely isolated vertex.

[`toTensor`](../Graph/Semantics.lean) sums selected assignments to all vertices, including
boundary vertices. Boundary constraints equate those internal values with the ordered external
values. Each summand multiplies interpreted labels in their edge-port order. Distinct edge
identities multiply separately even when their labels and incidence coincide. Raw assignment
weights multiply the occurrence counts of each vertex value; under `Domain.WellFormed` each
supported assignment occurs once. An isolated vertex contributes the raw domain length.
In particular, the one-wire identity graph has value `2` at its selected boundary on `[a,a]`.

`Iso` independently bijects vertices and edge identities while preserving labels, ordered
incidence and boundaries. `Iso.toTensor_eq` proves pointwise tensor equality even for raw
duplicate-containing or empty domains. This relation retains all isolated vertices and
parallel edges; tensor equality need not imply an isomorphism.
[`Related` and `RelIsomorphic`](../Graph/Relations.lean) also support a supplied generator-label
relation. Semantic preservation requires related generators to agree on supported port lists.
`mapLabels` implements the source generator homomorphism operation.

[`stack`](../Graph/Operations.lean) uses disjoint sum carriers for vertices and edges and
concatenates ordered boundaries. It interprets as tensor stacking even for raw domains.
`identify` generates a vertex equivalence from a finite list of pairs. Quotient assignments
correspond exactly to assignments agreeing on those pairs and all their transitive consequences.
The quotient retains every class, including classes with no remaining ports or edges.

`compose` glues the left output vertices to the right input vertices after separating their
carriers. `contract` identifies corresponding vertices in the final boundary blocks and
removes those boundary positions. Their interpretation theorems prove pointwise tensor equality
on a duplicate-free domain and impose no boundary-injectivity condition. A closed wire retains
its summed vertex.
Identity, permutation, swap, cup, cap and generator graphs have the corresponding supported
tensor interpretations under the same domain premise.

[`toExpr`](../Graph/Expr.lean) translates a graph with `Fin` vertex and edge carriers into a
scoped expression: one binder per vertex, one atom per edge identity and one delta per boundary
occurrence. Its tensor bridge proves pointwise equality even for raw domains with duplicates,
retaining isolated and closed components as summation binders. `toExprVia` accepts explicit
vertex and edge equivalences with `Fin` carriers, extending the same proved bridge to arbitrary
finite graph carriers, including quotients, without an implicit name-selection operation.

## Detailed contracts and validation

[Typed diagrams and checked reconstruction](contracts/AProp.md) owns the APROP syntax,
direct and graph interpretations, source-order permutations and graph-to-term interfaces.
The universal interpretation bridge gives supported tensor equivalence on a duplicate-free
domain. Successful reconstruction carries a complete graph isomorphism; candidate generation
alone carries no preservation claim.

[Checked comparison and matching](contracts/Comparison.md) owns the T4 candidate certificates,
label obligations, bounded executable searches and incidence-embedding contract. Acceptance
gives checked graph structure and the explicitly discharged label relation. Matching supplies
data for context reconstruction; it does not by itself justify a rewrite.

[Graph contexts and checked rewriting](contracts/Rewriting.md) owns T6 cuts, dangling conditions,
compact plugging, source predecessor/bypass proposals and typed rewrite helpers. Successful
decomposition certifies the entire host and the requested occurrence. A proved local rule
then preserves supported semantics under well-formedness; arbitrary generator-label relations
can be discharged separately from structural checking.

[Abstract scalar theories](contracts/Theory.md) owns signature rules, the generated
scalar-entry relation, its quotient model and sound concrete instantiation. This relation
is distinct from literal syntax, graph isomorphism and equality in an arbitrary concrete model.

[Checked automation and reflective clients](contracts/Automation.md) owns opaque-atom
reification, structural solving, cleanup, rule direction/side/occurrence control and generic
client transfer. Native computation proposes data; independent kernel checks and proved
semantic bridges justify accepted results. Generic client rules use the client's own
congruence, without assuming that relation implies exact tensor equality.

[Source example presentations](contracts/Examples.md) distinguishes abstract generated-theory
consequences from concrete quantum statements. The preserved abstract ZX presentation permits
zero-connector fusion; with two distinct supported values it forces `1 = 0` in every scalar
model and relates every pair of equally typed diagrams. Its Boolean teleportation consequence
therefore supplies no concrete quantum-correctness evidence.

[Concrete VyZX integration](contracts/VyZX.md) supplies an actual complex Boolean interpretation,
exact reflective client and certified primitive compiler. The numeric bridge uses big-endian
basis indices and output-first matrices; it preserves the source's bent Hadamards and
arbitrary-arity constant scalar labels. Concrete teleportation is proved independently of the
defective abstract presentation, retaining all natural outcome labels and specified amplitudes.

These contracts describe Lean definitions and universal theorems. The discriminating public
consumers are indexed in [regression coverage](../../Tests/TensorLean/docs/Coverage.md).
[Validation](Validation.md) gives focused and whole-project procedures.
