# Source example presentations

The example modules preserve each source presentation and distinguish its abstract
consequences from concrete interpretations. Import a selected `TensorLean.Examples.<Name>`
module or the separate `TensorLean.Examples` aggregate. Neither the semantic core nor the
generic tactic import needs these examples. The [source map](../SourceMap.md) owns exact
source responsibilities; this page states their mathematical boundaries.

## Algebraic presentations

`Frobenius` uses four labels and exactly the seven source equations. Multiplication is not
assumed commutative. Its cup is unit followed by comultiplication and its cap is
multiplication followed by counit; they are derived algebraic operations, distinct from
APROP's primitive compact cup/cap. The source's Frobenius, yanking and doubled-algebra
consequences are proved in the generated scalar theory. `Algebra` shares typed tensor-power
constructions and their derived laws rather than inserting those conclusions as new rules.

`Hopf` uses the source's twelve equations, with the extra label for an alternative antipode
retained independently. Doubled/tripled laws, antipode uniqueness and the antihomomorphism
consequences use that same presentation. Extra hypotheses of an alternative antipode remain
hypotheses of the corresponding uniqueness theorem. `sp_is_s` needs only its semantic
left-inverse premise; the source's unused literal-syntax right-inverse premise is omitted.

`Boolean` has six labels and ten source equations, including the two negation equations
that the source does not give separate base-lemma names. The three active reduction examples
use that presentation; commented-out scaling benchmarks are outside active source obligations.

These conclusions use `Theory.Equivalent`, the supported scalar-entry relation modulo the
generated native `RingCon`. They do not assert all presentation laws in an arbitrary concrete
scalar interpretation. Raw duplicate-containing selected domains remain meaningful; graph
proof steps require duplicate-free enumeration. Exact hypotheses belong to each declaration.

## Clifford+T

`CliffordT` preserves four finite presentation labels and the native equivalence with its
four concrete gate labels. The concrete interpretation extends each fixed-arity gate by
zero outside its source arity. The source declares only the Hadamard-involution presentation
equation; defining S, T and CNOT does not add their usual circuit identities as new rules.
The concrete complex Hadamard proof discharges the actual model obligation, and the crossing
rewrite example is available in both the generated theory and its concrete model.

## Abstract ZX boundary

`ZX/Signature.lean` preserves the source's twelve rational-phase rule families, including
fusion with zero connecting wires. It also retains the zero-phase one-wire Z identity.
That combination is a semantic defect of this source presentation; it is not silently
repaired by restricting fusion to a positive connecting arity.

[`ZXBoundary.lean`](../../Examples/ZXBoundary.lean) proves the consequences:

- `model_scalar_collapse`: for any commutative semiring model, two distinct supported
  values force `1 = 0`. Zero-connector fusion makes an outer product equal the two-point
  identity, and commutative multiplication forces the scalar model to be trivial.
- `equivalent_of_two_supported`: in the actual generated scalar theory, every pair of
  equally typed diagrams is equivalent whenever the selected support contains two distinct
  values. This includes the ordinary Boolean support.
- `no_complex_model_nullary_two`: even with empty selected support, the unique zero-wire
  observation contradicts a complex model whose nullary zero-phase Z spider is `2`.
  `no_standard_complex_model` specializes this to the native complex spider.
- `concrete_zero_connection_rejected`: the independently defined native calculus rejects
  the corresponding zero-connector fusion equation.

The abstract quotient construction is well-defined and its source equations and examples
remain faithfully expressible. On Boolean support the abstract teleportation equation is
therefore a consequence of a collapsed theory; it supplies no concrete quantum-correctness
evidence. The [concrete VyZX interpretation and natural-parameter teleportation proofs](VyZX.md)
stand separately and use valid native local rules with their specified amplitudes.

The [regression index](../../../Tests/TensorLean/docs/Coverage.md) identifies independent
presentation, concrete-model and boundary consumers. Validation status belongs to the dated
[T9/T10 record](../../../docs/history/2026-12-04-TensorLean-T9-T10.md).
