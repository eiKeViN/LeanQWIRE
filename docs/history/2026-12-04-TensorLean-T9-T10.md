# TensorLean T9/T10 integration and acceptance

This record covers source examples, the concrete VyZX bridge and final integration work.
It starts from merged main commit `55c7cb2fcbc30588f1353755ff18903bab6a9887`, tree
`92f087d7d8c652aa942e2cc4ada26ab06df464ba`, on the working branch
`work/tensorlean-t9-t10-20261204`. The checked implementation is
[commit `9ace9c1`](https://github.com/eiKeViN/LeanQWIRE/commit/9ace9c1b73f0005e651fd357b6b54c8059216bb8),
tree `f237875be3dca1a42ebbed010d05438e95783dfe`, identical to the local source checkpoint.
The subsequent T10 commit contains documentation and evidence only. All final whole-project
checks below passed. Hosted CI was not dispatched.

Current guarantees live in the [example contract](../../TensorLean/docs/contracts/Examples.md),
[concrete VyZX contract](../../TensorLean/docs/contracts/VyZX.md),
[automation contract](../../TensorLean/docs/contracts/Automation.md) and
[source map](../../TensorLean/docs/SourceMap.md).

## Source responsibility closure

The pinned TensorRocq revision contains 52 Coq `.v` files. Forty-two theory files, including
pure re-export facades, belong to the T1–T8 responsibility map. The remaining ten are the
six top-level example files and four `Examples/ZX/` bridge files now individually mapped in
the source ledger. This is responsibility coverage by Lean counterparts, native reuse and
explicit adaptations; it is not a claim of line-by-line transplantation or machine-checked
Coq-to-Lean equivalence.

The example presentations retain seven Frobenius equations, twelve Hopf equations, ten
Boolean equations, the single declared Clifford+T Hadamard equation and twelve abstract
ZX rule families. Derived conclusions are proved from those presentations rather than
inserted as additional rules. Frobenius has 25 active named source goals, Hopf 32 and
Boolean eleven. The ledger separately lists all sixteen concrete VyZX goals and their
exact or specified-factor relations. Commented-out Boolean scaling workloads remain outside
active acceptance. Hopf alternative-antipode uniqueness drops the source's unused literal
right-inverse premise and proves the stronger semantic left-inverse statement.

Shared `Examples/Algebra.lean` derives tensor-power laws from explicit source-law premises.
Selected-domain interchange is proved by finite sums in `Tensor/Monoidal.lean`.
`tensor_subst` supplies composition/stacking congruence at explicit syntax subterms, including
symbolic arities and raw selected domains. It complements checked graph-occurrence rewriting;
its occurrence numbers use syntax preorder rather than graph placement enumeration.

## Abstract ZX source defect

The source abstract ZX signature retains unrestricted zero-connector fusion and the
zero-phase one-wire Z identity. The new boundary module proves a stronger failure than
disagreement with the usual complex nullary spider: any commutative semiring model with two
distinct supported values must satisfy `1 = 0`. Applying this to the presentation's actual
generated scalar model proves that all equally typed diagrams are equivalent on such support.

The argument forces the outer product of a `1 → 0` and a `0 → 1` Z tensor to equal the
two-point identity. Its two diagonal entries are one and its two off-diagonal entries zero;
commutative multiplication identifies their products, giving one equal to zero.
The nullary zero-phase spider independently yields `2 * 2 = 2` under unrestricted fusion,
contradicting standard complex semantics even on an empty selected domain.

`model_scalar_collapse`, `equivalent_of_two_supported`, `no_complex_model_nullary_two`,
`no_standard_complex_model` and `concrete_zero_connection_rejected` are kernel-checked
results, with separate public consumers. The original abstract rules have not been silently
strengthened to positive-wire fusion. The abstract Boolean teleportation consequence is
therefore vacuous as quantum-correctness evidence. The concrete VyZX interpretation and
teleportation proofs use independently valid local rules and stand separately.

## Concrete bridge and actual automation use

The concrete adapter interprets every native diagram as a complex tensor over `[false,true]`.
Every Boolean assignment is supported. Exact supported tensor equality reflects to native
matrix equality, equivalently source `proportional_by_1`; the reverse implication is also
proved for this concrete instance. Specified-factor and existential projective relations
remain separate.

Native registers are already Boolean functions. The direct bridge exchanges the input-first
tensor's two arguments to produce output-first native matrices. Numeric matrices have
`2^m` output rows and `2^n` input columns. The existing big-endian bitvector equivalences give
the vector and finite-matrix inverse bridges, with the explicit source coordinate formula
`testBit i (n - 1 - q)`. Written composition `f` then `g` becomes `matrix g * matrix f`.
Rectangular and asymmetric-bit consumers detect an accidental transpose or reversed bit order.

The source Hadamard label supports every arity with `n + m = 2`, including both state/effect
bends. A scalar label is constant at every arity. Native primitive graphs are actually
constructed with proved denotation: canonical spiders, the one-wire box and nullary scalar
are retained, while other Hadamard/scalar arities reuse native verified matrix universality.
Structural quotation covers all ten native constructors and derived scalar/cast/wire forms.
Recursive primitive compilation and the native quotation/compiler round trip are proved.

All sixteen concrete source goals retain their original amplitudes. The raw factors are
`1/√2` for X-over-Z bialgebra, `1/2` for Hopf and raw double CNOT, and `1/(2√2)` for three
raw CNOTs versus swap. Both teleportation theorems quantify over all natural outcome labels.
The second proof uses local Bell laws, an actual `tensor_vyzx` compact-graph proof and
`tensor_vyzx_rw` phase-cancellation steps; it does not call the existing final native second
teleportation theorem. Other matching goals explicitly reuse native results. Public tests
also reject phase/scalar erasure and require `.to_scale` before a proportional rewrite.

The semantic core, generic tactics and concrete entries remain separate imports. The
`CoreImport` consumer rejects a transitive VyZX or ViCAR import from the core plus generic
automation. Source examples have a separate public aggregate and owning test aggregate.

## Focused evidence

The working environment uses the unchanged pinned toolchain/dependencies and restored
dependency caches. The following focused outcomes were observed during development; elapsed
module times are host observations under concurrent work, not cold-build or peak-memory claims.

| Scope | Observed result | Elapsed evidence |
| --- | --- | --- |
| Shared algebra | Six doubled monoid/comonoid laws compile | Module approximately 108 s |
| Frobenius | All 25 active source goals and five consumers compile without own warnings | Module approximately 182 s; consumers 8.2 s |
| Boolean | Eleven active source goals, ten presentation rules and six consumers compile | No separate timing retained |
| Clifford+T | Concrete model and fifteen consumers compile | No separate timing retained |
| Abstract ZX | Source examples and ten consumers compile | Example module approximately 18 s |
| Abstract/concrete ZX boundary | Collapse, no-model and native rejection theorems and consumers compile | No separate timing retained |
| Concrete bridge | Indexing, semantics, primitive bundle and public bridge consumers compile without own warnings | Latest focused rebuild: 1.7 s, 5.4 s, 2.5 s and 2.4 s respectively |
| Concrete source VyZX | Sixteen source goals, wrapper and fifteen consumers compile without own warnings | No separate timing retained |
| Independent convention acceptance | BE indices, rectangular entries, label arities, raw factors and natural-parameter teleportation compile | Consumers approximately 3.2 s |
| Hopf | All 32 source goals and fifteen consumers pass, without own warnings | Final cached-helper aggregate 6.656 s; main module 3.1 s, consumers 1.2 s |

The earlier native `VyZX.CoreRules.Structure` and `VyZX.Permutations.Embedding` warnings
were replayed by focused bridge builds; they are not new warnings in the bridge modules.
No phase timings have been added together or treated as a pipeline latency. Final
expensive-example resource measurements are retained in
[the resource data](data/TensorLeanT10Resources.json). A fresh Python wrapper records wall
time using `time.monotonic` and maximum child RSS using Linux
`resource.getrusage(RUSAGE_CHILDREN).ru_maxrss`, in KiB. This is the maximum single child or
descendant, not the sum of simultaneously resident processes. Dependency artifacts were
reused and the recorded commands identify the focused targets.

| Successful focused target | Wall time | Maximum child RSS |
| --- | ---: | ---: |
| HopfConvolution | 33.175 s | 2,581,984 KiB |
| Hopf.DoubleCoherence | 5.282 s | 1,012,536 KiB |
| Hopf.TripleCoherence | 6.395 s | 1,052,944 KiB |
| Hopf.Coherence | 17.135 s | 1,876,860 KiB |
| HopfAntipode | 41.961 s | 3,392,776 KiB |
| Hopf source and consumers, helpers cached | 6.656 s | 1,259,680 KiB |

An earlier combined graph-coherence attempt failed with Lean exit 137 and maximum child
RSS 7,922,512 KiB. Its large whole-diagram certificates were replaced by native interchange,
permutation and coordinate arguments. The successful rows have different scopes and caches
and are not a controlled speedup comparison. They demonstrate accepted versions of the
required source equations at the recorded resource use. Small structural graph certificates
remain where useful. Scheduling was serialized without increasing proof budgets.

The existing automation-phase benchmark was rerun against the final code. All
[24 rows](data/TensorLeanT10Automation.csv) matched their independently asserted expectations,
including changed-label and retained-loop rejection certificates. Native search, supplied-map
kernel admission, tactic elaboration and outer admission remain separate measurements; the
rows overlap and must not be added to infer total latency. Imports and compiled artifacts
were reused. The very short Python regression run completed during benchmark setup; these
are host observations, not an isolated-machine comparison.

## Final gate status

An initial cold serial-prerequisite attempt for
`HeisenbergLogic.Applications.SteaneQEC.ZZ0` was killed with exit 137 while source-example
compilers were also active. It was not recorded as a successful check. An isolated retry
then passed the entire chain in 266.428 s; the maximum single-child resident set was
7,216,996 KiB (approximately 6.88 GiB). It reused dependency artifacts and the earlier
successful ZIdentity artifact, while the remaining seven certificate leaves were checked
afresh. Temporary Lake weak arguments `-j1 -DElab.async=false` serialized Lean scheduling;
they changed neither proof budgets nor kernel checking and are removed before the final gate.

| Required evidence | Status to fill from the final implementation |
| --- | --- |
| Serial SteaneQEC prerequisite retry | Passed, 7,842 jobs, 266.428 s; maximum single-child RSS 7,216,996 KiB |
| Serial GraphBenchmarks prerequisite | Passed, 7,874 jobs, 813.656 s; maximum single-child RSS 7,217,232 KiB |
| Generated audit wiring check | Passed; generated wiring is current |
| Default `lake build` | Passed, 10,296 jobs, 529.992 s, original configuration restored |
| Transitive axiom audit | 28,085 imported project declarations checked; only `propext`, `Classical.choice`, `Quot.sound` |
| Fresh whole-project source coverage | All 1,066 discovered project modules loaded and selected; fresh reporter passed in 22.259 s |
| Project Python regressions | All 31 passed |
| Documentation links/anchors and whitespace | Passed for changed documentation and the complete staged diff |
| Checked code revision | `9ace9c1b73f0005e651fd357b6b54c8059216bb8`; tree `f237875be3dca1a42ebbed010d05438e95783dfe` |

The [whole-project completion gate](../Validation.md#final-whole-project-checks) passed on
this implementation, with unchanged toolchain/dependency pins. No proof holes, new axioms,
`native_decide` or raised proof budgets were introduced. The abstract ZX limitation above is
an explicit source finding, not an omitted check or an assumed concrete model.
No hosted CI run was dispatched.
