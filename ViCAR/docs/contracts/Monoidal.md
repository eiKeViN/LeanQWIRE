# Monoidal consumer automation

The public commands connect the selected raw semantic relation to Mathlib's
monoidal coherence tools. They retain actual atoms and scalar policy while
normalizing tensor structure and its boundary transports.

## Public interface

| Command | Behavior |
| --- | --- |
| `vicar_monoidal` | Solve a supported equation in the current native monoidal category. |
| `vicar_monoidal using M` | Use exactly the lawful raw tensor `M`, reflect its relation into its hom quotient, and return the native proof to that relation. |
| `vicar_monoidal_nf` / `vicar_monoidal_nf using M` | Normalize both sides and leave the remaining native equality for further proof. |

After `vicar_monoidal_nf using M`, the goal is an equality in the selected native
quotient with a goal-local monoidal structure. Continue with `vicar_monoidal`
without another `using` selector, or with appropriate native lemmas.
The commands isolate the selected goal and do not alter another pending goal.

The implementation reuses the [C5 strong foliation](Foliation.md), including its
weak alignment of parallel layers, before native structural normalization.
This makes tensor-composition interchange available in actual raw and native
consumers. Merely invoking a native tactic, or expanding `tensorHom_def` alone,
does not supply that scheduling step.

The bridge selects `M.monoidalCategory` as data local to the current goal. It
reconstructs identities, compositions, tensors, associators and unitors with that
same choice, checks the native presentation against the interpreted goal, and
invokes Mathlib's `monoidal` or `monoidal_nf`. Native coherence supplies the pure
structural obligations. A different ambient tensor cannot substitute for `M`.

For example, the existing three-register ZX associator and inverse cancel at
arbitrary register widths while retaining the exact scalar relation:

```lean
open ViCAR VyZX

example (n m k : Nat) :
    ZX.Exact ((ZX.associator n m k).compose (ZX.invassociator n m k))
      (ZX.wires ((n + m) + k)) := by
  vicar_monoidal using ZXModel.monoidal .exact
```

## Semantic guarantees and consumers

`CategoryLaws D` and `MonoidalLaws M` are required by the raw bridge. Concrete
finite-matrix and ZX models provide their actual law instances. Equality of
raw representatives is not assumed: quotient reflection preserves exactly `D.Rel`.

The supported structural arrows are associator/unitor hom and inverse components.
The ZX adapter additionally supplies proved interpretations of the existing
`ZX.associator` and `ZX.invassociator` aliases, including their arithmetic boundary
casts. Reflexive `eqToHom`/`eqToIso` transports use the existing native reflexive-transport
lemmas. Recognized transports retain their source/target objects. Unmatched casts
remain typed atoms and are not erased merely because their types are isomorphic.

Independent consumers cover abstract native monoidal categories, arbitrary raw
models, native finite matrices and actual Exact/Projective ZX. They exercise
pentagon, triangle, naturality with arbitrary atoms, structural inverse pairs,
parallel/sequential interchange, normalized-goal continuation and tensor choices.
Distinct atoms, wrong wire permutations and scalar mismatches do not acquire a
proof through structural normalization. Exact and Projective retain their separate
relations, including the zero orbit.

## Source adaptation and native reuse

The fixed coherence extension uses explicit object words, heterogeneous lists,
canonical endpoint isomorphisms and `monarr_norm_equiv`. Its structural trimming
is not literal equality after deleting associators or unitors from a raw arrow.
Here the native free-monoidal coherence theorem and proof-producing monoidal
normalizer supply those structural obligations with the actual endpoints intact.

The source and Lean associator names have different orientations. Constructor
types and proved interpretation equations, rather than source names or reversed
internal list order, determine the correspondence. No extra UIP postulate is
introduced; Lean's equality/proof irrelevance and existing Mathlib transports
supply the necessary proof-independent equalities.

The related source helpers have explicit reuse paths:

| Responsibility | Lean home or native reuse |
| --- | --- |
| Formal structural words, normal forms and thinness | Mathlib `FreeMonoidalCategory` normalization/coherence; existing `MonoidalData.structuralMap_rel` |
| Raw syntactic layers and proper transformations | `Diagram/*`, its semantic/shape proofs and C4 congruence helpers |
| Reflection and actual consumer automation | Shared `Tactic/Diagram/*`, `Tactic/Foliation.lean`, `Tactic/Monoidal.lean` |
| Equality-arrow discrete category | Mathlib `Discrete.discreteCategory`, `Discrete.hom_eq` and hom subsingletons |
| A raw curried functor as a bifunctor | `RawBifunctor.ofCurried` and `ofCurried_map_other_order`; only the final target requires laws, so lawless indices remain supported |
| Comparison with ordinary uncurrying | `ofCurried_toQuotient` proves agreement with Mathlib `Functor.uncurry` when the indices have laws |
| Raw inverse families and lawful groupoids | Existing `IsoData`/`IsoLaws` express selected inverse pairs; native `Groupoid`/`IsIso.of_groupoid` supply lawful native instances |
| Cat and functor categories | Existing C1/C2 raw/native comparison interfaces |

Mathematical coherence, the implemented tactic's recognition range, and literal
source tactic behavior are separate claims. The source's final `monoidal mC`
tactic compares processed lists reflexively; its general correctness development
does not make that tactic a complete solver for every diagram equation.

This interface does not claim a general braided/symmetric coherence decision
procedure or a complete ZX equality optimizer. Braiding and other nonstructural
operations remain atoms unless an appropriate proved rule is used separately.
The [source map](../SourceMap.md), [regression coverage](../../../Tests/ViCAR/docs/Coverage.md)
and [validation guide](../Validation.md) identify the concrete evidence.
