# Core categorical automation

The public `import ViCAR` entry point exposes three proof-producing commands.
They reason in a native Mathlib category or in the exact hom quotient of selected
raw data. Sequential composition executes the left arrow first.

## Relation bridge and simplification

| Command | Effect |
| --- | --- |
| `vicar_to_cat` | Convert a syntactic `D.Rel f g` goal to `D.quotientMap f = D.quotientMap g`, interpreting raw composition, identity and explicitly selected tensor operations. A native equality already uses the target representation. |
| `vicar_to_cat using D` | Select raw data explicitly when the goal spells a concrete relation, such as `ZX.Exact` or a setoid map relation. The selected relation must match the proposition. |
| `vicar_to_cat at h ⊢` | Convert the named hypothesis and target. Standard Lean locations select other local hypotheses or the target. |
| `vicar_simp` | Bridge the selected relation, then simplify category identities, composition parentheses and inverse pairs with actual inverse evidence. |
| `vicar_simp using D [rules] at h ⊢` | Select data, supply additional simplification rules and choose locations. `using D`, the rule list and the location are individually optional. |

The bridge uses `CategoryData.quotientMap_eq_iff`, so equality after conversion
means exactly the original semantic relation. It does not assert equality of raw
representatives. `CategoryLaws D` is required; operations alone cannot authorize
the conversion. A converted hypothesis is an equality in that same quotient.
The working goal after a partial tactic may therefore be a quotient equality;
the generated proof term returns its eventual proof to the original relation.
`quotientMap_tensorHom` retains each raw tensor as its explicit
`MonoidalData.quotientTensor`, allowing congruence beneath that tensor without
selecting a native `MonoidalCategory` instance on the quotient.

Consumer operations can supply additional proved interpretation equations through
the scoped `vicar_transport` attribute. Use `attribute [local vicar_transport] lemmaName`
to register an existing theorem locally. The bridge considers these equations only
at a `quotientMap` boundary and accepts a rewrite only when its application leaves
no additional proof goals. Its generic equations interpret identity, composition
and an explicit raw tensor. The ZX consumer registers `ZXModel.quotientMap_stack`
to recognize concrete `ZX.stack` under either scalar policy: selecting `data mode`
alone does not specify that tensor.

`vicar_simp` uses categorical normalization and recorded inverse laws. An arbitrary
pair of arrows is not assigned inverse laws. For raw arrows, `IsoLaws I` supplies
the evidence for cancelling `I.hom` and `I.inv`; the structural inverse instances
are derived from the selected `MonoidalLaws` or `BraidedLaws`. User-supplied rules
remain proofs with their original premises.

For example, the same unit law can be used with either ZX scalar policy:

```lean
example {n m : Nat} (f : VyZX.ZX n m) :
    VyZX.ZX.Exact ((VyZX.ZX.wires n).compose f) f := by
  vicar_simp using (ViCAR.ZXModel.data .exact)

example {n m : Nat} (f : VyZX.ZX n m) :
    VyZX.ZX.Proportional ((VyZX.ZX.wires n).compose f) f := by
  vicar_simp using (ViCAR.ZXModel.data .projective)
```

Selecting `.exact` cannot use a merely projective rule. The
[matrix and ZX contract](MatrixZX.md#zx-relations-and-boundary-transports) owns
the scalar distinction, including retention of the zero orbit.

## Associative rewriting and selection

`vicar_assoc_rw [rules]` finds a composition interval after flattening parentheses,
reassociates to expose it, and applies the rules. `← h` reverses a rule.
Raw relation rules are lifted into the selected quotient with their quantified
parameters and conditional premises retained. Unsupplied premises become proof
obligations rather than being silently accepted.

Without an explicit interval, each rule searches afresh in the equation produced
by the preceding rule. The batch stops when that equation is solved, leaving any
conditional proof obligations for the caller; remaining rules are then skipped.
An unmatched rule that is actually attempted causes failure. With an explicit
interval, the rule list rewrites within that selected expression.

| Form | Selection |
| --- | --- |
| `vicar_assoc_rw [h]` | First matching interval, searching the goal's left side before its right side, then increasing start position and interval length. |
| `vicar_assoc_rw [h] using D` | The same search after explicitly selecting raw data for the target and raw rules. |
| `vicar_assoc_rw [h] at_lhs i j` | Arrows `i` through `j` on the left side of the target. |
| `vicar_assoc_rw [h] at_rhs i j` | Arrows `i` through `j` on the right side of the target. |
| `vicar_assoc_rw [h] at H` | First matching interval in the local equation `H`. |
| `vicar_assoc_rw [h] at H lhs i j` | Arrows `i` through `j` on the left side of `H`. Use `rhs` for its right side. |

When both are supplied, `using D` precedes the selection, for example
`vicar_assoc_rw [h] using D at_lhs 2 3`.
Indices start at one and satisfy `1 ≤ i ≤ j ≤ n`, where `n` is the number of
arrows after flattening the selected side's composition tree. Identity arrows
count; an outer tensor expression counts as one arrow. Matching can recurse
inside a selected tensor expression, retaining the actual chosen quotient tensor.
Parentheses do not affect indices.
Invalid bounds, incompatible endpoints, an unmatched rule or a rule in a different
selected relation cause tactic failure.

For repeated occurrences, the interval makes the choice explicit:

```lean
open CategoryTheory

example {C : Type*} [Category C] {X : C} (f g k t : X ⟶ X)
    (h : f ≫ g = k) :
    ((f ≫ g) ≫ (f ≫ g)) ≫ t = (f ≫ g) ≫ (k ≫ t) := by
  vicar_assoc_rw [h] at_lhs 3 4
  simp only [Category.assoc]
```

This rewrites the second `f ≫ g`. The right side is not selected for rewriting.
The same operation on a hypothesis uses `at H lhs 3 4`; the target remains its
own proposition.

For explicit reassociation without a user rewrite rule, run `vicar_to_cat` and
use native conversion: `conv_lhs => simp only [Category.assoc]` associates the
left side to the right; `conv_lhs => simp only [← Category.assoc]` associates it
to the left. `conv_rhs` selects the right side, and `conv at H => lhs; ...`
selects the left side of a local equation. These operations supply the source's
standalone reassociation duties through Lean's existing conversion interface.

## Semantic helpers

[`Classes/Category/Rewrite.lean`](../../Classes/Category/Rewrite.lean) supplies
relation reflexivity, symmetry, transitivity and replacement, together with
one-sided composition congruence. Existing `CategoryLaws.comp_congr` owns
two-sided composition congruence.

[`Classes/Monoidal/Rewrite.lean`](../../Classes/Monoidal/Rewrite.lean) supplies
one-sided tensor congruence, four ways to split a tensor with a composite argument,
the two disjoint-action interchange formulas and identity-whiskered composition.
These cover the mathematical responsibilities of upstream `GeneralLemmas.v`.
Raw and quotient inverse-cancellation lemmas both require actual `IsoLaws`.
No helper installs an ambient quotient monoidal structure.

## Scope

The categorical engine uses native category laws and Lean conversion proofs,
with Mathlib's `Reassoc` support for rules in a longer composition.
Association of sequential composition changes parentheses
between arrows; it does not insert object-level tensor associators or unitors.
The [typed foliation](Foliation.md) and [monoidal consumer](Monoidal.md) interfaces
supply tensor-layer and structural normalization. Editor display remains a separate
work package. Native arithmetic
and matrix tactics may be used directly for concrete examples; this interface
does not reproduce the source's matrix printers or boolean/modular Ltac utilities.

The [regression coverage](../../../Tests/ViCAR/docs/Coverage.md) and
[validation guide](../Validation.md) identify actual tactic consumers and checks.
