# Typed diagrams and foliation

The diagram representation preserves raw morphisms, their actual source and target,
and an explicitly chosen tensor. Foliation organizes those morphisms into sequential
layers; it does not assert equality of raw representatives.

## Representations and interpretation

`Diagram.Expr M A B` has atoms, identity, sequential composition and tensor. An atom
stores the original `D.Hom A B`, including any structural arrow or boundary cast.
`Diagram.Layer` has no composition constructor. `Diagram.Layers` is a dependent
sequence whose adjacent objects agree; its empty sequence denotes the identity.
These data and their interpretation require no category or monoidal laws.

Correctness uses `CategoryLaws D` and `MonoidalLaws M`. The results compare
interpretations in the original `D.Rel`, so Exact ZX preserves full amplitudes
and Projective ZX retains precisely its existing nonzero-scalar equivalence.
Neither normalization chooses a competing global tensor instance.

## Weak, strong and trimmed layers

| Operation | Output and interpretation |
| --- | --- |
| Weak foliation | Append sequential subexpressions; zip parallel sequences from their inputs, padding the shorter sequence with typed spectator identities. No layer contains composition. |
| Strong foliation | Serialize parallel operations from left to right, preserving spectator objects. Each layer has at most one generator. Structural arrows and unknown atoms count as generators. |
| Identity trimming | Remove syntactically identity-only layers. An opaque atom is retained even when its denotation happens to be an identity. Necessary identities within a nonempty parallel layer remain. |

The algorithms preserve the binary tensor parenthesization and actual object
boundaries. They do not flatten object expressions by assuming associativity is
judgmental equality. Empty schedules, tensor units and zero-wire consumers use
the same typed operations as other inputs.

Soundness and shape are separate guarantees. The interpretation theorems hold
for every typed input; the strong-layer and trimmed-layer predicates describe
the produced sequences. No uniqueness, confluence or complete equality decision
procedure is claimed.

## Public tactics and retained metadata

All commands are available through `import ViCAR`.

| Command | Effect |
| --- | --- |
| `vicar_foliate weak using M` | Align parallel layers on both equation sides using the selected raw tensor. |
| `vicar_foliate strong using M` | Generate a sequential expression with at most one recognized generator per layer. |
| `vicar_trim using M` | Weak-foliate and remove syntactically empty layers. `Layers.trim` is also available independently for existing layer sequences. |
| `... at_lhs` / `... at_rhs` | Transform only the selected equation side. |
| `... at H` / `... at H lhs` / `... at H rhs` | Transform a local equation or one of its sides, preserving the target and later local rules. |

Omit `using M` for an explicitly typed native hom in a native monoidal category.
For a raw consumer, the selector is **monoidal data**, including both the raw
relation and actual tensor choice; C4's `using D` instead selects category data.
The commands leave an equation containing the concrete normalized arrow. They
do not silently close it: callers can inspect, rewrite or finish that equation.

For example, an actual arbitrary-width exact ZX diagram can be layered as follows:

```lean
open ViCAR VyZX

example {n m k p q r : Nat}
    (f : ZX n m) (g : ZX m k) (h : ZX p q) (i : ZX q r) :
    ZX.Exact ((f.compose g).stack (h.compose i))
      ((f.stack h).compose (g.stack i)) := by
  vicar_foliate weak using ZXModel.monoidal .exact
  vicar_simp using ZXModel.data .exact
```

`vicar_diagram%[M] f` exposes reflected typed syntax when its endpoint objects
are determined. Goals supply their boundaries explicitly, including when hom
types alone do not identify the underlying objects.

The shared elaborated-expression reifier stores source, target, the original
Lean expression, reflected typed syntax, operation kind and children. Visible
associators, unitors, braiding, inverse, dagger and casts have presentation tags;
these tags never authorize an equation. Unknown operations remain typed opaque
atoms. This interface is available to future display clients without parsing
pretty-printed text.

Only the selected record projections are reduced to recognize actual operation
heads. A definition hiding a composite is still an atom. Native whiskering and
`tensorHom` need not be definitionally equal: native `tensorHom_id` and
`id_tensorHom` can reconcile their presentations where needed.

`Expr.nodeCount`, `Expr.layerDepth`, `Layers.length` and generator counts expose
size information. `Layers.length_zip` proves maximum parallel depth;
`Expr.length_weak` identifies weak depth with `layerDepth`. These bounds describe
layers, not a claim of constant proof-checking time or a linear total output size.

## Source adaptation

Main's weak fencepost algorithm aligns parallel layers, whereas its strong
fencepost algorithm serializes them. The Lean representation retains this
operational distinction and supplies formal output predicates.

The coherence extension's `trim_foliate` also removes structural arrows, under
`monarr_norm_equiv`: endpoints are adjusted by canonical structural transports.
That operation is not an equality between the original raw arrows after simply
deleting associators and unitors. Identity trimming here retains those arrows;
the [monoidal automation contract](Automation.md) records the structural
normalization replacement once its consumer interface is available.

The source's reversed internal lists and associator naming do not determine
physical wire order. Lean constructors and their source/target types determine
interpretation; ordinary tensor order remains left to right.

The [source map](../SourceMap.md) owns the pinned references and responsibility
mapping. [Regression coverage](../../../Tests/ViCAR/docs/Coverage.md) and
[validation](../Validation.md) identify executable consumers.
