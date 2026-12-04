# Concrete VyZX integration

Import `TensorLean.Adapter.VyZX` for the concrete bridge, `TensorLean.Tactic.VyZX` for native
diagram tactics, or `TensorLean.Examples.VyZX` for the concrete source examples. These entries
depend on native VyZX; the semantic core and generic automation imports remain independent.
The [source map](../SourceMap.md#concrete-vyzx-goals) owns the sixteen source-goal correspondences.

## Tensors, matrices and basis indices

[`Indexing.lean`](../../Adapter/VyZX/Indexing.lean) selects the complete duplicate-free Boolean
domain `[false, true]`. Every Boolean boundary assignment is supported, so `Tensor.EqOn` is
ordinary function equality in this instance. Native VyZX already uses Boolean function
registers `Fin n → Bool`; the direct bridge exchanges the tensor's two arguments.

| Representation | Rows | Columns | First `f`, then `g` |
| --- | --- | --- | --- |
| `Tensor Bool ℂ n m`, restricted `Tensor.toMatrix` | Inputs | Outputs | Tensor contraction in written order |
| Native `VyZX.Operator n m`, `matrixOfTensor` | Outputs | Inputs | `matrixOfTensor g * matrixOfTensor f` |
| `numericMatrix` | `Fin (2 ^ m)` outputs | `Fin (2 ^ n)` inputs | `numericMatrix g * numericMatrix f` |

`matrixOfTensor` and `tensorOfMatrix` are inverse conversions. Their theorems preserve
composition, stacking and transpose; `native_toMatrix_transpose` explicitly relates the
supported input-first matrix to the output-first native matrix. `numericMatrix` and
`tensorOfNumeric` are inverse finite-matrix conversions and preserve composition and transpose.
The finite indices exclude out-of-range coordinates rather than adding a total matrix's
zero-outside-range convention.

`basisEquiv` reuses the native Boolean-vector/bitvector and bitvector/finite-number
equivalences. Coordinate zero is the most significant bit. `basisEquiv_symm_apply` proves
that decoding index `i` at coordinate `q` gives `Nat.testBit i.val (n - 1 - q.val)`, and
`basisEquiv_coordinate` proves the reverse coordinate law. Leading zeros and the unique
empty register are retained. Rectangular consumers distinguish both orientation and bit order.

## Concrete generator meanings

[`Semantics.lean`](../../Adapter/VyZX/Semantics.lean) supplies labels for Hadamard, Z spider,
X spider and an arbitrary complex scalar. Spider phases are arbitrary real values, with
`phase_eq_iff` identifying native phase equality exactly with an integer multiple of `2π`.
The label setoid retains the two spider colors and exact scalar values. Interpretation
compatibility is proved without deciding real or complex equality.

The label arities follow the source's arity-polymorphic interpretation:

- Hadamard is supported whenever `n + m = 2`, including `0 → 2` and `2 → 0`; other totals
  give zero. This is not fixed-arity extension of the `1 → 1` gate.
- A scalar label `c` is the constant tensor `c` at every input/output arity.
- Z and X labels denote their native spider matrices at every arity, including zero wires.

[`generator`](../../Adapter/VyZX.lean) chooses native spider graphs, the ordinary Hadamard
box at `1 → 1`, and `ofConst` at `0 → 0`. Other Hadamard/scalar arities use native VyZX's
proved universal matrix compiler. `generator_denote` and `generator_semantics` certify the
resulting actual native graphs; desired semantic behavior is not assumed as a bundle field.

## Exact reflection and specified amplitudes

`semantics` interprets a native diagram as an input-first complex tensor. The concrete
`adapter` uses `VyZX.ZX.Exact`, hence complete matrix equality and the source's
`proportional_by_1`. `exact_iff_semanticEq` proves both directions. This concrete converse
is stronger than the generic `DiagramAdapter` interface, which only requires reflection.

`ProportionalBy c d e` instead states `d.denote = c • e.denote` with `c ≠ 0`.
`Proportional d e` existentially hides that factor. These relations remain separate from
the exact adapter. The source raw gadgets retain factors `1/√2` for X-over-Z bialgebra,
`1/2` for Hopf contraction and raw double CNOT, and `1/(2√2)` for three raw CNOTs versus
swap. Replacing those gadgets by normalized gates would change the stated equations.

Both concrete teleportation conclusions quantify over every `a b : ℕ`, not only Boolean
outcomes. The second proof uses local Bell equalities, a TensorLean-checked compact yanking
step and native phase-cancellation rules through the TensorLean rewrite engine. It does
not invoke the existing final native second-teleportation theorem. These concrete proofs
are independent of the [defective abstract ZX presentation](Examples.md#abstract-zx-boundary).

## Native quotation and automation

`quote` and `reify` give an exact structural quotation of every native diagram built from
its ten constructors. Additional `quote_wires`, `quote_ofConst`, `quote_scale` and `quote_cast`
lemmas retain derived expressions without evaluating their scalar-synthesis choices.
`primitives` constructs and certifies every APROP primitive, including arbitrary finite wire
equivalences. `semantics_denote` proves recursive compiler correctness, and
`denote_reify_exact` gives the native quotation/compiler round trip.

[`Tactic/VyZX.lean`](../../Tactic/VyZX.lean) constructs those quotation certificates and exposes
the exact native goal to the existing checked APROP graph engine:

| Entry | Behavior |
| --- | --- |
| `tensor_vyzx` | Quote an exact native goal and run structural graph checking. |
| `tensor_vyzx_rw h at lhs occurrence 0` | Quote an exact native rule and use the APROP checked rewrite engine; direction and side controls follow `tensor_rw`. |
| `tensor_vyzx_clean` | Quote and apply verified syntax cleanup. |

Real phases and complex scalar labels remain opaque mathematical expressions. A proportional
rule must first expose its factor as a scalar graph, for example `h.to_scale`; the wrapper
does not erase amplitudes. Structural search remains partial and does not decide phase
equivalence, matrix equality or arbitrary quantum identities. Proof generation and rejection
guarantees are those of the [automation contract](Automation.md).

Public consumers are indexed in [regression coverage](../../../Tests/TensorLean/docs/Coverage.md).
See [validation](../Validation.md#source-examples-and-concrete-vyzx) for focused commands and
the [T9/T10 record](../../../docs/history/2026-12-04-TensorLean-T9-T10.md) for acceptance status.
