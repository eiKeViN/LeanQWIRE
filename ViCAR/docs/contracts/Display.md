# Live diagram display

Import `ViCAR`, open Lean Infoview, and place the cursor inside the wrapper:

```lean
import ViCAR

open CategoryTheory

example {C : Type*} [Category C]
    [MonoidalCategory C] {A B : C} (f : A ⟶ B) :
    𝟙 A ≫ f = f := by
  with_vicar_diagrams =>
    simp
```

Native goals infer their monoidal structure. Raw goals select it explicitly with
`with_vicar_diagrams using M => ...`; for example, use
`ViCAR.ZXModel.monoidal .exact` for `VyZX.ZX.Exact` equations. The choice stays
local to the wrapped proof region. The wrapper runs the enclosed tactics normally.
With `CategoryLaws D` and `MonoidalLaws M`, the panel also follows the native quotient
equality left by `vicar_to_cat` or `vicar_monoidal_nf`, retaining the selected tensor,
semantic policy and underlying object ports. Raw syntax display requires neither law bundle.

The panel shows the current equation's left and right sides. Move the editor cursor
between tactic positions to inspect their goal states. Shift-click a morphism in
Infoview to inspect its selected expression. The panel's display toggle pauses and
resumes requests. [Live examples](../../../Tests/ViCAR/DisplayExamples.lean) include
a rewrite with two different states, native Types, unequal ZX blocks, symbolic
registers, zero-wire scalars and continuation after monoidal normalization.

Each diagram's **PNG** button saves the complete styled diagram, including content
beyond the scroll window. Large images are scaled proportionally within the
[export budget](../Validation.md#live-editor-acceptance); the image is not clipped.

## Expression and layout contract

Extraction reads elaborated `Lean.Expr` values through the
[typed metadata](Foliation.md). Pretty-printed text supplies labels only. Identity,
composition and tensor recognition use the selected operations and preserve actual
source and target objects. An unrecognized morphism is a box with its known boundaries.

Composition runs from left to right; tensor factors are ordered from top to bottom.
Associators and unitors preserve flattened wire order. Recognized braidings carry
an explicit output-to-input permutation, including inverse orientation. Crossings
do not create junctions. Recognized inverse, dagger and transport arrows retain
visible annotations. An unrecognized alias remains a box.

The selected tensor unit has no ports. Concrete ZX registers of at most 32 wires
expand into individual ports; symbolic and larger registers are labelled bundles.
They are not drawn as individual qubits. Large or deeply nested expressions may
collapse to a box while retaining boundary labels. A zero-wire scalar still has
a visible box. Unsupported goals and extraction/layout failures produce diagnostics.

The frontend validates arities and permutations before connecting ports. It discards
superseded RPC responses when the cursor or selection changes. RPC work uses the
goal's saved Lean context, including its selected raw tensor. Quotient recognition
uses that tensor's explicit interpretation, rather than an ambient competing tensor.
Opaque quotient morphisms remain boxes; extracting a scene does not choose raw
representatives or modify the proof state.

## Responsibility and trust

The diagrams present a goal or a selected morphism. Displaying both sides does not
prove their equality or semantic relation. Extraction and browser rendering are
editor services; ordinary Lean proof checking continues to govern the enclosed proof.

This adapts VizCaR's equation visualization to Lean's ProofWidgets and typed expression
metadata. The upstream string parser and Coq editor protocol are replaced, rather
than translated. Selection and concrete ZX wire expansion are Lean-side extensions.
[Source map](../SourceMap.md) owns the pinned source correspondence;
[Validation](../Validation.md) owns build, layout and editor procedures.
