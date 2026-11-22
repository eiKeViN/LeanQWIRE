/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MainPipeline
public import VOQC.MainPipelineTotality
public import VOQC.MainLoop
public import VOQC.MainEmbedding

/-! # Complete checked optimization, layout, routing and validation entry points

The mathematical real-angle wrappers remain distinct from executable rational gate-list passes.
Rational conversion reports its exact domain explicitly, and every physical output retains its
logical-to-physical permutation frame.
-/
