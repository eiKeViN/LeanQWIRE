# Shor arithmetic contracts

These contracts describe actual reversible/native circuits, their full register frames and
the clean modular-multiplication implementation used by constructed order finding. The
[source map](../SourceMap.md) owns correspondence to `RCIR.v` and `ModMult.v`;
[resources](Resources.md) counts the emitted gates.

## Reversible compiler

[RCIR/Syntax.lean](../../RCIR/Syntax.lean), [Native.lean](../../RCIR/Native.lean) and
[Symbolic.lean](../../RCIR/Symbolic.lean) use finite wire operands, explicit fresh-control
validity, executable Boolean evaluation, inverse/map/frame laws and actual native compilation.
The full basis permutation is derived from X/CNOT/controlled-gate implementations; arbitrary
permutations are not instructions. [Optimized.lean](../../RCIR/Optimized.lean) replaces generic
control recipes with existing exact native controlled-X decompositions. Full matrix equality,
operand freshness and a conservative resource bound are proved.

## Register layout and clean multiplication

For `n` data bits, the arithmetic word width is `n+2`. The physical target layout is
`data[n]`, `carry`, `flag`, `modulus[n+2]`, `accumulator[n+2]`, `constant[n+2]`.
The data block is externally BE; arithmetic working words use explicit LE coordinates.
Only data operand labels are reversed between these interfaces. No physical endian SWAP
network is emitted; scratch labels remain fixed. See [Registers.lean](../../Registers.lean),
[Endian.lean](../../Arithmetic/Endian.lean), [ModularLayout.lean](../../Arithmetic/ModularLayout.lean)
and [ModularWires.lean](../../Arithmetic/ModularWires.lean).

Every clean multiplication result restores the complete trailing workspace, including padding,
constants and flags. The workspace is `3n+8`, rather than the source's different `3n+11` layout.
The public clean encoding is data-first `|y> tensor |0 scratch>`; its whole-register BE value
is `(y%2^n)*2^w`. It does not encode `y` across the entire target.

For `N>1`, `N<2^n`, a constant coprime to `N`, and clean input data `y<N`,
`Modular.program_implements_coprime` proves the actual matrix action
`|y data>|0 scratch> -> |(C*y)%N data>|0 scratch>` for any natural unit constant, including
unreduced constants. The normalized-constant wrapper `program_implements` additionally
uses `C<N` and matches the source interface. No behavior on invalid residues is prescribed.
Constant one emits an empty list. Nonunit multiplication cannot meet the clean-unitary contract
in general; a regression proves the collision obstruction for multiplication by two modulo six.

## Arithmetic guarantees

| Circuit and canonical leaves | Established behavior |
| --- | --- |
| [Ripple.lean](../../Arithmetic/Ripple.lean) | Actual Cuccaro MAJ/UMA gates on arbitrary distinct wire lists; sum modulo word capacity; preserved addend/carry/spectators; compute-copy-uncompute carry extraction. Numeric sums bridge existing BitVec/Register representations. |
| [Compare.lean](../../Arithmetic/Compare.lean), [WordOps.lean](../../Arithmetic/WordOps.lean), [WordSemantics.lean](../../Arithmetic/WordSemantics.lean) | Bitwise complement and carry extraction, dirty-flag XOR, modular subtraction and complete restoration frames. |
| [ModularAdd.lean](../../Arithmetic/ModularAdd.lean) | Actual addition, modulus comparison, coherent subtraction, flag flip and comparison with the preserved addend. Both flags and every read-only register are restored; the target equals the modular sum. |
| [ModularSum.lean](../../Arithmetic/ModularSum.lean) | `n` data-bit-controlled additions of classically prepared residues `(C*2^i)%N`, with every preparation reversed. This replaces the source's mutable doubling/history construction while preserving its multiplication responsibility. |
| [ModularMultiply.lean](../../Arithmetic/ModularMultiply.lean), [MultiplyCleanup.lean](../../Arithmetic/MultiplyCleanup.lean), [SwapWords.lean](../../Arithmetic/SwapWords.lean) | Compute into an accumulator, physically swap the `n` data bits, then run inverse-constant computation backwards. These data/accumulator swaps are distinct from endian relabelling. |
| [ModularInverse.lean](../../Arithmetic/ModularInverse.lean) | Reuses Mathlib's extended-Euclidean `ZMod.inv`; no order/factor search supplies the inverse. |

Wire-disjointness/freshness, clean-state and valid-residue premises remain explicit in the
precise Lean declarations. [Mathematics](Mathematics.md) explains how the resulting valid-input
contract derives orbit spectra and success, without assuming global permutation equality.

The [arithmetic regressions](../../../../Tests/SQIR/Shor/docs/Coverage.md#reversible-arithmetic)
exercise native amplitudes, dirty flags, spectators, zero widths, endian transport and full
cleanup. Use [validation](../Validation.md) for focused builds and independent gate simulation.
