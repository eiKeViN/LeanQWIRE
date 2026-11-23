"""H/X/Z/rational-phase/CNOT interpretation for VOQC finite checks."""

import cmath
import math


def execute(width, gates, initial):
    state = list(initial)
    for gate in gates:
        if gate[0] == "p":
            if len(gate) != 4:
                raise AssertionError(f"Invalid phase instruction: {gate}")
            _, numerator, denominator, q = gate
            if denominator <= 0 or not 0 <= q < width:
                raise AssertionError(f"Invalid phase instruction: {gate}")
            # This is diag(1, exp(i*pi*a)), including its exact global-phase convention.
            phase = cmath.exp(1j * math.pi * numerator / denominator)
            state = [(a * phase if (i >> q) & 1 else a) for i, a in enumerate(state)]
            continue
        kind, q, *other = gate
        if kind not in {"h", "x", "z", "cx"} or not 0 <= q < width:
            raise AssertionError(f"Invalid instruction: {gate}")
        if kind == "cx":
            if len(other) != 1 or not 0 <= other[0] < width or q == other[0]:
                raise AssertionError(f"Invalid CNOT: {gate}")
            target = other[0]
            result = [0j] * len(state)
            for i, a in enumerate(state):
                result[i ^ ((1 << target) if (i >> q) & 1 else 0)] = a
            state = result
        elif other:
            raise AssertionError(f"Invalid unary instruction: {gate}")
        elif kind == "x":
            state = [state[i ^ (1 << q)] for i in range(len(state))]
        elif kind == "z":
            state = [(-a if (i >> q) & 1 else a) for i, a in enumerate(state)]
        else:
            result = state[:]
            for i in range(len(state)):
                if not (i >> q) & 1:
                    j = i ^ (1 << q)
                    result[i] = (state[i] + state[j]) / math.sqrt(2)
                    result[j] = (state[i] - state[j]) / math.sqrt(2)
            state = result
    return state



def operands(gate):
    return gate[1:] if gate[0] == "cx" else [gate[3] if gate[0] == "p" else gate[1]]
