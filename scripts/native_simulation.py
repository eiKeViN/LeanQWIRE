"""Dense U3/CNOT state-vector interpretation shared by SQIR and VOQC checks.

Coordinate zero is the least significant basis bit. Gate angles are a*pi+b;
floating evaluation preserves the supplied global-phase convention.
"""

import cmath
from fractions import Fraction
import math


def angle(value):
    a_num, a_den, b_num, b_den = value
    return math.pi * float(Fraction(a_num, a_den)) + float(Fraction(b_num, b_den))



def u3(theta, phi, lam):
    c, s = math.cos(theta / 2), math.sin(theta / 2)
    return ((c, -cmath.exp(1j * lam) * s),
            (cmath.exp(1j * phi) * s, cmath.exp(1j * (phi + lam)) * c))



def apply_local(state, target, matrix, controls=()):
    result = state[:]
    mask = 1 << target
    for i in range(len(state)):
        if not i & mask and all((i >> q) & 1 for q in controls):
            j = i | mask
            result[i] = matrix[0][0] * state[i] + matrix[0][1] * state[j]
            result[j] = matrix[1][0] * state[i] + matrix[1][1] * state[j]
    return result



def execute(width, gates, initial):
    state = initial[:]
    for gate in gates:
        kind, q, *args = gate
        assert 0 <= q < width
        if kind == "u3":
            assert len(args) == 3
            state = apply_local(state, q, u3(*(angle(a) for a in args)))
        elif kind == "cx":
            assert len(args) == 1 and 0 <= args[0] < width and q != args[0]
            state = apply_local(state, args[0], ((0, 1), (1, 0)), (q,))
        else:
            raise AssertionError(gate)
    return state
