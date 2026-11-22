"""Independently simulate actual Lean native optimized decomposition exports.

Run ExportDecompositionFixtures.lean first. Only Python's standard library is needed.
Angles are exported as exact rational a*pi+b, evaluated here independently. Coordinate
zero is the least significant basis bit. Matrices are compared with global phase retained.
"""

import argparse
import cmath
from fractions import Fraction
import json
import math
from pathlib import Path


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


def expected(spec, initial):
    name, positions = spec["name"], spec["positions"]
    parameters = [math.pi * float(Fraction(p)) for p in spec["parameters"]]
    if name == "ch":
        r = 1 / math.sqrt(2)
        return apply_local(initial, positions[1], ((r, r), (r, -r)), positions[:1])
    if name in {"cu1", "cu2", "cu3"}:
        if name == "cu1":
            theta, phi, lam = 0, 0, parameters[0]
        elif name == "cu2":
            theta, phi, lam = math.pi / 2, *parameters
        else:
            theta, phi, lam = parameters
        return apply_local(initial, positions[1], u3(theta, phi, lam), positions[:1])
    if name in {"ccu1", "ccz"}:
        a = parameters[0] if name == "ccu1" else math.pi
        return [v * (cmath.exp(1j * a) if all((i >> q) & 1 for q in positions) else 1)
                for i, v in enumerate(initial)]
    if name == "cswap":
        control, a, b = positions
        result = [0j] * len(initial)
        for i, v in enumerate(initial):
            swap = ((i >> control) & 1) and (((i >> a) ^ (i >> b)) & 1)
            result[i ^ ((1 << a | 1 << b) if swap else 0)] = v
        return result
    if name in {"c3x", "c4x"}:
        return apply_local(initial, positions[-1], ((0, 1), (1, 0)), positions[:-1])
    if name == "rc3x":
        a, b, c, t = positions
        result = [0j] * len(initial)
        for i, v in enumerate(initial):
            aa, bb, cc, tt = ((i >> q) & 1 for q in positions)
            phase = 0
            if aa and bb:
                phase = (0 if tt else math.pi) if cc else (3 * math.pi / 2 if tt else math.pi / 2)
            output = i ^ ((1 << t) if aa and bb and cc else 0)
            result[output] = cmath.exp(1j * phase) * v
        return result
    if name in {"rtx", "crtx", "c3sqrtx"}:
        a = math.pi / 2 if name == "c3sqrtx" else parameters[0]
        z = cmath.exp(1j * a)
        matrix = (((1 + z) / 2, (1 - z) / 2), ((1 - z) / 2, (1 + z) / 2))
        return apply_local(initial, positions[-1], matrix, positions[:-1])
    raise AssertionError(f"Unknown expected decomposition: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    args = parser.parse_args()
    fixtures = json.loads(args.fixtures.read_text())
    counts = {"ch": 3, "cu1": 5, "cu2": 6, "cu3": 6, "ccu1": 17,
              "cswap": 17, "ccz": 13, "c3x": 31, "rc3x": 18,
              "rtx": 3, "crtx": 7, "c3sqrtx": 55, "c4x": 105}
    basis_cases = coherent_cases = 0
    maximum_error = 0.0
    covered = set()
    for fixture in fixtures:
        spec, gates = fixture["spec"], fixture["gates"]
        name, width = spec["name"], spec["width"]
        covered.add(name)
        assert len(gates) == counts[name], (name, len(gates))
        assert len(set(spec["positions"])) == len(spec["positions"])
        assert all(0 <= q < width for q in spec["positions"])
        size = 1 << width
        inputs = [[complex(i == j) for i in range(size)] for j in range(size)]
        coherent = [complex(i + 1, (-1) ** i * (size - i)) for i in range(size)]
        norm = math.sqrt(sum(abs(x) ** 2 for x in coherent))
        inputs.append([x / norm for x in coherent])
        for initial in inputs:
            actual, target = execute(width, gates, initial), expected(spec, initial)
            error = max(abs(x - y) for x, y in zip(actual, target))
            assert error < 1e-12, (spec, error)
            maximum_error = max(maximum_error, error)
        basis_cases += size
        coherent_cases += 1
    assert set(counts) == covered, ("Missing or unexpected decomposition families", covered)
    print(f"Passed {len(fixtures)} actual decomposition words across {len(covered)} families: "
          f"{basis_cases} basis columns and {coherent_cases} coherent inputs "
          f"(maximum error {maximum_error:.3g}, tolerance 1e-12)")


if __name__ == "__main__":
    main()
