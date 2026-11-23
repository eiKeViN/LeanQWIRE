"""Independently check actual SQIR/VOQC exports using only Python's standard library.

The basis bit at position q is (index >> q) & 1. H, X, Z, rational phases and CNOT are interpreted
directly on amplitude vectors, without importing the Lean evaluator or its matrices.
Every basis column and one normalized complex coherent input are checked per fixture.
"""

import argparse
import json
import math
from pathlib import Path

from .simulation import execute, operands


def is_subsequence(output, original):
    iterator = iter(original)
    return all(any(item == gate for item in iterator) for gate in output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    args = parser.parse_args()
    fixtures = json.loads(args.fixtures.read_text())
    basis_cases = coherent_cases = reduced = 0
    for fixture in fixtures:
        width, original, output = fixture["width"], fixture["input"], fixture["output"]
        assert len(output) <= len(original)
        original_positions = {q for gate in original for q in operands(gate)}
        assert all(q in original_positions for gate in output for q in operands(gate))
        original_edges = {tuple(gate[1:]) for gate in original if gate[0] == "cx"}
        assert all(tuple(gate[1:]) in original_edges for gate in output if gate[0] == "cx")
        reduced += len(output) < len(original)
        size = 1 << width
        inputs = [[complex(i == j) for i in range(size)] for j in range(size)]
        coherent = [complex(i + 1, (-1) ** i * (size - i)) for i in range(size)]
        norm = math.sqrt(sum(abs(a) ** 2 for a in coherent))
        inputs.append([a / norm for a in coherent])
        for initial in inputs:
            a = execute(width, original, initial)
            b = execute(width, output, initial)
            # Compare amplitudes directly, retaining global phase.
            error = max(abs(x - y) for x, y in zip(a, b))
            assert error < 1e-12, (fixture, error)
        basis_cases += size
        coherent_cases += 1
    assert len(fixtures) >= 4685, len(fixtures)
    assert reduced > 0
    print(f"Passed {len(fixtures)} circuits: {basis_cases} basis columns, "
          f"{coherent_cases} coherent inputs; {reduced} circuits reduced (tolerance 1e-12)")


if __name__ == "__main__":
    main()
