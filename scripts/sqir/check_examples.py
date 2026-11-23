"""Check actual emitted SQIR example instructions against independent state specifications.

Only the Python standard library is used. ExportExampleFixtures.lean reflects the actual
native lists, including U3 angles as rational a*pi+b. Coordinate zero is the least significant
bit. All comparisons retain global phase. These finite checks supplement the Lean proofs.
"""

import argparse
import json
import math
from pathlib import Path

from scripts.native_simulation import execute


def basis(width, index):
    return [complex(i == index) for i in range(1 << width)]


def expected_qec(error, alpha, beta, flipped=False):
    # Source syndrome order: wire3,wire4 = 00,01,10,11.
    syndrome = [0, 16, 8, 24][error]
    state = [0j] * 32
    state[syndrome + int(flipped)] = alpha
    state[syndrome + int(not flipped)] = beta
    return state


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    fixtures = json.loads(parser.parse_args().fixtures.read_text())
    coverage = {"ghz": set(), "deutsch": set(), "bv": set(),
                "bit_flip": set(), "phase_flip": set(), "double_flip": set()}
    qec = {}
    comparisons = 0
    maximum_error = 0.0

    def compare(actual, expected):
        nonlocal comparisons, maximum_error
        error = max(abs(a - b) for a, b in zip(actual, expected))
        assert error < 1e-12, (spec, error)
        maximum_error = max(maximum_error, error)
        comparisons += 1

    for fixture in fixtures:
        spec, gates = fixture["spec"], fixture["gates"]
        name, width = spec["name"], spec["width"]
        assert name in coverage
        if name == "ghz":
            k = spec["prefix"]
            coverage[name].add((width, k))
            assert len(gates) == k
            expected = basis(width, 0)
            if k:
                expected = [0j] * (1 << width)
                expected[0] = expected[(1 << k) - 1] = 1 / math.sqrt(2)
            compare(execute(width, gates, basis(width, 0)), expected)
        elif name == "deutsch":
            oracle = spec["oracle"]
            coverage[name].add(oracle)
            assert len(gates) == [3, 4, 4, 5][oracle]
            answer, sign = int(oracle >= 2), (-1 if oracle in (1, 3) else 1)
            expected = [0j] * 4
            expected[answer], expected[answer + 2] = sign / math.sqrt(2), -sign / math.sqrt(2)
            compare(execute(width, gates, basis(width, 2)), expected)
        elif name == "bv":
            secret = spec["secret"]
            coverage[name].add((width, secret))
            assert len(gates) == 2 * width + secret.bit_count()
            compare(execute(width, gates, basis(width, 0)), basis(width, secret))
        else:
            assert width == 5
            error = spec.get("error", 3)
            coverage[name].add(error)
            if name != "double_flip":
                assert len(gates) == (58 if name == "bit_flip" else 64) + int(error != 0)
                qec[name, error] = gates
            for alpha, beta in [(1, 0), (0, 1), (1, 1), (1, 1j), (0.3 + 0.4j, -0.2 + 0.7j)]:
                initial = [0j] * 32
                initial[0], initial[1] = alpha, beta
                compare(execute(width, gates, initial),
                        expected_qec(error, alpha, beta, name == "double_flip"))

    # The phase-flip and bit-flip complete workflows have the same full operator,
    # including off-code inputs. Check every basis column and a dense coherent input.
    for error in range(4):
        spec = {"name": "qec_full_operator", "error": error}
        inputs = [basis(5, b) for b in range(32)]
        inputs.append([complex(b + 1, (-1)**b * (32 - b)) / 200 for b in range(32)])
        for initial in inputs:
            compare(execute(5, qec["phase_flip", error], initial),
                    execute(5, qec["bit_flip", error], initial))

    assert {(n, n) for n in range(8)} <= coverage["ghz"]
    assert {(4, 1), (5, 2), (7, 3)} <= coverage["ghz"]
    assert coverage["deutsch"] == set(range(4))
    assert {(n, s) for n in range(5) for s in range(1 << n)} <= coverage["bv"]
    assert coverage["bit_flip"] == coverage["phase_flip"] == set(range(4))
    assert coverage["double_flip"] == {3}
    print(f"Passed {len(fixtures)} actual native circuit fixtures, {comparisons} amplitude comparisons; "
          f"maximum error {maximum_error:.3g}, tolerance 1e-12")


if __name__ == "__main__":
    main()
