"""Independently check actual symbolic Heisenberg outputs as complete dense operators.

Run the Lean exporter first, then use:
    python -B -m scripts.heisenberg.check_fixtures FILE --self-test

Coordinates use bit zero for SQIR coordinate zero. Coefficients are the four exact rational
parts of (a+b*sqrt(2))+i*(c+d*sqrt(2)). The checker compares U*A with B*U directly: assertion
signs/scalars, spectators and every matrix entry are retained. There is no phase quotient,
pruning or sampling. This finite floating-point check supplements the universal Lean proof.
"""

import argparse
import cmath
import copy
from fractions import Fraction
import json
import math
from pathlib import Path


TOLERANCE = 1e-9
COEFFICIENT_BASIS = "(a+b*sqrt(2))+i*(c+d*sqrt(2))"
COORDINATE_ORDER = "bit0=coordinate0"
PAULI = {
    "I": ((1, 0), (0, 1)),
    "X": ((0, 1), (1, 0)),
    "Y": ((0, -1j), (1j, 0)),
    "Z": ((1, 0), (0, -1)),
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def rational(value):
    require(isinstance(value, list) and len(value) == 2, ("Invalid rational", value))
    numerator, denominator = value
    require(type(numerator) is int and type(denominator) is int and denominator > 0,
            ("Invalid rational parts", value))
    return Fraction(numerator, denominator)


def coefficient(parts):
    require(isinstance(parts, list) and len(parts) == 4, ("Invalid coefficient", parts))
    a, b, c, d = map(rational, parts)
    root = math.sqrt(2)
    return complex(float(a) + float(b) * root, float(c) + float(d) * root)


def operator(width, terms):
    size = 1 << width
    result = [[0j for _ in range(size)] for _ in range(size)]
    require(isinstance(terms, list), "Assertion terms must be a list")
    for term in terms:
        word = term["word"]
        require(isinstance(word, str) and len(word) == width and set(word) <= set(PAULI),
                ("Invalid Pauli word", width, word))
        scalar = coefficient(term["coefficient"])
        for row in range(size):
            for column in range(size):
                entry = scalar
                for q, letter in enumerate(word):
                    entry *= PAULI[letter][(row >> q) & 1][(column >> q) & 1]
                result[row][column] += entry
    return result


def apply_single(state, q, matrix):
    result = [0j] * len(state)
    for zero in range(len(state)):
        if (zero >> q) & 1:
            continue
        one = zero | (1 << q)
        result[zero] = matrix[0][0] * state[zero] + matrix[0][1] * state[one]
        result[one] = matrix[1][0] * state[zero] + matrix[1][1] * state[one]
    return result


def circuit_matrix(width, gates):
    """Construct the actual gate-list operator without using symbolic propagation rules."""
    require(isinstance(gates, list), "Circuit must be a gate list")
    validated = []
    for gate in gates:
        require(isinstance(gate, list) and gate, ("Invalid gate", gate))
        kind = gate[0]
        require(kind in {"h", "x", "z", "phase", "cx"}, ("Unknown gate", gate))
        expected_size = 3 if kind in {"phase", "cx"} else 2
        require(len(gate) == expected_size, ("Invalid gate arity", gate))
        positions = gate[1:] if kind == "cx" else gate[1:2]
        require(all(type(q) is int and 0 <= q < width for q in positions),
                ("Out-of-range gate", width, gate))
        if kind == "cx":
            require(gate[1] != gate[2], ("Aliased CNOT", gate))
        if kind == "phase":
            rational(gate[2])
        validated.append(gate)
    size = 1 << width
    columns = []
    root = 1 / math.sqrt(2)
    for basis in range(size):
        state = [complex(i == basis) for i in range(size)]
        for gate in validated:
            kind, q = gate[:2]
            if kind == "cx":
                target = gate[2]
                result = [0j] * size
                for index, amplitude in enumerate(state):
                    result[index ^ ((1 << target) if (index >> q) & 1 else 0)] = amplitude
                state = result
            elif kind == "h":
                state = apply_single(state, q, ((root, root), (root, -root)))
            elif kind == "x":
                state = apply_single(state, q, PAULI["X"])
            elif kind == "z":
                state = apply_single(state, q, PAULI["Z"])
            else:
                phase = cmath.exp(1j * math.pi * float(rational(gate[2])))
                state = apply_single(state, q, ((1, 0), (0, phase)))
        columns.append(state)
    return [list(row) for row in zip(*columns)]


def multiply(left, right):
    size = len(left)
    return [[sum(left[row][k] * right[k][column] for k in range(size))
             for column in range(size)] for row in range(size)]


def check_case(fixture):
    name, width = fixture["name"], fixture["width"]
    require(type(width) is int and 0 <= width <= 4, ("Dense fixture width", name, width))
    require(type(fixture["accepted"]) is bool and type(fixture["expected_accepted"]) is bool,
            ("Invalid acceptance status", name))
    require(fixture["accepted"] == fixture["expected_accepted"],
            ("Unexpected forward acceptance", name))
    unitary = circuit_matrix(width, fixture["gates"])
    original = operator(width, fixture["input"])
    if not fixture["accepted"]:
        require(fixture["output"] is None, ("Rejected fixture has an output", name))
        return None
    result = operator(width, fixture["output"])
    left, right = multiply(unitary, original), multiply(result, unitary)
    error = max(abs(a - b) for row_a, row_b in zip(left, right) for a, b in zip(row_a, row_b))
    require(math.isfinite(error) and error <= TOLERANCE,
            ("Intertwining mismatch", name, error, TOLERANCE))
    return error


def self_test(fixtures):
    """Mutate actual exported assertions and require each materially wrong result to fail."""
    by_name = {fixture["name"]: fixture for fixture in fixtures}
    detected = []

    def reject(name, fixture):
        try:
            check_case(fixture)
        except AssertionError:
            detected.append(name)
            return
        raise AssertionError(("Fault injection was accepted", name))

    wrong_sign = copy.deepcopy(by_name["t_x"])
    y_terms = [term for term in wrong_sign["output"] if term["word"] == "Y"]
    require(len(y_terms) == 1, "T-X fixture lacks one Y term")
    for part in y_terms[0]["coefficient"]:
        part[0] = -part[0]
    reject("T-output-Y-sign", wrong_sign)

    wrong_phase = copy.deepcopy(by_name["complex_scalar"])
    for term in wrong_phase["output"]:
        a, b, c, d = term["coefficient"]
        term["coefficient"] = [[-c[0], c[1]], [-d[0], d[1]], a, b]
    reject("assertion-output-scalar-phase", wrong_phase)

    wrong_wire = copy.deepcopy(by_name["spectator_h_x"])
    changed = False
    for term in wrong_wire["output"]:
        word = list(term["word"])
        if word[0] != word[2]:
            word[0], word[2] = word[2], word[0]
            changed = True
        term["word"] = "".join(word)
    require(changed, "Spectator mutation did not change the assertion")
    reject("assertion-wrong-wire-spectator", wrong_wire)
    return detected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("--self-test", action="store_true", help="Require three fault injections to fail")
    args = parser.parse_args()
    data = json.loads(args.fixtures.read_text())
    require(data["schema_version"] == 1, "Unsupported fixture schema")
    require(data["coefficient_basis"] == COEFFICIENT_BASIS, "Wrong coefficient basis")
    require(data["coordinate_order"] == COORDINATE_ORDER, "Wrong register coordinate convention")
    fixtures = data["fixtures"]
    require(isinstance(fixtures, list) and fixtures, "Fixture corpus is empty")
    require(len({fixture["name"] for fixture in fixtures}) == len(fixtures), "Duplicate fixture names")
    accepted = rejected = entries = 0
    maximum_error = 0.0
    for fixture in fixtures:
        error = check_case(fixture)
        if error is None:
            rejected += 1
        else:
            accepted += 1
            entries += (1 << fixture["width"]) ** 2
            maximum_error = max(maximum_error, error)
    faults = self_test(fixtures) if args.self_test else []
    print(json.dumps({"accepted": accepted, "rejected": rejected,
                      "complete_operator_entries": entries, "maximum_entry_error": maximum_error,
                      "tolerance": TOLERANCE, "fault_injections_detected": faults}, sort_keys=True))


if __name__ == "__main__":
    main()
