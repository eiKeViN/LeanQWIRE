"""Check exported stabilizer normalization with independent exact finite calculations.

Run the Lean exporter, then:
    python -B -m scripts.heisenberg.check_normalization FILE --self-test

The reference algorithm follows the pinned source's pivot selection, all-other-row update
rule and final word ordering. Separately, every common +1 eigenspace is compared by the unique
reduced row echelon form of all dense constraints (R-I), over exact Gaussian rationals Q(i).
Every coordinate and complex phase is retained. There is no floating-point tolerance,
sampling, pruning or claim about inputs beyond this exported finite corpus.
"""

import argparse
import copy
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path


COORDINATE_ORDER = "bit0=coordinate0"
PHASE_BASIS = "i^phase"
SOURCE_LETTER_ORDER = {"X": 0, "Y": 1, "Z": 2, "I": 3}
# Scalar exponents and labels for ordered products, written independently from Lean.
LOCAL_PRODUCT = {
    ("I", "I"): (0, "I"), ("I", "X"): (0, "X"),
    ("I", "Y"): (0, "Y"), ("I", "Z"): (0, "Z"),
    ("X", "I"): (0, "X"), ("X", "X"): (0, "I"),
    ("X", "Y"): (1, "Z"), ("X", "Z"): (3, "Y"),
    ("Y", "I"): (0, "Y"), ("Y", "X"): (3, "Z"),
    ("Y", "Y"): (0, "I"), ("Y", "Z"): (1, "X"),
    ("Z", "I"): (0, "Z"), ("Z", "X"): (1, "Y"),
    ("Z", "Y"): (3, "X"), ("Z", "Z"): (0, "I"),
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def row_product(left, right):
    """Multiply ordered phase-word pairs without using the normalizer implementation."""
    phase = left[0] + right[0]
    letters = []
    for a, b in zip(left[1], right[1]):
        scalar, letter = LOCAL_PRODUCT[a, b]
        phase += scalar
        letters.append(letter)
    return phase % 4, "".join(letters)


def reference_normalize(width, rows):
    """Direct specification of the source algorithm, including its equal-word tail ties."""
    table = list(rows)
    used = set()
    pivots = []
    for wire in range(width):
        pivot = next((r for r, row in enumerate(table)
                      if r not in used and row[1][wire] in "XY"), None)
        is_xy = pivot is not None
        if pivot is None:
            pivot = next((r for r, row in enumerate(table)
                          if r not in used and row[1][wire] == "Z"), None)
        if pivot is None:
            continue
        pivot_row = table[pivot]
        for target in range(len(table)):
            if target == pivot:
                continue
            letter = table[target][1][wire]
            matches = letter in "XY" if is_xy else letter == "Z"
            if matches:
                table[target] = row_product(pivot_row, table[target])
        used.add(pivot)
        pivots.append((wire, pivot))
    remainder = [r for r in range(len(table)) if r not in used]
    # The source reverses a stable ascending word sort, so equal-word row ties reverse too.
    remainder.sort(key=lambda r: tuple(SOURCE_LETTER_ORDER[p] for p in table[r][1]))
    remainder.reverse()
    indices = [r for _, r in pivots] + remainder
    return table, pivots, indices, [table[r] for r in indices]


@dataclass(frozen=True)
class Gaussian:
    """A Gaussian rational, with every operation performed using fractions.Fraction."""

    real: Fraction
    imag: Fraction

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Gaussian(self.real - other.real, self.imag - other.imag)

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    def __truediv__(self, other):
        denominator = other.real * other.real + other.imag * other.imag
        require(denominator != 0, "Division by zero during exact elimination")
        return Gaussian((self.real * other.real + self.imag * other.imag) / denominator,
                        (self.imag * other.real - self.real * other.imag) / denominator)


ZERO = Gaussian(Fraction(0), Fraction(0))
ONE = Gaussian(Fraction(1), Fraction(0))
IMAGINARY = Gaussian(Fraction(0), Fraction(1))
PHASES = (ONE, IMAGINARY, -ONE, -IMAGINARY)


def constraints(width, rows):
    """Full dense equations (R-I)psi=0; coordinate q is bit q of a basis index."""
    size = 1 << width
    result = []
    for phase, word in rows:
        matrix = [[ZERO for _ in range(size)] for _ in range(size)]
        for column in range(size):
            target = column
            entry = PHASES[phase]
            for q, letter in enumerate(word):
                bit = (column >> q) & 1
                if letter in "XY":
                    target ^= 1 << q
                if letter == "Y":
                    entry = entry * (-IMAGINARY if bit else IMAGINARY)
                elif letter == "Z" and bit:
                    entry = -entry
            matrix[target][column] = entry
        for index in range(size):
            matrix[index][index] = matrix[index][index] - ONE
        result.extend(matrix)
    return result


def rref(matrix, columns):
    """Unique reduced row echelon form, with zero equations omitted."""
    rows = [list(row) for row in matrix if any(value != ZERO for value in row)]
    require(all(len(row) == columns for row in rows), "Inconsistent constraint dimension")
    pivot_row = 0
    for column in range(columns):
        pivot = next((r for r in range(pivot_row, len(rows))
                      if rows[r][column] != ZERO), None)
        if pivot is None:
            continue
        rows[pivot_row], rows[pivot] = rows[pivot], rows[pivot_row]
        scalar = rows[pivot_row][column]
        rows[pivot_row] = [value / scalar for value in rows[pivot_row]]
        for target in range(len(rows)):
            if target == pivot_row or rows[target][column] == ZERO:
                continue
            factor = rows[target][column]
            rows[target] = [a - factor * b
                            for a, b in zip(rows[target], rows[pivot_row])]
        pivot_row += 1
        if pivot_row == len(rows):
            break
    return tuple(tuple(row) for row in rows[:pivot_row])


def parse_rows(raw, width, description):
    require(isinstance(raw, list), f"{description} must be an array")
    result = []
    for row in raw:
        require(isinstance(row, dict) and set(row) == {"phase", "word"},
                ("Invalid phased row", description, row))
        phase, word = row["phase"], row["word"]
        require(type(phase) is int and 0 <= phase < 4, ("Invalid phase", description, phase))
        require(isinstance(word, str) and len(word) == width
                and set(word) <= set(SOURCE_LETTER_ORDER),
                ("Invalid Pauli word", description, word))
        result.append((phase, word))
    return result


def check_fixture(fixture):
    name, width, count = fixture["name"], fixture["width"], fixture["row_count"]
    require(isinstance(name, str), "Fixture name must be a string")
    require(type(width) is int and 0 <= width <= 4, ("Unsupported fixture width", name, width))
    require(type(count) is int and count >= 0, ("Invalid fixed row count", name, count))
    rows = parse_rows(fixture["input"], width, name + " input")
    table = parse_rows(fixture["tableau"], width, name + " tableau")
    output = parse_rows(fixture["output"], width, name + " output")
    require(len(rows) == len(table) == len(output) == count, ("Changed row count", name))
    pivots = fixture["pivots"]
    require(isinstance(pivots, list), ("Invalid pivot list", name))
    parsed_pivots = []
    for pivot in pivots:
        require(isinstance(pivot, dict) and set(pivot) == {"wire", "row"},
                ("Invalid pivot", name, pivot))
        wire, row = pivot["wire"], pivot["row"]
        require(type(wire) is int and 0 <= wire < width and type(row) is int and 0 <= row < count,
                ("Out-of-range pivot", name, pivot))
        parsed_pivots.append((wire, row))
    require(len({wire for wire, _ in parsed_pivots}) == len(parsed_pivots),
            ("Repeated pivot wire", name))
    require(len({row for _, row in parsed_pivots}) == len(parsed_pivots),
            ("Repeated pivot row", name))
    indices = fixture["output_indices"]
    require(isinstance(indices, list) and all(type(r) is int for r in indices)
            and sorted(indices) == list(range(count)), ("Invalid output permutation", name))
    expected_table, expected_pivots, expected_indices, expected_output = reference_normalize(width, rows)
    require(table == expected_table, ("Source row-update discrepancy", name, table, expected_table))
    require(parsed_pivots == expected_pivots, ("Source pivot discrepancy", name))
    require(indices == expected_indices, ("Source output-order discrepancy", name))
    require(output == expected_output, ("Source output-row discrepancy", name))
    input_rref = rref(constraints(width, rows), 1 << width)
    output_rref = rref(constraints(width, output), 1 << width)
    require(input_rref == output_rref, ("Changed exact common +1 eigenspace", name))
    return (1 << width) - len(input_rref)


def check_payload(payload):
    require(payload.get("schema_version") == 1, "Unsupported normalization schema")
    require(payload.get("coordinate_order") == COORDINATE_ORDER, "Wrong coordinate convention")
    require(payload.get("phase_basis") == PHASE_BASIS, "Wrong phase convention")
    fixtures = payload.get("fixtures")
    require(isinstance(fixtures, list) and fixtures, "No normalization fixtures")
    names = [fixture["name"] for fixture in fixtures]
    require(len(set(names)) == len(names), "Duplicate fixture names")
    dimensions = {fixture["name"]: check_fixture(fixture) for fixture in fixtures}
    return dimensions


def self_test(payload):
    """Reject four independent implementation faults, including loss of a contradiction."""
    by_name = {fixture["name"]: fixture for fixture in payload["fixtures"]}
    mutations = []
    lost_sign = copy.deepcopy(by_name["bell_contradiction"])
    identity = "I" * lost_sign["width"]
    index = next(i for i, row in enumerate(lost_sign["output"])
                 if row["word"] == identity and row["phase"] == 2)
    lost_sign["output"][index]["phase"] = 0
    mutations.append(("lost_sign", lost_sign))

    deleted = copy.deepcopy(by_name["bell_contradiction"])
    del deleted["output"][index]
    mutations.append(("deleted_contradictory_identity", deleted))

    self_multiplied = copy.deepcopy(by_name["previous_pivot_updated"])
    pivot = self_multiplied["pivots"][0]["row"]
    self_multiplied["tableau"][pivot] = {"phase": 0, "word": "I" * self_multiplied["width"]}
    output_position = self_multiplied["output_indices"].index(pivot)
    self_multiplied["output"][output_position] = dict(self_multiplied["tableau"][pivot])
    mutations.append(("unsafe_pivot_self_change", self_multiplied))

    wrong_pivot = copy.deepcopy(by_name["bell_redundant"])
    wrong_pivot["pivots"][0]["row"] = 1
    mutations.append(("wrong_pivot_metadata", wrong_pivot))

    for label, fixture in mutations:
        try:
            check_fixture(fixture)
        except AssertionError:
            continue
        raise AssertionError(("Undetected injected fault", label))
    # The dense path must independently detect the three changed-eigenspace faults,
    # without relying on the source reference, row-count checks or metadata comparisons.
    for original, altered in [(by_name["bell_contradiction"], lost_sign),
                              (by_name["bell_contradiction"], deleted),
                              (by_name["previous_pivot_updated"], self_multiplied)]:
        width = original["width"]
        original_rows = parse_rows(original["input"], width, "dense self-test input")
        altered_rows = parse_rows(altered["output"], width, "dense self-test output")
        require(rref(constraints(width, original_rows), 1 << width) !=
                rref(constraints(width, altered_rows), 1 << width),
                ("Dense self-test failed to detect a changed eigenspace", altered["name"]))
    return [label for label, _ in mutations]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    payload = json.loads(args.fixtures.read_text())
    dimensions = check_payload(payload)
    faults = self_test(payload) if args.self_test else []
    report = {"fixtures": len(dimensions), "exact_fixed_space_dimensions": dimensions,
              "field": "Q(i)", "max_width": max(f["width"] for f in payload["fixtures"]),
              "fault_injections_detected": faults}
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
