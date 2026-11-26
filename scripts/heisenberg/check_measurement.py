"""Check actual measured-program traces and phase-aware measurement updates exactly.

The exported traces are computed by Program.trace, whose denotation theorem relates them
to the actual complex-vector Program.runState. This checker independently interprets the
exported source programs and compares every ordered store/path and full Kraus matrix.
Generator updates are independently replayed and their universal projected fixed-space
implication is checked by exact Gaussian-rational row-space inclusion. No branch is dropped,
normalized, sampled or quotiented by phase. This remains finite executable evidence.
"""

import argparse
import copy
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@dataclass(frozen=True)
class Gaussian:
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
        norm = other.real ** 2 + other.imag ** 2
        require(norm != 0, "Division by zero")
        return Gaussian((self.real * other.real + self.imag * other.imag) / norm,
                        (self.imag * other.real - self.real * other.imag) / norm)


ZERO = Gaussian(Fraction(0), Fraction(0))
ONE = Gaussian(Fraction(1), Fraction(0))
I = Gaussian(Fraction(0), Fraction(1))
PHASES = (ONE, I, -ONE, -I)
LOCAL = {
    ("I", "I"): (0, "I"), ("I", "X"): (0, "X"),
    ("I", "Y"): (0, "Y"), ("I", "Z"): (0, "Z"),
    ("X", "I"): (0, "X"), ("X", "X"): (0, "I"),
    ("X", "Y"): (1, "Z"), ("X", "Z"): (3, "Y"),
    ("Y", "I"): (0, "Y"), ("Y", "X"): (3, "Z"),
    ("Y", "Y"): (0, "I"), ("Y", "Z"): (1, "X"),
    ("Z", "I"): (0, "Z"), ("Z", "X"): (1, "Y"),
    ("Z", "Y"): (3, "X"), ("Z", "Z"): (0, "I"),
}


def zero_matrix(size):
    return [[ZERO for _ in range(size)] for _ in range(size)]


def identity(size):
    return [[ONE if a == b else ZERO for b in range(size)] for a in range(size)]


def multiply(left, right):
    size = len(left)
    return [[sum((left[a][k] * right[k][b] for k in range(size)), ZERO)
             for b in range(size)] for a in range(size)]


def apply(matrix, vector):
    return [sum((a * b for a, b in zip(row, vector)), ZERO) for row in matrix]


def projector(width, wire, result):
    """Source true is +Z and therefore retains computational bit zero."""
    size = 1 << width
    require(type(result) is bool and type(wire) is int and 0 <= wire < width,
            "Invalid measurement operand")
    return [[ONE if a == b and bool((a >> wire) & 1) != result else ZERO
             for b in range(size)] for a in range(size)]


def gate_matrix(width, gate):
    size = 1 << width
    kind, q = gate["gate"], gate.get("wire")
    result = zero_matrix(size)
    if kind == "cx":
        c, t = gate["control"], gate["target"]
        require(type(c) is int and type(t) is int and 0 <= c < width
                and 0 <= t < width and c != t, "Invalid CNOT")
        for column in range(size):
            row = column ^ ((1 << t) if (column >> c) & 1 else 0)
            result[row][column] = ONE
        return result
    require(type(q) is int and 0 <= q < width, "Invalid unitary wire")
    for column in range(size):
        bit = (column >> q) & 1
        if kind == "x":
            result[column ^ (1 << q)][column] = ONE
        elif kind == "z":
            result[column][column] = -ONE if bit else ONE
        elif kind == "phase":
            angle = Fraction(*gate["angle"])
            require((2 * angle).denominator == 1,
                    "Fixture phase is outside exact Gaussian-rational subdomain")
            result[column][column] = PHASES[int(2 * angle) % 4] if bit else ONE
        else:
            raise AssertionError(("Unsupported fixture gate", kind))
    return result


def circuit_matrix(width, circuit):
    result = identity(1 << width)
    for gate in circuit:
        result = multiply(gate_matrix(width, gate), result)
    return result


def condition_eval(condition, store):
    kind = condition["kind"]
    if kind == "truth":
        return True
    if kind == "falsity":
        return False
    if kind == "reg":
        register = condition["register"]
        require(type(register) is int and 0 <= register < len(store),
                "Condition reads outside exported store window")
        value = store[register]
        return value is not None and value == condition["value"]
    if kind == "neg":
        return not condition_eval(condition["body"], store)
    if kind == "conj":
        return condition_eval(condition["left"], store) and condition_eval(condition["right"], store)
    if kind == "disj":
        return condition_eval(condition["left"], store) or condition_eval(condition["right"], store)
    raise AssertionError(("Unknown condition", kind))


def reference_program(width, program, branches):
    """Interpret source syntax directly, accumulating both matrices and operation records."""
    kind = program["kind"]
    if kind == "seq":
        return reference_program(width, program["second"],
                                 reference_program(width, program["first"], branches))
    result = []
    for store, matrix, operations in branches:
        if kind == "measure":
            require(type(program["register"]) is int and 0 <= program["register"] < len(store),
                    "Measurement writes outside exported store window")
            for outcome in (True, False):
                updated = list(store)
                updated[program["register"]] = outcome
                op = {"kind": "project", "wire": program["wire"], "result": outcome}
                result.append((updated,
                               multiply(projector(width, program["wire"], outcome), matrix),
                               operations + [op]))
        else:
            if kind == "unitary":
                circuit = program["circuit"]
            elif kind == "ite":
                circuit = program["true"] if condition_eval(program["test"], store) else program["false"]
            else:
                raise AssertionError(("Unknown program", kind))
            op = {"kind": "unitary", "circuit": circuit}
            result.append((list(store), multiply(circuit_matrix(width, circuit), matrix),
                           operations + [op]))
    return result


def trace_matrix(width, operations):
    """Interpret the actual exported path, independently of classical control evaluation."""
    result = identity(1 << width)
    for op in operations:
        factor = (circuit_matrix(width, op["circuit"]) if op["kind"] == "unitary"
                  else projector(width, op["wire"], op["result"]))
        require(op["kind"] in ("unitary", "project"), "Invalid trace operation")
        result = multiply(factor, result)
    return result


def predicate_registers(condition):
    kind = condition["kind"]
    if kind == "reg":
        return {condition["register"]}
    if kind == "neg":
        return predicate_registers(condition["body"])
    if kind in ("conj", "disj"):
        return predicate_registers(condition["left"]) | predicate_registers(condition["right"])
    require(kind in ("truth", "falsity"), "Unknown classical predicate")
    return set()


def program_registers(program):
    kind = program["kind"]
    if kind == "measure":
        return {program["register"]}
    if kind == "ite":
        return predicate_registers(program["test"])
    if kind == "seq":
        return program_registers(program["first"]) | program_registers(program["second"])
    require(kind == "unitary", "Unknown measured program")
    return set()


def check_program(fixture):
    name, width = fixture["name"], fixture["width"]
    require(type(width) is int and 1 <= width <= 3, ("Invalid program width", name))
    store = fixture["initial_store"]
    require(isinstance(store, list) and all(x is None or type(x) is bool for x in store),
            ("Invalid initial store", name))
    require(all(type(i) is int and 0 <= i < len(store)
                for i in program_registers(fixture["program"])),
            ("Program accesses a register outside the complete exported store window", name))
    expected = reference_program(width, fixture["program"], [(store, identity(1 << width), [])])
    actual = fixture["branches"]
    require(len(actual) == len(expected), ("Changed branch multiplicity", name))
    vector = [Gaussian(Fraction(a), Fraction(b)) for a, b in fixture["input_vector"]]
    require(len(vector) == 1 << width, ("Wrong input vector width", name))
    zeros = 0
    for branch, (wanted_store, wanted_matrix, wanted_operations) in zip(actual, expected):
        require(branch["store"] == wanted_store, ("Classical result discrepancy", name))
        require(branch["operations"] == wanted_operations, ("Ordered path discrepancy", name))
        matrix = trace_matrix(width, branch["operations"])
        require(matrix == wanted_matrix, ("Exact branch operator discrepancy", name))
        if all(entry == ZERO for entry in apply(matrix, vector)):
            zeros += 1
    return len(actual), zeros, len(actual) * (1 << (2 * width))


def parse_rows(raw, width):
    rows = []
    for row in raw:
        phase, word = row["phase"], row["word"]
        require(type(phase) is int and 0 <= phase < 4 and isinstance(word, str)
                and len(word) == width and set(word) <= set("IXYZ"), "Malformed phased row")
        rows.append((phase, word))
    return rows


def row_product(left, right):
    phase = left[0] + right[0]
    word = []
    for a, b in zip(left[1], right[1]):
        offset, letter = LOCAL[a, b]
        phase += offset
        word.append(letter)
    return phase % 4, "".join(word)


def reference_update(width, wire, result, rows):
    pivot = next((i for i, row in enumerate(rows) if row[1][wire] in "XY"), None)
    xy = pivot is not None
    if pivot is None:
        pivot = next((i for i, row in enumerate(rows) if row[1][wire] == "Z"), None)
    table = list(rows)
    if pivot is not None:
        for target in range(len(table)):
            matches = table[target][1][wire] in "XY" if xy else table[target][1][wire] == "Z"
            if target != pivot and matches:
                table[target] = row_product(table[pivot], table[target])
    retained = [row for i, row in enumerate(table) if not (xy and i == pivot)]
    measured = (0 if result else 2, "".join("Z" if q == wire else "I" for q in range(width)))
    return [measured] + retained


def row_matrix(width, row):
    phase, word = row
    size = 1 << width
    matrix = zero_matrix(size)
    for column in range(size):
        target, scalar = column, PHASES[phase]
        for wire, letter in enumerate(word):
            bit = (column >> wire) & 1
            if letter in "XY":
                target ^= 1 << wire
            if letter == "Y":
                scalar = scalar * (-I if bit else I)
            elif letter == "Z" and bit:
                scalar = -scalar
        matrix[target][column] = scalar
    return matrix


def constraints(width, rows):
    result = []
    ident = identity(1 << width)
    for row in rows:
        result.extend([[a - b for a, b in zip(a_row, b_row)]
                       for a_row, b_row in zip(row_matrix(width, row), ident)])
    return result


def rref(matrix, size):
    rows = [list(row) for row in matrix if any(x != ZERO for x in row)]
    pivot_row = 0
    for column in range(size):
        pivot = next((r for r in range(pivot_row, len(rows)) if rows[r][column] != ZERO), None)
        if pivot is None:
            continue
        rows[pivot_row], rows[pivot] = rows[pivot], rows[pivot_row]
        divisor = rows[pivot_row][column]
        rows[pivot_row] = [x / divisor for x in rows[pivot_row]]
        for row in range(len(rows)):
            if row != pivot_row and rows[row][column] != ZERO:
                factor = rows[row][column]
                rows[row] = [a - factor * b for a, b in zip(rows[row], rows[pivot_row])]
        pivot_row += 1
        if pivot_row == len(rows):
            break
    return tuple(tuple(row) for row in rows[:pivot_row])


def check_update(fixture):
    width, wire, result = fixture["width"], fixture["wire"], fixture["result"]
    require(type(width) is int and 1 <= width <= 3, "Invalid update width")
    require(type(wire) is int and 0 <= wire < width and type(result) is bool,
            "Invalid update measurement operand")
    rows, output = parse_rows(fixture["input"], width), parse_rows(fixture["output"], width)
    require(output == reference_update(width, wire, result, rows),
            ("Measurement row-update discrepancy", fixture["name"]))
    require(projected_implication(width, wire, result, rows, output),
            ("Unsound projected constraint", fixture["name"]))
    return (1 << width) - len(rref(constraints(width, rows), 1 << width))


def projected_implication(width, wire, result, rows, output):
    """Check kernel(before) ⊆ kernel(after * projector), without the update reference."""
    before = constraints(width, rows)
    p = projector(width, wire, result)
    after_projection = [equation
                        for row in output
                        for equation in multiply(constraints(width, [row]), p)]
    return rref(before, 1 << width) == rref(before + after_projection, 1 << width)


def check_payload(payload):
    require(payload.get("schema_version") == 1, "Unsupported measured-program schema")
    require(payload.get("coordinate_order") == "bit0=coordinate0", "Wrong coordinate convention")
    require(payload.get("result_convention") == "true=+Z=P0,false=-Z=P1", "Wrong result convention")
    programs, updates = payload["program_fixtures"], payload["update_fixtures"]
    require(programs and updates, "Empty measurement fixture group")
    names = [f["name"] for f in programs + updates]
    require(len(set(names)) == len(names), "Duplicate fixture name")
    counts = [check_program(f) for f in programs]
    dimensions = {f["name"]: check_update(f) for f in updates}
    return {"program_fixtures": len(programs), "update_fixtures": len(updates),
            "ordered_branches": sum(c[0] for c in counts),
            "retained_zero_branches": sum(c[1] for c in counts),
            "exact_branch_operator_entries": sum(c[2] for c in counts),
            "input_fixed_space_dimensions": dimensions, "field": "Q(i)"}


def self_test(payload):
    mutations = []
    wrong_sign = copy.deepcopy(payload)
    branches = wrong_sign["program_fixtures"][0]["branches"]
    projection = next(op for op in branches[0]["operations"] if op["kind"] == "project")
    projection["result"] = not projection["result"]
    mutations.append(("wrong_projector_sign", wrong_sign))
    wrong_store = copy.deepcopy(payload)
    branch = wrong_store["program_fixtures"][0]["branches"][0]
    register = wrong_store["program_fixtures"][0]["program"]["register"]
    branch["store"][register] = not branch["store"][register]
    mutations.append(("wrong_classical_result", wrong_store))
    deleted = copy.deepcopy(payload)
    repeat = next(f for f in deleted["program_fixtures"] if f["name"] == "repeated_measurement")
    del repeat["branches"][1]
    mutations.append(("deleted_zero_branch", deleted))
    wrong_row = copy.deepcopy(payload)
    row = wrong_row["update_fixtures"][0]["output"][0]
    row["phase"] = (row["phase"] + 2) % 4
    mutations.append(("lost_measurement_sign", wrong_row))
    wrong_absence = copy.deepcopy(payload)
    fixture = next(f for f in wrong_absence["program_fixtures"] if f["name"] == "absent_false_literal")
    fixture["branches"][0]["operations"][0]["circuit"] = fixture["program"]["true"]
    mutations.append(("missing_register_as_false", wrong_absence))
    for label, bad in mutations:
        try:
            check_payload(bad)
        except AssertionError:
            continue
        raise AssertionError(("Undetected injected fault", label))
    # A separate dense path must detect a wrong Bell result sign without consulting
    # reference_update, trace metadata or branch counts.
    original = payload["update_fixtures"][0]
    altered = wrong_row["update_fixtures"][0]
    require(not projected_implication(original["width"], original["wire"], original["result"],
                                     parse_rows(original["input"], original["width"]),
                                     parse_rows(altered["output"], altered["width"])),
            "Dense implication path missed the wrong Bell measurement sign")
    return [label for label, _ in mutations]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    payload = json.loads(args.fixtures.read_text())
    report = check_payload(payload)
    report["fault_injections_detected"] = self_test(payload) if args.self_test else []
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
