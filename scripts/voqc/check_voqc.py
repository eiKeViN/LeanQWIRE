"""Check actual Lean optimizer, loop and routing exports with standard-library numerics.

Run ExportVOQCFixtures.lean first. Exact passes are compared directly. Projective passes use
ONE unit scalar inferred from the complete operator, shared by every basis column and coherent
input. Routing is compared exactly with both actual logical-to-physical layout frames.
"""

import argparse
from collections import Counter
import math
from pathlib import Path
import json

from .simulation import execute as execute_rational, operands
from scripts.native_simulation import execute as execute_native


TOLERANCE = 1e-12


def execute(width, gates, initial):
    """The mapping-stage SWAP remains an explicit permutation until native decomposition."""
    state = list(initial)
    pending = []
    for gate in gates:
        if gate[0] != "swap":
            pending.append(gate)
            continue
        state = execute_rational(width, pending, state)
        pending = []
        _, a, b = gate
        assert 0 <= a < width and 0 <= b < width and a != b
        result = [0j] * len(state)
        for i, amplitude in enumerate(state):
            mask = ((1 << a) | (1 << b)) if ((i >> a) ^ (i >> b)) & 1 else 0
            result[i ^ mask] = amplitude
        state = result
    return execute_rational(width, pending, state)


def coherent_input(size):
    vector = [complex(i + 1, (-1) ** i * (size - i)) for i in range(size)]
    norm = math.sqrt(sum(abs(x) ** 2 for x in vector))
    return [x / norm for x in vector]


def basis_inputs(width):
    size = 1 << width
    return [[complex(i == j) for i in range(size)] for j in range(size)]


def compare_operators(original, output, exact, context):
    """Return one global unit scalar and the maximum error over the ENTIRE matrix."""
    phase = 1 + 0j
    if not exact:
        pivot = max(((abs(value), column, row)
                     for column, values in enumerate(original)
                     for row, value in enumerate(values)))
        _, column, row = pivot
        phase = output[column][row] / original[column][row]
        assert abs(abs(phase) - 1) < TOLERANCE, ("Nonunit scalar", context, phase)
        phase /= abs(phase)
    error = max(abs(y - phase * x)
                for source, target in zip(original, output) for x, y in zip(source, target))
    assert error < TOLERANCE, ("Whole-operator mismatch", context, error, phase)
    return phase, error


def compare_circuits(width, original, output, exact, context):
    inputs = basis_inputs(width)
    left = [execute(width, original, initial) for initial in inputs]
    right = [execute(width, output, initial) for initial in inputs]
    phase, error = compare_operators(left, right, exact, context)
    initial = coherent_input(1 << width)
    a, b = execute(width, original, initial), execute(width, output, initial)
    coherent_error = max(abs(y - phase * x) for x, y in zip(a, b))
    assert coherent_error < TOLERANCE, ("Coherent-input mismatch", context, coherent_error, phase)
    return phase, max(error, coherent_error), len(inputs)


def apply_layout(initial, layout):
    """Move input logical bit q to physical bit layout[q], using no inverse assumption."""
    assert sorted(layout) == list(range(len(layout)))
    result = [0j] * len(initial)
    for i, amplitude in enumerate(initial):
        output = sum(((i >> q) & 1) << physical for q, physical in enumerate(layout))
        result[output] = amplitude
    return result


def cnot_edges(gates):
    return {tuple(gate[1:]) for gate in gates if gate[0] == "cx"}


def check_phase_boundary():
    # Column-by-column phase matching would incorrectly accept Z as global-phase equivalent to I.
    identity = [[1 + 0j, 0j], [0j, 1 + 0j]]
    z = [[1 + 0j, 0j], [0j, -1 + 0j]]
    try:
        compare_operators(identity, z, False, "phase-boundary self-check")
    except AssertionError:
        return
    raise AssertionError("Global-phase comparison incorrectly allowed separate column phases")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    args = parser.parse_args()
    data = json.loads(args.fixtures.read_text())
    check_phase_boundary()
    pass_counts, changed, reduced, increased, nontrivial_phase = (Counter() for _ in range(5))
    matrix_columns = coherent_cases = 0
    maximum_error = 0.0
    labels = {}
    for fixture in data["fixtures"]:
        width, original = fixture["width"], fixture["input"]
        labels[fixture["case"]] = fixture
        positions = {q for gate in original for q in operands(gate)}
        for result in fixture["outputs"]:
            name, output = result["pass"], result["gates"]
            context = (fixture["case"], name, original, output)
            if result["length_bound"]:
                assert len(output) <= len(original), context
            assert all(q in positions for gate in output for q in operands(gate)), context
            if result["preserve_edges"]:
                assert cnot_edges(output) <= cnot_edges(original), context
            phase, error, columns = compare_circuits(width, original, output, result["exact"], context)
            pass_counts[name] += 1
            changed[name] += output != original
            reduced[name] += len(output) < len(original)
            increased[name] += len(output) > len(original)
            nontrivial_phase[name] += abs(phase - 1) > 1e-8
            maximum_error = max(maximum_error, error)
            matrix_columns += columns
            coherent_cases += 1
    assert set(pass_counts) == {"cancel", "not", "hadamard", "hadamard_dnpm", "rotations", "nam_light", "nam"}
    assert len(data["fixtures"]) >= 7200
    assert all(changed[name] > 0 for name in pass_counts)
    assert nontrivial_phase["not"] > 0 and nontrivial_phase["hadamard"] > 0
    assert increased["not"] > 0
    reversal = labels["dnpm_reversal"]
    results = {result["pass"]: result["gates"] for result in reversal["outputs"]}
    assert results["hadamard"] == reversal["input"]
    assert results["hadamard_dnpm"] == [["cx", 1, 0]]
    assert cnot_edges(results["hadamard_dnpm"]) != cnot_edges(reversal["input"])

    rejected = 0
    for fixture in data["rejections"]:
        assert fixture["check_rejected"], fixture
        for result in fixture["passes"]:
            assert result["rejected"], fixture
            rejected += 1

    loop_accepts = loop_rejects = loop_variants = 0
    for loop in data["loops"]:
        if not loop["accepted"]:
            loop_rejects += 1
            continue
        loop_accepts += 1
        for variant in loop["repeats"]:
            iterations = variant["iterations"]
            assert iterations >= 2
            assert variant["input"] == loop["body"] * iterations
            assert variant["output"] == loop["left"] + loop["center"] * (iterations - 2) + loop["right"]
            _, error, columns = compare_circuits(loop["width"], variant["input"], variant["output"],
                                                loop["exact"], (loop["case"], loop["pass"], iterations))
            maximum_error = max(maximum_error, error)
            matrix_columns += columns
            coherent_cases += 1
            loop_variants += 1
    assert loop_accepts > 0 and loop_rejects > 0
    assert any(loop["case"] == "source_lcr" and loop["accepted"] for loop in data["loops"])
    assert any(loop["case"] == "h_involution" and loop["pass"] == "nam" and
               loop["accepted"] and loop["center"] for loop in data["loops"])

    mapping_variants = cycles = 0
    for fixture in data["mappings"]:
        width = fixture["width"]
        original = fixture["input"]
        initial_layout = fixture["initial_layout"]
        assert fixture["validator_accepted"], fixture
        assert fixture["validator_layouts"] == [list(range(width)), fixture["routed_layout"]]
        assert fixture["routed_layout"] == fixture["final_layout"]
        directed_edges = set(map(tuple, fixture["edges"]))
        assert cnot_edges(fixture["output"]) <= directed_edges
        assert all(gate[0] != "swap" for gate in fixture["output"])
        cycles += any(initial_layout[initial_layout[q]] != q for q in range(width))
        for gates, final_layout in [(fixture["routed"], fixture["routed_layout"]),
                                    (fixture["output"], fixture["final_layout"])]:
            inputs = basis_inputs(width) + [coherent_input(1 << width)]
            for initial in inputs:
                a = execute(width, gates, apply_layout(initial, initial_layout))
                b = apply_layout(execute(width, original, initial), final_layout)
                error = max(abs(x - y) for x, y in zip(a, b))
                assert error < TOLERANCE, ("Framed mapping mismatch", fixture["case"], error)
                maximum_error = max(maximum_error, error)
            matrix_columns += 1 << width
            coherent_cases += 1
            mapping_variants += 1
    assert len(data["mappings"]) >= 200 and cycles > 0
    assert all(data["mapping_rejections"].values())
    native_words = 0
    for fixture in data.get("native_mappings", []):
        width = fixture["spec"]["width"]
        assert all(gate[0] in {"u3", "cx"} for gate in fixture["input"] + fixture["output"])
        assert cnot_edges(fixture["output"]) <= set(map(tuple, fixture["edges"]))
        for initial in basis_inputs(width) + [coherent_input(1 << width)]:
            actual = execute_native(width, fixture["output"], apply_layout(initial, fixture["initial_layout"]))
            expected = apply_layout(execute_native(width, fixture["input"], initial), fixture["final_layout"])
            error = max(abs(x - y) for x, y in zip(actual, expected))
            assert error < TOLERANCE, ("Actual emitted native mapping mismatch", fixture["spec"], error)
            maximum_error = max(maximum_error, error)
        matrix_columns += 1 << width
        coherent_cases += 1
        native_words += 1
    assert native_words == 4, native_words
    print(f"Passed {len(data['fixtures'])} inputs × {len(pass_counts)} actual rational passes "
          f"({sum(pass_counts.values())} output circuits); {matrix_columns} basis columns and "
          f"{coherent_cases} coherent inputs.")
    print(f"Checked {loop_variants} LCR repetitions from {loop_accepts} accepted decompositions "
          f"and {loop_rejects} explicit failures; {mapping_variants} exact framed mapping words "
          f"({cycles} non-involutive initial layouts), plus {native_words} reflected actual U3/CNOT words; "
          f"{rejected} malformed-input pass rejections.")
    print(f"Maximum absolute amplitude error {maximum_error:.3g} (tolerance {TOLERANCE:g}); "
          f"nontrivial whole-operator phases: {dict(nontrivial_phase)}.")
    print(f"Actual changed/reduced/increased outputs by pass: "
          f"{ {name: (changed[name], reduced[name], increased[name]) for name in pass_counts} }")


if __name__ == "__main__":
    main()
