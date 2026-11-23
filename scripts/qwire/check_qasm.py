"""Optional independent OpenQASM parser and state-vector checks (requires Qiskit + NumPy).

Generate the inputs with ExportFixtures.lean first. This test is separate from the Lean proof
and axiom checks: it exercises the external parser, qelib gates and physical wire order.
"""

import argparse
from pathlib import Path

import numpy as np
import qiskit
from qiskit import qasm2
from qiskit.quantum_info import Statevector


def expected_boolean(index: int) -> int:
    a, b = bool(index & 1), bool(index & 2)
    result = (a and not b) != a
    return index ^ (4 if result else 0)


def expected_ripple(index: int) -> int:
    total = (index & 1) + ((index >> 1) & 1) + ((index >> 2) & 1)
    return index ^ ((total & 1) << 3) ^ ((total >> 1) << 4)


def check_unitary(circuit, data_bits: int, expected):
    """Check all basis inputs and one coherent input, with clean scratch."""
    size = 1 << circuit.num_qubits
    for index in range(1 << data_bits):
        actual = Statevector.from_int(index, size).evolve(circuit).data
        target = Statevector.from_int(expected(index), size).data
        np.testing.assert_allclose(actual, target, atol=1e-12, rtol=0)
    rng = np.random.default_rng(20261121)
    data = rng.normal(size=1 << data_bits) + 1j * rng.normal(size=1 << data_bits)
    data /= np.linalg.norm(data)
    initial = np.zeros(size, dtype=complex)
    target = np.zeros(size, dtype=complex)
    initial[: len(data)] = data
    for index, amplitude in enumerate(data):
        target[expected(index)] = amplitude
    actual = Statevector(initial).evolve(circuit).data
    np.testing.assert_allclose(actual, target, atol=1e-12, rtol=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    required = {"boolean", "ripple", "coin", "branch", "nested", "bnot", "named-control"}
    circuits = {}
    for path in sorted(args.directory.glob("*.qasm")):
        circuit = qasm2.loads(path.read_text())
        circuits[path.stem] = circuit
        print(f"{path.name}: parsed {circuit.num_qubits} qubits, "
              f"{circuit.num_clbits} bits, {len(circuit.data)} operations")
    missing = required - circuits.keys()
    if missing:
        raise AssertionError(f"Missing actual compiler fixtures: {sorted(missing)}")
    assert circuits["boolean"].num_qubits == 5
    assert circuits["ripple"].num_qubits == 6
    check_unitary(circuits["boolean"], 3, expected_boolean)
    check_unitary(circuits["ripple"], 5, expected_ripple)
    print(f"Qiskit {qiskit.__version__}: all 40 clean-workspace basis cases and "
          "two complex coherent inputs passed")


if __name__ == "__main__":
    main()
