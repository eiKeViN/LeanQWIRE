#!/usr/bin/env python3
"""Floating sparse-native backend for scripts/shor/run_shor.py.

Protocol: shor_sparse_backend.py CIRCUIT.qasm CIRCUIT.json
Print one JSON object containing the measured estimator integer as ``sample``.
The backend simulates the actual U3/CNOT list, then marginalizes over *every*
data/workspace result.  It never substitutes a modular gate, computes an order,
or postselects clean workspace.  Floating arithmetic and OS randomness are an
explicit, unverified execution boundary; Lean checks every reported factor.
"""

import json
import math
from pathlib import Path
import secrets
import sys

from .native import SparseSimulator, natural, require, reverse_bits
from .qasm import check_qasm


def main() -> None:
    require(len(sys.argv) == 3, "Usage: shor_sparse_backend.py CIRCUIT.qasm CIRCUIT.json")
    qasm, source = map(Path, sys.argv[1:])
    with source.open() as handle:
        data = json.load(handle)
    require(data.get("format") == "leanqwire-shor-native-v1", "unsupported native circuit format")
    qubits = natural(data.get("qubits"), "qubits")
    m = natural(data.get("precision"), "precision")
    require(m <= qubits, "estimator register exceeds circuit width")
    check_qasm(qasm, data)
    simulator = SparseSimulator(qubits, 1e-14)
    for i, gate in enumerate(data["gates"]):
        simulator.step(gate, i)
    norm = sum(abs(amp) ** 2 for amp in simulator.state.values())
    require(math.isfinite(norm) and abs(norm - 1) <= 1e-6, f"unstable numerical norm {norm}")
    weights: dict[int, float] = {}
    mask = (1 << m) - 1
    for basis, amp in simulator.state.items():
        sample = reverse_bits(basis & mask, m)
        weights[sample] = weights.get(sample, 0.0) + abs(amp) ** 2
    total = sum(weights.values())
    threshold = (secrets.randbits(53) / (1 << 53)) * total
    selected = max(weights)
    for sample, weight in sorted(weights.items()):
        threshold -= weight
        if threshold < 0:
            selected = sample
            break
    print(json.dumps({"sample": selected, "backend": "sparse-native-floating",
                      "norm": norm, "support": len(simulator.state)}))


if __name__ == "__main__":
    main()
