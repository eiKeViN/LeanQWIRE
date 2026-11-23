#!/usr/bin/env python3
"""Bounded Shor runner using the proved Lean generator and receipt checker.

  python -B -m scripts.shor.run_shor 15 --attempts 8
  python -B -m scripts.shor.run_shor 15 --attempts 8 --backend python hardware_adapter.py

An external backend receives CIRCUIT.qasm and CIRCUIT.json as its final two argv
items and must print one JSON object {"sample": integer}.  Backend-reported
factors are ignored.  The default backend simulates the actual native gates in
floating arithmetic.  Born conformance, OS randomness and external parser/I/O
remain execution assumptions; every output factor passes the same executable
Lean postprocessor whose output contract is proved in Execution.lean.

Uniform fresh bases and the verified default precision are selected by default.
--base and --precision are debugging/experiment modes; the success lower bound
requires uniform bases and default precision. Factor soundness holds for every
precision. All runner options must precede --backend because its remaining argv
is passed literally.
"""

import argparse
import json
import math
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile


REPO = Path(__file__).resolve().parents[2]


def command_json(command: list[str], timeout: float) -> dict:
    completed = subprocess.run(command, cwd=REPO, text=True, capture_output=True,
                               check=True, timeout=timeout)
    try:
        result = json.loads(completed.stdout)
    except json.JSONDecodeError as error:
        raise ValueError(f"Command did not return a single JSON object: {command[0]}") from error
    if not isinstance(result, dict):
        raise ValueError("Command returned a non-object JSON result")
    return result


def lean_command(script: str, *arguments: object) -> list[str]:
    return ["lake", "env", "lean", "--run", str(REPO / "scripts" / "shor" / script),
            *(str(argument) for argument in arguments)]


def run(args: argparse.Namespace) -> dict:
    N = args.modulus
    if N <= 1 or args.attempts < 0 or args.timeout <= 0:
        raise ValueError("Require modulus>1, nonnegative attempts and positive timeout")
    if args.base is not None and not 0 < args.base < N:
        raise ValueError("Debug base must lie in [1,N)")
    if args.precision is not None and args.precision < 0:
        raise ValueError("Experimental precision must be nonnegative")
    precision_arguments = [] if args.precision is None else [args.precision]
    backend = args.backend or [sys.executable, "-B", "-m", "scripts.shor.shor_sparse_backend"]
    if not backend or not all(isinstance(value, str) and value for value in backend):
        raise ValueError("Backend argv must be nonempty")
    receipts: list[dict[str, int]] = []
    transcript: list[dict] = []
    factor = None
    with tempfile.TemporaryDirectory(prefix="leanqwire-shor-") as directory:
        temporary = Path(directory)
        receipt_path = temporary / "receipts.json"
        for attempt in range(args.attempts):
            a = args.base if args.base is not None else secrets.randbelow(N - 1) + 1
            entry: dict = {"attempt": attempt + 1, "base": a,
                           "precisionMode": "default-verified" if args.precision is None else "override-experiment"}
            expected_precision = args.precision
            if math.gcd(a, N) != 1:
                sample = 0
                entry["kind"] = "classical-gcd"
            else:
                prefix = temporary / f"attempt-{attempt + 1}"
                metadata = command_json(lean_command("ExportShorCircuit.lean", N, a, prefix,
                                                    *precision_arguments), args.timeout)
                if metadata.get("status") != "quantum-circuit":
                    raise ValueError("Unit-base generator did not return a quantum circuit")
                expected_precision = metadata.get("precision")
                if type(expected_precision) is not int or expected_precision < 0:
                    raise ValueError("Invalid exported estimator precision")
                if args.precision is not None and expected_precision != args.precision:
                    raise ValueError("Generator ignored the requested experimental precision")
                result = command_json([*backend, str(prefix) + ".qasm", str(prefix) + ".json"], args.timeout)
                sample = result.get("sample")
                if type(sample) is not int or not 0 <= sample < (1 << expected_precision):
                    raise ValueError("Backend returned an invalid estimator integer")
                entry.update({"kind": "quantum", "nativeGates": metadata.get("gateCount"),
                              "qubits": metadata.get("qubits")})
            receipts.append({"base": a, "sample": sample})
            receipt_path.write_text(json.dumps(receipts))
            checked = command_json(lean_command("RunShorMeasurements.lean", N, receipt_path,
                                               *precision_arguments), args.timeout)
            if checked.get("modulus") != N:
                raise ValueError("Receipt checker returned a different modulus")
            if expected_precision is not None and checked.get("estimator_width") != expected_precision:
                raise ValueError("Generator and checked postprocessor precisions differ")
            factor = checked.get("factor")
            if factor is not None and (type(factor) is not int or not 1 < factor < N or N % factor != 0):
                raise ValueError("Receipt checker returned an invalid factor")
            entry.update({"sample": sample, "factor": factor,
                          "precision": checked.get("estimator_width")})
            transcript.append(entry)
            if factor is not None:
                break
    return {"modulus": N, "factor": factor, "attemptsRequested": args.attempts,
            "attemptsRun": len(receipts),
            "baseMode": "fixed-debug" if args.base is not None else "uniform-independent",
            "precisionMode": "default-verified" if args.precision is None else "override-experiment",
            "precisionOverride": args.precision,
            "backend": "external" if args.backend else "sparse-native-floating",
            "receipts": receipts, "transcript": transcript}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("--attempts", type=int, default=8)
    parser.add_argument("--timeout", type=float, default=300, help="per external/Lean command timeout in seconds")
    parser.add_argument("--base", type=int, help="fixed base for debugging; disables the uniform-base guarantee")
    parser.add_argument("--precision", type=int,
                        help="experimental estimator width; disables the default-width success guarantee")
    parser.add_argument("--backend", nargs=argparse.REMAINDER,
                        help="external backend argv; qasm and json paths are appended")
    args = parser.parse_args()
    try:
        print(json.dumps(run(args), sort_keys=True))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error


if __name__ == "__main__":
    main()
