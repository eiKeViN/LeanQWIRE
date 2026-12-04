"""Measure isolated kernel-checked graph-row execution, with identical Lean imports."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import sys


EXECUTORS = {
    "reference": "Clifford.forwardReference",
    "sparse": "Clifford.forward",
    "local": "CliffordLocal.forward",
}


def source(mode: str, width: int, vertex: int) -> str:
    return f'''module
import HeisenbergLogic.Applications.GraphCertificates.Basic
import HeisenbergLogic.Automation.CliffordLocal
import all Lean.Util.CollectAxioms
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false
namespace CliffordResourceProbe
open HeisenbergLogic HeisenbergLogic.Stabilizer HeisenbergLogic.Automation
open HeisenbergLogic.Applications
/-- Full phase and every spectator label are independently specified in the target. -/
theorem checked :
    decide (({EXECUTORS[mode]} (graphCircuit (Benchmarks.completeEdges {width} 5))
      (PhasedPauli.atom ({vertex} : Fin {width}) .x)).map PhasedPauli.code =
      some (graphGenerator (Benchmarks.completeEdges {width} 5) ({vertex} : Fin {width})).code)
      = true := by decide +kernel
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``CliffordResourceProbe.checked
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {{ax}}"
end CliffordResourceProbe
'''


def measure(root: Path, mode: str, width: int, vertex: int) -> dict:
    # A fresh wrapper makes RUSAGE_CHILDREN independent for every Lean process tree.
    with tempfile.TemporaryDirectory(prefix="leanqwire-clifford-") as directory:
        path = Path(directory) / "Probe.lean"
        path.write_text(source(mode, width, vertex))
        command = ["lake", "env", "lean", "-R", directory, "-j1", "-DElab.async=false", str(path)]
        wrapper = """import json,resource,subprocess,sys,time
start=time.monotonic()
r=subprocess.run(json.loads(sys.argv[1]),capture_output=True,text=True)
u=resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps(dict(exit_code=r.returncode,wall_seconds=time.monotonic()-start,max_child_rss_kib=u.ru_maxrss,log=r.stdout+r.stderr)))
"""
        result = subprocess.run([os.sys.executable, "-B", "-c", wrapper, json.dumps(command)],
                                cwd=root, check=True, capture_output=True, text=True)
        row = json.loads(result.stdout)
        if not row["exit_code"]:
            row.pop("log")
        row.update(mode=mode, width=width, vertex=vertex)
        return row


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=30)
    parser.add_argument("--mode", choices=["all", *EXECUTORS], default="all")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if sys.platform != "linux":
        parser.error("Linux is required for the recorded RSS units")
    if args.width < 6:
        parser.error("width must exceed the five active vertices")
    root = Path(__file__).resolve().parents[2]
    modes = EXECUTORS if args.mode == "all" else [args.mode]
    rows = []
    for vertex in (0, args.width - 1):
        for mode in modes:
            row = measure(root, mode, args.width, vertex)
            rows.append(row)
            print(json.dumps(row), flush=True)
    report = dict(measurements=rows,
                  conditions="Fresh single-worker Lean processes, same imports, existing dependency artifacts. Fixed mode order: reference, sparse, local. Wall time includes startup/imports and may reflect OS page-cache order effects. RSS is maximum single child, not concurrent total. Every probe has maxHeartbeats=4000000 and maxRecDepth=100000, the former closed graph-certificate limits; production generic proofs need neither override. Every successful proof is kernel checked and axiom audited. Failed probes retain their exit code and diagnostic log.")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    return int(any(row["exit_code"] for row in rows))


if __name__ == "__main__":
    raise SystemExit(main())
