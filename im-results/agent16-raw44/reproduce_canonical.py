#!/usr/bin/env python3
"""Regenerate the complete candidate 0RD or 1RC branch source modules."""
import argparse
import gzip
import json
import subprocess
import sys
from pathlib import Path
from emit_canonical import emit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

def main():
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--branch", choices=["0RD","1RC"], required=True)
    p.add_argument("--threshold", type=int, default=145)
    a = p.parse_args()
    b = a.branch
    output = a.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    far = output / "far"
    far.mkdir(exist_ok=True)
    prefix = "Raw44NewB1" + b
    witnesses = json.loads(gzip.decompress((HERE / (b+"-witnesses.json.gz")).read_bytes()))
    for i, (t, rev, digits) in enumerate(witnesses["far"], 1):
        (far / f"{i}.out").write_text(f"HIT {i} {t} {len(digits)//2} {rev} DFA " + " ".join(digits) + " MASK\n")
    pump = output / "pump.jsonl"
    pump.write_text("".join(json.dumps(row, separators=(",",":"))+"\n" for row in witnesses["pump"]))
    data = json.loads(subprocess.check_output(["node", str(HERE/"canonical_search.cjs"), json.dumps({"b1":b})]))
    emit(data, output, prefix, far, pump, a.threshold)
    with (output / (prefix+"Pump.lean")).open("w") as f:
        subprocess.run([sys.executable, str(ROOT/"im-results/agent19-raw40-cut/emit_autopump.py"),
                        str(pump), "BB6.Agent16"+prefix+".Pump"], check=True, stdout=f)

if __name__ == "__main__":
    main()
