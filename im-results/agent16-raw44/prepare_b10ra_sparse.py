#!/usr/bin/env python3
"""Regenerate three exact Raw44 B1=0RA sparse certificates with Agent47's
existing search and row-sharded Lean emitter. No new proof checker.
Run from any directory; optional --output for a temporary source root.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SPARSE = HERE.parent / "agent47-raw111-cut"
# ID: (literal, width, state count, left edges, right edges, raw output SHA256)
SPECS = {
    133: ("1RB0LE_1RC0RA_0RD0RF_1LD1LB_1LA0LA_1LA---", 25, 141645, 1003, 6112,
          "00882101fac6968c5d6cf0160e4887581e6da450897e63f5bbd777a0f909efab"),
    136: ("1RB0LE_1RC0RA_0RD1RF_1LD1LB_1LA0LA_0RA---", 25, 130451, 964, 6049,
          "64f93e861cbf6e62a84d21b78a45d55a8798414335e920dbce9bf496b93b198a"),
    147: ("1RB0LE_1RC0RA_0RD0RC_1LD1LB_1LA0LF_1LC---", 24, 5851, 398, 334,
          "68f7872356eee7707d2bb36543f0968cc285862da12b7f6a5d2c1a2e8b9200c5"),
}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("id", type=int, choices=sorted(SPECS))
    ap.add_argument("--output", type=Path, default=HERE)
    args = ap.parse_args()
    i = args.id
    literal, width, n, le, re, digest = SPECS[i]
    bank = json.loads((HERE / "b1-0RA-frontier-witnesses.json").read_text())
    # The current bank may move an accepted literal from miss to external.
    matches = [row for key in ("miss", "external") for row in bank[key]
               if row[0] == i and row[1] == literal]
    assert len(matches) == 1, (i, literal, matches)
    spec = importlib.util.spec_from_file_location("agent47_sparse_emitter", SPARSE / "emit_sparse.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "ngram_sparse"
        subprocess.run(["g++", "-O3", "-std=c++17", str(SPARSE / "ngram_sparse.cpp"), "-o", str(exe)], check=True)
        raw = subprocess.check_output([str(exe), str(width)], input=f"{i} {literal}\n".encode())
    assert hashlib.sha256(raw).hexdigest() == digest, (i, hashlib.sha256(raw).hexdigest())
    row_id, data = raw.decode().strip().split(maxsplit=1)
    assert int(row_id) == i
    name, namespace = mod.emit(args.output, i, literal, data, width=width,
                               module_name=f"Raw44B10RASparse{i}", expected=(n, le, re))
    assert name == f"Raw44B10RASparse{i}" and namespace.endswith("." + name)
    (args.output / f"{name}.certificate.txt").write_bytes(raw)
    print(f"PASS: {literal}, k={width}, {n} states, {le}/{re} edges, sha256={digest}")

if __name__ == "__main__":
    main()
