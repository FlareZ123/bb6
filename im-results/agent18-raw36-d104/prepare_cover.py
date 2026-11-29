#!/usr/bin/env python3
"""Convert the exact D104 candidate partition to independently checked Lean source.

Usage: python prepare_cover.py --census CENSUS_DIR --banks BANK_DIR --out LEAN_DIR
BANK_DIR is the output of prepare_banks.py. No generated theorem is accepted
until its source dependency closure and transitive axiom audit succeed.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OPEN_SHA = "584ea84f4f6594949996c04c132eead34de829d56a8e7ddba234385d10502630"
BINARY = "1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0LD"
CYCLES = {
    "1RB0RF_1RC---_0RD1RA_0LD0LE_1RA1LE_1LD0RA": [0, 265, True, -9],
    "1RB1LD_1RC0RB_0RD0RF_0LD0LE_1RA1LE_---0LB": [146, 416, True, -6],
    "1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0RD": [144, 406, True, -6],
}
def canonical(t):
    raw = t.replace("_", "")
    if not re.fullmatch(r"(?:---|[01][LR][A-F]){12}", raw):
        raise ValueError(f"invalid literal: {t!r}")
    return "_".join(raw[i:i+6] for i in range(0, 36, 6))

def read_tsv(path, decode=lambda x: x):
    out = {}
    for line in path.read_text().splitlines():
        t, v = line.split("\t", 1)
        t = canonical(t)
        if t in out:
            raise ValueError(f"duplicate table in {path}: {t}")
        out[t] = decode(v)
    return out

def check_partition(opens, families):
    seen = set()
    for name, rows, expected in families:
        if len(rows) != expected:
            raise ValueError(f"{name}: {len(rows)} != {expected}")
        overlap = seen & set(rows)
        if overlap:
            raise ValueError(f"{name} overlaps another family: {min(overlap)}")
        seen.update(rows)
    if seen != opens:
        raise ValueError(f"partition mismatch: missing={len(opens-seen)} excess={len(seen-opens)}")

def dump(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n")

def emit_bank(rows, out, stem):
    from emit import emit
    mapping = {}
    ns = "BB6.Agent31D104." + stem
    items = sorted(rows.items())
    # Keep individual modules small; independent child source closures can reuse them.
    for start in range(0, len(items), 8):
        module = f"{stem}{start//8:03d}"
        lines = ["import TwoSidedAutomata", "import FARCheck",
                 "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
                 f"namespace {ns}", "open BB6Coverage"]
        for i, (table, spec) in enumerate(items[start:start+8], start):
            source, n, shape = emit(i, table, spec)
            lines.append(source)
            mapping[table] = {"kind": "proven", "module": module,
                              "namespace": f"{ns}.M{i}"}
            print(module, i, table, n, shape, flush=True)
        lines.append(f"end {ns}")
        (out / (module + ".lean")).write_text("\n".join(lines) + "\n")
    return mapping

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--census", type=Path, required=True)
    ap.add_argument("--banks", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    # Fail closed before any expensive generation if the exact bank is wrong.
    raw = (a.banks / "opens.txt").read_bytes()
    if hashlib.sha256(raw).hexdigest() != OPEN_SHA:
        raise ValueError("OPEN roster hash mismatch")
    open_list = [canonical(t) for t in raw.decode().splitlines()]
    opens = set(open_list)
    if len(open_list) != len(opens) or len(opens) != 60104:
        raise ValueError("OPEN roster cardinality mismatch")
    far = read_tsv(a.banks / "far.tsv")
    structured = read_tsv(a.banks / "structured.tsv", json.loads)
    new = read_tsv(a.banks / "new.tsv", json.loads)
    cycles = json.loads((a.banks / "cycles.json").read_text())
    residual = [canonical(t) for t in (a.banks / "remaining.txt").read_text().splitlines()]
    if cycles != CYCLES or residual != [BINARY]:
        raise ValueError("cycle or binary leaf identity mismatch")
    check_partition(opens, [("far", far, 58657), ("structured", structured, 1368),
                            ("new", new, 75), ("cycles", cycles, 3),
                            ("binary", {BINARY}, 1)])
    # The 25 expensive certificates previously used quotient compression.
    # Replay the compressed forms rather than accidentally emitting the large originals.
    source25 = read_tsv(HERE / "new-structured25.tsv", json.loads)
    if len(source25) != 25 or any(new.get(t) != v for t, v in source25.items()):
        raise ValueError("25-row compression input differs from candidate bank")
    compact_path = a.out / "d104-compact25.tsv"
    subprocess.run([sys.executable, str(HERE / "compress.py"),
                    str(HERE / "new-structured25.tsv"), str(compact_path)], check=True)
    compact = read_tsv(compact_path, json.loads)
    if set(compact) != set(source25):
        raise ValueError("compression changed exact literal keys")
    new.update(compact)
    proof = emit_bank(structured, a.out, "Raw36D104Inherited")
    proof.update(emit_bank(new, a.out, "Raw36D104Extra"))
    for t, (entry, period, right, boundary) in cycles.items():
        proof[t] = {"kind": "cycle", "entry": entry, "period": period,
                    "right": right, "boundary": boundary}
    proof[BINARY] = {"kind": "proven", "module": "Raw36D104BinaryCounter",
                     "namespace": "BB6.Agent31D104Binary"}
    check_partition(opens, [("far", far, 58657), ("proof", proof, 1447)])
    far_json, proof_json = a.out / "d104-far.json", a.out / "d104-proofs.json"
    dump(far_json, far)
    dump(proof_json, proof)
    from generate_d104 import generate
    generate(a.census, far_json, proof_json, a.out)

if __name__ == "__main__":
    main()
