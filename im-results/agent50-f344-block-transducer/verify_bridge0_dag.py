#!/usr/bin/env python3
"""Compare the hierarchical bridge-zero DAG root with the independent block replay."""
import argparse
import json
from pathlib import Path

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("dag", type=Path)
    ap.add_argument("metadata", type=Path)
    args = ap.parse_args()
    rows = args.dag.read_text().splitlines()
    if not rows:
        raise SystemExit("empty bridge-zero DAG")
    f = rows[-1].split()
    if len(f) < 9:
        raise SystemExit(f"malformed root row: {f}")
    n, q, h, w, Q, H, W, cost, child_count, *children = f
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    m = json.loads(args.metadata.read_text())
    expected = {
        "n": m["width"],
        "q": m["start_q"],
        "h": m["start_h"],
        "w": m["start_word"],
        "Q": m["end_q"],
        "H": m["end_h"],
        "W": m["end_word"],
        "cost": m["steps"],
    }
    actual = {"n": n, "q": q, "h": h, "w": w, "Q": Q, "H": H, "W": W, "cost": cost}
    if child_count != len(children):
        raise SystemExit(f"root child count mismatch: {child_count} != {len(children)}")
    if actual != expected:
        for key in expected:
            if actual[key] != expected[key]:
                print(f"{key}: actual={actual[key]} expected={expected[key]}")
        raise SystemExit("hierarchical bridge-zero root disagrees with independent block replay")
    print(f"PASS: {cost} steps, state {q}->{Q}, head {h}->{H}, "
          f"width {n}, {child_count} child references")
if __name__ == "__main__":
    main()
