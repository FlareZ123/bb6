#!/usr/bin/env python3
"""Compare a hierarchical replay DAG root with the accelerated endpoint metadata."""
import argparse
import json
from pathlib import Path

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dag", type=Path)
    ap.add_argument("metadata", type=Path)
    args = ap.parse_args()
    rows = args.dag.read_text().splitlines()
    if not rows:
        raise SystemExit("empty hierarchical bridge DAG")
    fields = rows[-1].split()
    if len(fields) < 9:
        raise SystemExit(f"malformed DAG root: {fields}")
    n, q, h, w, Q, H, W, cost, child_count, *children = fields
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    meta = json.loads(args.metadata.read_text())
    expected = {
        "n": meta["width"], "q": meta["start_q"], "h": meta["start_h"],
        "w": meta["start_word"], "Q": meta["end_q"], "H": meta["end_h"],
        "W": meta["end_word"], "cost": meta["steps"],
    }
    actual = {"n": n, "q": q, "h": h, "w": w, "Q": Q, "H": H, "W": W, "cost": cost}
    if child_count != len(children) or actual != expected:
        for key in expected:
            if actual[key] != expected[key]:
                print(f"{key}: actual={actual[key]} expected={expected[key]}")
        if child_count != len(children):
            print(f"child count: {child_count} != {len(children)}")
        raise SystemExit("hierarchical bridge root disagrees with accelerated metadata")
    print(
        f"PASS bridge{meta['phase']}: {cost} steps, state {q}->{Q}, "
        f"head {h}->{H}, width {n}, {child_count} child references"
    )

if __name__ == "__main__":
    main()
