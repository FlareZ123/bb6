#!/usr/bin/env python3
"""Verify the hierarchical finite entry ends at the exact local pump predicate."""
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
        raise SystemExit("empty pump-entry DAG")
    fields = rows[-1].split()
    if len(fields) < 9:
        raise SystemExit(f"malformed pump-entry root: {fields}")
    n, q, h, w, Q, H, W, cost, child_count, *children = fields
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    meta = json.loads(args.metadata.read_text())
    expected = {
        "n": meta["width"], "q": meta["start_q"], "h": meta["start_h"],
        "w": meta["start_word"], "Q": meta["end_q"], "H": meta["end_h"],
        "cost": meta["steps"],
    }
    actual = {"n": n, "q": q, "h": h, "w": w, "Q": Q, "H": H, "W": W, "cost": cost}
    if child_count != len(children) or any(actual[k] != expected[k] for k in expected):
        for key in expected:
            if actual[key] != expected[key]:
                print(f"{key}: actual={actual[key]} expected={expected[key]}")
        if child_count != len(children):
            print(f"child count: {child_count} != {len(children)}")
        raise SystemExit("hierarchical pump-entry root disagrees with exact expected endpoint")
    if len(W) != n or H < 152 or H + 3 >= n:
        raise SystemExit("malformed pump-entry output window")
    window_bits = "".join(f"{int(c, 16):04b}" for c in meta["pump_window_hex"])
    if len(window_bits) != 156 or window_bits[:3] != "000":
        raise SystemExit("bad 156-bit local pump window encoding")
    descending = "".join(W[H + 3 - j] for j in range(156))
    if descending != window_bits:
        raise SystemExit("hierarchical endpoint does not match the independently replayed 156-bit window")
    if any(bit != "0" for bit in W[H + 1:]):
        raise SystemExit("right exterior is not blank at pump entry")
    print(
        f"PASS pump entry: {cost} steps, state {q}->{Q}, head {h}->{H}, "
        f"156-bit window and blank right exterior, width {n}, {child_count} child references"
    )

if __name__ == "__main__":
    main()
