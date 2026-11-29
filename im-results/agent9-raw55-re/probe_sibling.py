#!/usr/bin/env python3
"""Probe FAR certificates for one exact Raw55 canonical E1 sibling branch.

The maintained Raw55 cut is a quotient-aware PartialAudit.  This script takes
its selected subtree verbatim and searches only its open canonical residual
tables; re-running the raw 1000-step partition on the six-hole parent would
produce a different, much larger refinement and is not the same task.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
IM = ROOT.parent


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def stats(tree):
    counts = Counter()

    def visit(node):
        counts[node[0]] += 1
        if node[0] == "split":
            for child in node[3]:
                visit(child)

    visit(tree)
    return dict(sorted(counts.items()))


def collect_open(tree):
    out = []

    def visit(node):
        if node[0] == "open":
            out.append(node[1])
        elif node[0] == "split":
            for child in node[3]:
                visit(child)

    visit(tree)
    return out


def run_farbank(binary: Path, max_states: int, rows: list[str], seed_file: Path | None):
    stdin = "".join(f"{i} {row.replace('_', '')}\n" for i, row in enumerate(rows))
    cmd = [str(binary), str(max_states)]
    if seed_file is not None:
        cmd.append(str(seed_file))
    proc = subprocess.run(cmd, input=stdin, text=True, capture_output=True, check=True)
    hits = {}
    for line in proc.stdout.splitlines():
        fields = line.split()
        if len(fields) >= 3:
            idx, reverse, digits = fields[:3]
            hits[int(idx)] = reverse + digits
    return hits, proc.stderr


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("move", help="E1 move, e.g. 1LF")
    parser.add_argument("--max-states", type=int, default=6)
    parser.add_argument("--out", type=Path, default=Path("/tmp/raw55-sibling-probe"))
    args = parser.parse_args()

    moves = [w + d + q for w in "01" for d in "LR" for q in "ABCDEF"]
    if args.move not in moves:
        raise SystemExit(f"unsupported move {args.move!r}")
    parent = f"1RB---_1RC---_0RD---_1LD0RE_---{args.move}_------"
    args.out.mkdir(parents=True, exist_ok=True)

    root_tree_bytes = (IM / "agent25-raw55" / "Raw55-cut.json").read_bytes()
    root_tree = json.loads(root_tree_bytes)
    assert root_tree[0] == "split" and root_tree[2] == 9
    branch = root_tree[3][moves.index(args.move)]
    rows = collect_open(branch)
    assert len(rows) == len(set(rows))
    assert all(len(row.replace("_", "")) == 36 for row in rows)
    branch_bytes = (json.dumps(branch, separators=(",", ":")) + "\n").encode()

    with tempfile.TemporaryDirectory(prefix="raw55-probe-") as tmp:
        work = Path(tmp)
        farbank_bin = work / "farbank"
        subprocess.run([
            "g++", "-std=c++20", "-O3",
            str(IM / "agent19-raw40-cut" / "farbank.cpp"),
            "-o", str(farbank_bin)
        ], check=True)

        far_hits, far_log = run_farbank(farbank_bin, args.max_states, rows, None)

        sibling_data = json.loads((ROOT / "siblings.json").read_text())
        seed_codes = set((ROOT / "far_seeds.txt").read_text().split())
        for spec in sibling_data.values():
            seed_codes.update(spec.get("seeds", []))
        seed_file = work / "seed-union.txt"
        seed_file.write_text("\n".join(sorted(seed_codes)) + "\n")
        seeded_hits, seeded_log = run_farbank(farbank_bin, 0, rows, seed_file)

        combined = dict(seeded_hits)
        combined.update(far_hits)
        missing = [i for i in range(len(rows)) if i not in combined]
        codes = sorted(set(combined.values()))

        (args.out / "open.txt").write_text("\n".join(rows) + ("\n" if rows else ""))
        (args.out / "branch-tree.json").write_bytes(branch_bytes)
        (args.out / "root-tree.sha256").write_text(sha(root_tree_bytes) + "\n")
        (args.out / "farbank-search.log").write_text(far_log)
        (args.out / "seed-bank.log").write_text(seeded_log)
        (args.out / "far-codes.txt").write_text("\n".join(codes) + ("\n" if codes else ""))
        report = {
            "move": args.move,
            "parent": parent,
            "candidate_weighted_bound": 7014,
            "source_cut_sha256": sha(root_tree_bytes),
            "branch": {
                "open_count": len(rows),
                "tree_counts": stats(branch),
                "tree_root": branch[:3],
                "open_sha256": sha(("".join(row + "\n" for row in rows)).encode()),
                "branch_tree_sha256": sha(branch_bytes),
            },
            "far_search": {
                "max_states": args.max_states,
                "hits": len(far_hits),
                "codes": {str(i): far_hits[i] for i in sorted(far_hits)},
            },
            "seed_bank": {
                "seed_count": len(seed_codes),
                "hits": len(seeded_hits),
                "codes": {str(i): seeded_hits[i] for i in sorted(seeded_hits)},
            },
            "combined": {
                "covered": len(combined),
                "missing_indices": missing,
                "missing_tables": [rows[i] for i in missing],
                "codes": {str(i): combined[i] for i in sorted(combined)},
                "unique_seed_codes": codes,
            },
            "interpretation": (
                "Discovery evidence only. A complete parent Cover requires the "
                "exact branch PartialAudit to be rebuilt with these FAR leaves "
                "and source-checked by Lean."
            ),
        }
        (args.out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
