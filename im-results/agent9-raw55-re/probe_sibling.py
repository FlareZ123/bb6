#!/usr/bin/env python3
"""Reproducible first-hole and FAR probe for a Raw55 E1 sibling.

The probe is deliberately separate from a Cover claim: it records the exact
partition, source table list, and bounded FAR search output.  Lean acceptance
still requires the generated certificate to be checked by the existing
Raw55 sibling consumer.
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
REPO = ROOT.parent.parent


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

    with tempfile.TemporaryDirectory(prefix="raw55-probe-") as tmp:
        work = Path(tmp)
        partition_bin = work / "fast_partition"
        farbank_bin = work / "farbank"
        subprocess.run([
            "g++", "-std=c++20", "-O3",
            str(IM / "agent2-tnf-raw124" / "fast_partition.cpp"),
            "-o", str(partition_bin)
        ], check=True)
        prefix = work / "partition"
        subprocess.run([str(partition_bin), parent, "1000", "32", str(prefix)], check=True)
        open_bytes = prefix.with_suffix(".open").read_bytes()
        tree_bytes = prefix.with_suffix(".json").read_bytes()
        rows = open_bytes.decode().splitlines()
        tree = json.loads(tree_bytes)
        assert len(rows) == len(set(rows))
        assert all(len(row.replace("_", "")) == 36 for row in rows)

        root_tree = json.loads((IM / "agent25-raw55" / "Raw55-cut.json").read_text())
        expected = collect_open(root_tree[3][moves.index(args.move)])
        assert set(rows) == set(expected), (
            f"fresh partition differs from the maintained Raw55 cut: "
            f"{len(rows)} vs {len(expected)} open leaves"
        )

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
        codes = [combined[i] for i in sorted(combined)]

        (args.out / "open.txt").write_bytes(open_bytes)
        (args.out / "tree.json").write_bytes(tree_bytes)
        (args.out / "farbank-search.log").write_text(far_log)
        (args.out / "seed-bank.log").write_text(seeded_log)
        (args.out / "far-codes.txt").write_text("\n".join(codes) + ("\n" if codes else ""))
        report = {
            "move": args.move,
            "parent": parent,
            "candidate_weighted_bound": 7014,
            "partition": {
                "open_count": len(rows),
                "tree_counts": stats(tree),
                "tree_root": tree[:3],
                "open_sha256": sha(open_bytes),
                "tree_sha256": sha(tree_bytes),
                "matches_maintained_raw55_cut": True,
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
            },
            "interpretation": (
                "Discovery evidence only. The exact table partition and FAR "
                "codes must still be regenerated and checked by the existing "
                "Lean Raw55 sibling source-acceptance workflow."
            ),
        }
        (args.out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
