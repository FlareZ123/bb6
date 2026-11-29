#!/usr/bin/env python3
"""Probe FAR and n-gram certificates for exact Raw55 canonical residuals.

The maintained Raw55 cut is quotient-aware.  This script reads its
PartialAudit subtree(s) verbatim; it does not substitute a fresh raw
enumeration for the canonical residual roster.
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
CLOSED_SIBLINGS = {"0RD", "0RE", "1LC", "1RD", "0LB", "0RF"}
SWEEP_MOVES = {"0LA", "1LB", "1RC"}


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


def e1_move(row: str) -> str:
    groups = row.split("_")
    assert len(groups) == 6 and all(len(group) == 6 for group in groups)
    return groups[4][3:6]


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


def run_ngram(binary: Path, max_width: int, rows: list[str]):
    stdin = "".join(f"{i} {row.replace('_', '')}\n" for i, row in enumerate(rows))
    proc = subprocess.run([str(binary), str(max_width)], input=stdin,
                          text=True, capture_output=True, check=True)
    hits = {}
    for line in proc.stdout.splitlines():
        fields = line.split(maxsplit=1)
        if len(fields) == 2:
            hits[int(fields[0])] = fields[1]
    return hits, proc.stderr


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("move", help="E1 move (e.g. 1LF) or ALL remaining canonical leaves")
    parser.add_argument("--max-states", type=int, default=6)
    parser.add_argument("--ngram-max-width", type=int, default=0)
    parser.add_argument("--out", type=Path, default=Path("/tmp/raw55-sibling-probe"))
    args = parser.parse_args()

    moves = [w + d + q for w in "01" for d in "LR" for q in "ABCDEF"]
    raw_mode = args.move.startswith("RAW")
    raw_move = args.move[3:] if raw_mode else args.move
    if args.move != "ALL" and raw_move not in moves:
        raise SystemExit(f"unsupported move {args.move!r}")
    args.out.mkdir(parents=True, exist_ok=True)

    root_tree_bytes = (IM / "agent25-raw55" / "Raw55-cut.json").read_bytes()
    root_tree = json.loads(root_tree_bytes)
    assert root_tree[0] == "split" and root_tree[2] == 9

    if raw_mode:
        parent = f"1RB---_1RC---_0RD---_1LD0RE_---{raw_move}_------"
        with tempfile.TemporaryDirectory(prefix="raw55-raw-partition-") as tmp:
            work = Path(tmp)
            partition_bin = work / "fast_partition"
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
            branch_tree = json.loads(tree_bytes)
            source_stats = stats(branch_tree)
            (args.out / "raw-partition-tree.json").write_bytes(tree_bytes)
            (args.out / "raw-partition-open.txt").write_bytes(open_bytes)
        parent = f"raw 1000/32 partition of {parent}"
    elif args.move == "ALL":
        all_rows = collect_open(root_tree)
        sweep_tables = {
            f"1RB---_1RC---_0RD0RC_1LD0RE_---{move}_------"
            for move in SWEEP_MOVES
        }
        rows = [row for row in all_rows
                if e1_move(row) not in CLOSED_SIBLINGS and row not in sweep_tables]
        assert len(rows) == 225, f"expected 225 post-sweep, post-sibling residuals; got {len(rows)}"
        source_stats = stats(root_tree)
        branch_tree = root_tree
        parent = "Raw55 root residual roster after three sweeps and six accepted sibling Covers"
    else:
        branch_tree = root_tree[3][moves.index(args.move)]
        rows = collect_open(branch_tree)
        source_stats = stats(branch_tree)
        parent = f"1RB---_1RC---_0RD---_1LD0RE_---{args.move}_------"
    assert len(rows) == len(set(rows))
    assert all(len(row.replace("_", "")) == 36 for row in rows)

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
        far_missing = [i for i in range(len(rows)) if i not in combined]
        far_codes = sorted(set(combined.values()))

        ngram_hits = {}
        ngram_log = ""
        if args.ngram_max_width:
            ngram_bin = work / "ngram"
            subprocess.run([
                "g++", "-std=c++20", "-O3",
                str(IM / "agent1-ngram" / "ngram.cpp"),
                "-o", str(ngram_bin)
            ], check=True)
            ngram_hits, ngram_log = run_ngram(ngram_bin, args.ngram_max_width, rows)

        (args.out / "open.txt").write_text("\n".join(rows) + ("\n" if rows else ""))
        if not raw_mode:
            (args.out / "branch-tree.json").write_text(json.dumps(branch_tree, separators=(",", ":")) + "\n")
        (args.out / "root-tree.sha256").write_text(sha(root_tree_bytes) + "\n")
        (args.out / "farbank-search.log").write_text(far_log)
        (args.out / "seed-bank.log").write_text(seeded_log)
        (args.out / "far-codes.txt").write_text("\n".join(far_codes) + ("\n" if far_codes else ""))
        (args.out / "ngram-proofs.txt").write_text(
            "".join(f"{i} {proof}\n" for i, proof in sorted(ngram_hits.items())))
        (args.out / "ngram-search.log").write_text(ngram_log)

        combined_closed = set(combined) | set(ngram_hits)
        missing = [i for i in range(len(rows)) if i not in combined_closed]
        by_move = Counter(e1_move(row) for row in rows)
        far_by_move = Counter(e1_move(rows[i]) for i in combined)
        ngram_by_move = Counter(e1_move(rows[i]) for i in ngram_hits)
        report = {
            "move": args.move,
            "parent": parent,
            "candidate_weighted_bound": 7014,
            "source_cut_sha256": sha(root_tree_bytes),
            "partition": {
                "open_count": len(rows),
                "tree_counts": source_stats,
                "e1_distribution": dict(sorted(by_move.items())),
            },
            "far_search": {
                "max_states": args.max_states,
                "hits": len(far_hits),
                "seed_hits": len(seeded_hits),
                "combined_hits": len(combined),
                "by_e1_move": dict(sorted(far_by_move.items())),
                "codes": {str(i): combined[i] for i in sorted(combined)},
            },
            "ngram_search": {
                "max_width": args.ngram_max_width,
                "hits": len(ngram_hits),
                "by_e1_move": dict(sorted(ngram_by_move.items())),
                "proof_sha256": sha((args.out / "ngram-proofs.txt").read_bytes()),
                "proof_indices": sorted(ngram_hits),
            },
            "combined": {
                "covered": len(combined_closed),
                "missing_indices": missing,
                "missing_tables": [rows[i] for i in missing],
                "far_codes": far_codes,
                "ngram_proof_indices": sorted(ngram_hits),
            },
            "interpretation": (
                "Discovery evidence only. Any selected FAR or n-gram certificate "
                "must be regenerated into the Raw55 PartialAudit and checked by Lean."
            ),
        }
        (args.out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
