#!/usr/bin/env python3
"""Advisory table-compatibility crosswalk for Raw40 E0Eight residuals.

This does not certify branch reachability, halting bounds, or membership in a
BB(6) Cover. It only asks whether a community literal table extends one of the
66 five-hole residual partial tables after an A-fixed permutation of B..F.
"""
from __future__ import annotations

import csv
import hashlib
import itertools
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "im-results/agent42-raw40-crossing-splice/E0Eight-66.tsv"
COMMUNITY = ROOT / "im-results/agent19-hard-root-crosswalk/community-canonical37-advisory.json"
OUTPUT = ROOT / "im-results/agent42-raw40-crossing-splice/E0Eight-66-community-crosswalk.json"
TOKEN_RE = re.compile(r"HALT|---|[01][LR][A-F]")
STATES = "ABCDEF"
PERMUTATIONS = [
    {"A": "A", **dict(zip("BCDEF", p))}
    for p in itertools.permutations("BCDEF")
]


def parse_table(table: str) -> list[list[str]]:
    rows = table.split("_")
    if len(rows) != 6:
        raise ValueError(f"expected six state rows: {table!r}")
    parsed = []
    for row in rows:
        tokens = TOKEN_RE.findall(row)
        if len(tokens) != 2 or "".join(tokens) != row:
            raise ValueError(f"invalid two-slot row {row!r} in {table!r}")
        parsed.append(tokens)
    return parsed


def halt_slot(literal: dict) -> tuple[int, int] | None:
    trace = literal.get("first_use_trace") or {}
    slot = trace.get("halt_slot")
    if not slot:
        return None
    if len(slot) != 2 or slot[0] not in STATES or slot[1] not in "01":
        raise ValueError(f"invalid halt slot {slot!r}")
    return STATES.index(slot[0]), int(slot[1])


def extends(partial: list[list[str]], literal: list[list[str]],
            permutation: dict[str, str], halt: tuple[int, int] | None) -> bool:
    for source in range(6):
        for symbol in range(2):
            required = partial[source][symbol]
            if required == "---":
                continue
            literal_source = STATES.index(permutation[STATES[source]])
            actual = literal[literal_source][symbol]
            if actual == "---" and (literal_source, symbol) == halt:
                actual = "HALT"
            if required == "HALT":
                if actual != "HALT":
                    return False
            else:
                expected = required[:2] + permutation[required[2]]
                if actual != expected:
                    return False
    return True


def main() -> None:
    with MANIFEST.open(newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if len(rows) != 66:
        raise SystemExit(f"expected 66 E0Eight residuals, found {len(rows)}")
    community = json.loads(COMMUNITY.read_text())
    if community.get("schema") != "bb6-community-canonical37-advisory-crosswalk/v1":
        raise SystemExit("unexpected community crosswalk schema")

    if len(community["groups"]) != 515:
        raise SystemExit(f"expected 515 community groups, found {len(community['groups'])}")
    literal_total = sum(len(group.get("literals", [])) for group in community["groups"])
    if literal_total != 1094:
        raise SystemExit(f"expected 1094 community literal views, found {literal_total}")

    literals = []
    for group in community["groups"]:
        for literal in group.get("literals", []):
            literals.append({
                "group_id": group["group_id"],
                "literal_index": literal["literal_index"],
                "table": literal["table"],
                "status": literal.get("status"),
                "halt": halt_slot(literal),
                "parent_candidates": group.get("parent_candidates", []),
                "pending_overlay": group.get("pending_overlay"),
                "address_matched_candidates": literal.get("address_matched_candidates", []),
            })

    output_rows = []
    parent_counts = Counter()
    total_matches = 0
    for index, residual in enumerate(rows, start=1):
        partial = parse_table(residual["table"])
        unknown_slots = sum(token == "---" for row in partial for token in row)
        if unknown_slots != 5:
            raise SystemExit(f"residual {index} is not a five-hole table: {unknown_slots}")
        matches = []
        for literal in literals:
            full = parse_table(literal["table"])
            perms = [
                "".join(p[s] for s in STATES)
                for p in PERMUTATIONS
                if extends(partial, full, p, literal["halt"])
            ]
            if not perms:
                continue
            total_matches += 1
            for raw in literal["parent_candidates"]:
                parent_counts[str(raw)] += 1
            matches.append({
                "group_id": literal["group_id"],
                "literal_index": literal["literal_index"],
                "literal_status": literal["status"],
                "permutation_witness_count": len(perms),
                "permutation_witnesses": perms[:3],
                "raw_parent_candidates": literal["parent_candidates"],
                "address_matched_raw_ids": sorted({
                    candidate.get("raw") for candidate in literal["address_matched_candidates"]
                    if candidate.get("raw") is not None
                }),
                "pending_overlay": literal["pending_overlay"],
            })
        output_rows.append({
            "residual_index": index,
            "branch_address": residual["address"],
            "partial_table": residual["table"],
            "unknown_slots": unknown_slots,
            "matching_literal_count": len(matches),
            "matching_group_ids": sorted({m["group_id"] for m in matches}),
            "matches": matches,
        })

    matched = sum(bool(r["matches"]) for r in output_rows)
    out = {
        "schema": "bb6-raw40-e0-eight-community-crosswalk/v1",
        "status": (
            "advisory table compatibility only; no branch-address reachability, "
            "Cover membership, or halting-bound conclusion is certified"
        ),
        "sources": {
            "residual_manifest": str(MANIFEST.relative_to(ROOT)),
            "residual_manifest_sha256": hashlib.sha256(MANIFEST.read_bytes()).hexdigest(),
            "community_crosswalk": str(COMMUNITY.relative_to(ROOT)),
            "community_crosswalk_sha256": hashlib.sha256(COMMUNITY.read_bytes()).hexdigest(),
        },
        "method": {
            "state_permutations": 120,
            "start_state_fixed": "A",
            "unknown_residual_slot": "---",
            "assigned_halt": "HALT",
            "community_halt_slot": "normalized from first_use_trace.halt_slot",
            "branch_address_used_for_matching": False,
        },
        "summary": {
            "residuals": len(output_rows),
            "residuals_with_literal_extensions": matched,
            "residuals_without_literal_extensions": len(output_rows) - matched,
            "literal_extension_matches": total_matches,
            "literal_match_counts_by_raw_parent_candidate": dict(sorted(parent_counts.items())),
        },
        "residuals": output_rows,
    }
    OUTPUT.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps(out["summary"], sort_keys=True))


if __name__ == "__main__":
    main()
