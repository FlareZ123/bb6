#!/usr/bin/env python3
"""Exact-label crosswalk of the q0-148 partial parent against the current community roster.

Run from the repository root:
    python3 im-results/agent39-q0148-recovery/crosswalk_community_holdouts.py

This deliberately checks literal compatibility only. It does not canonicalize under
state renaming, tape reflection, symbol complement, or any other equivalence.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

RESOURCE = Path("resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt")
PARENT = "1RB1LC_1RC---_0LA0LD_------_------_------"


def literals_by_group(text: str) -> list[list[str]]:
    groups: list[list[str]] = []
    for block in re.split(r"\n\s*\n", text.strip()):
        literals: list[str] = []
        for line in block.splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            token = line.split()[0]
            rows = token.split("_")
            if len(rows) == 6 and all(len(row) == 6 for row in rows):
                literals.append(token)
        if literals:
            groups.append(literals)
    return groups


def extends_parent(parent: str, literal: str) -> bool:
    parent_rows = parent.split("_")
    literal_rows = literal.split("_")
    if len(parent_rows) != 6 or len(literal_rows) != 6:
        return False
    for p_row, t_row in zip(parent_rows, literal_rows):
        if len(p_row) != 6 or len(t_row) != 6:
            return False
        for symbol in range(2):
            fixed = p_row[3 * symbol : 3 * symbol + 3]
            actual = t_row[3 * symbol : 3 * symbol + 3]
            if fixed != "---" and fixed != actual:
                return False
    return True


def main() -> None:
    groups = literals_by_group(RESOURCE.read_text(encoding="utf-8"))
    literal_count = sum(map(len, groups))
    if len(groups) != 515 or literal_count != 1094:
        raise SystemExit(
            f"unexpected roster shape: {len(groups)} groups, {literal_count} literals"
        )

    matches = [
        {"group": group_index, "literal": literal}
        for group_index, group in enumerate(groups, start=1)
        for literal in group
        if extends_parent(PARENT, literal)
    ]
    matched_groups = sorted({item["group"] for item in matches})
    print(
        json.dumps(
            {
                "schema": "q0148-community-literal-crosswalk-v1",
                "resource": str(RESOURCE),
                "resource_git_blob": "d795200a073b49e3c649f0fc005f323d1a6f9bf7",
                "parent": PARENT,
                "group_count": len(groups),
                "literal_count": literal_count,
                "matched_group_count": len(matched_groups),
                "matched_literal_count": len(matches),
                "matches": matches,
                "scope": "exact literal compatibility only; no equivalence canonicalization",
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
