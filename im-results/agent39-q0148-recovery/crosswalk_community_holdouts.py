#!/usr/bin/env python3
"""Crosswalk the q0-148 partial parent against the current community roster.

Run from the repository root:
    python3 im-results/agent39-q0148-recovery/crosswalk_community_holdouts.py

Checks exact literal extension after every permutation of B-F (A, the start
state, remains fixed), with and without global L/R reflection. This is a
syntactic compatibility test, not a proof of the community equivalence relation.
"""
from __future__ import annotations

import itertools
import json
import re
from pathlib import Path

RESOURCE = Path("resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt")
PARENT = "1RB1LC_1RC---_0LA0LD_------_------_------"
STATES = "ABCDEF"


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


def transform_parent(parent: str, permutation: tuple[str, ...], reflect: bool) -> str:
    rows = parent.split("_")
    mapping = {"A": "A", **dict(zip("BCDEF", permutation))}
    transformed = [["---", "---"] for _ in STATES]
    for old_index, old_state in enumerate(STATES):
        new_index = STATES.index(mapping[old_state])
        for symbol in range(2):
            transition = rows[old_index][3 * symbol : 3 * symbol + 3]
            if transition == "---":
                transformed[new_index][symbol] = "---"
                continue
            direction = transition[1]
            if reflect:
                direction = "R" if direction == "L" else "L"
            target = mapping[transition[2]]
            transformed[new_index][symbol] = transition[0] + direction + target
    return "_".join("".join(row) for row in transformed)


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

    patterns = [
        (transform_parent(PARENT, permutation, reflect), permutation, reflect)
        for permutation in itertools.permutations("BCDEF")
        for reflect in (False, True)
    ]
    matches = []
    for group_index, group in enumerate(groups, start=1):
        for literal in group:
            for transformed, permutation, reflect in patterns:
                if extends_parent(transformed, literal):
                    matches.append(
                        {
                            "group": group_index,
                            "literal": literal,
                            "permutation_B_to_F": "".join(permutation),
                            "left_right_reflection": reflect,
                        }
                    )
                    break

    matched_groups = sorted({item["group"] for item in matches})
    print(
        json.dumps(
            {
                "schema": "q0148-community-literal-crosswalk-v2",
                "resource": str(RESOURCE),
                "resource_git_blob": "d795200a073b49e3c649f0fc005f323d1a6f9bf7",
                "parent": PARENT,
                "group_count": len(groups),
                "literal_count": literal_count,
                "state_permutations_fixing_A": 120,
                "left_right_reflection_variants": 2,
                "transformed_parent_patterns": len(patterns),
                "matched_group_count": len(matched_groups),
                "matched_literal_count": len(matches),
                "matches": matches,
                "scope": (
                    "literal compatibility under state permutations fixing A "
                    "and optional global L/R reflection only; no symbol complement "
                    "or other equivalence transformations"
                ),
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
