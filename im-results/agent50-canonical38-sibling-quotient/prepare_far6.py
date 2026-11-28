#!/usr/bin/env python3
"""Build the exact 61-entry Canonical38 root-sibling FAR6 input bank."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CANONICAL = ROOT / "im-results/agent13-roster-convergence/canonical-124.json"
SWEEP = ROOT / "im-results/agent47-rooted-tnf/root-sibling-first-hole-sweep.json"
SELECTED = {0, 2, 4, 6, 8, 9, 10}
EXPECTED_PARENTS = ["0LA", "1LA", "0LB", "1LB", "0LC", "0RC", "1LC"]


def state_index(move: str) -> int:
    return ord(move[2]) - ord("A")


def table_code(table: list[str | None]) -> str:
    assert len(table) == 12
    groups = []
    for state in range(6):
        left = table[2 * state] or "---"
        right = table[2 * state + 1] or "---"
        assert len(left) == 3 and len(right) == 3
        groups.append(left + right)
    return "_".join(groups)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)

    canonical = json.loads(CANONICAL.read_text())
    sweep = json.loads(SWEEP.read_text())
    entries = {e["raw_residual_index"]: e for e in canonical["entries"]}
    parents = [p for p in sweep["parents"] if p["rawResidualIndex"] in SELECTED]
    parents.sort(key=lambda p: p["rawResidualIndex"])
    assert len(parents) == 7
    assert [p["parentMove"] for p in parents] == EXPECTED_PARENTS

    rows = []
    for parent in parents:
        idx = parent["rawResidualIndex"]
        base = entries[idx]["table"]
        assert base[0] == "1RB" and base[2] == parent["parentMove"]
        slot_name = parent["firstHoleSlot"]
        slot = 2 * (ord(slot_name[0]) - ord("A")) + int(slot_name[1])
        assert base[slot] is None
        cut = max(2, state_index(parent["parentMove"]) + 1)
        for child in parent["openMoves"]:
            if state_index(child) > cut:
                continue
            table = list(base)
            table[slot] = child
            code = table_code(table)
            rows.append({
                "id": len(rows),
                "raw_residual_index": idx,
                "parent_move": parent["parentMove"],
                "first_hole_slot": slot_name,
                "introduced_state_cut": cut,
                "child_move": child,
                "table": code,
                "farbank_table": code.replace("_", ""),
            })

    assert len(rows) == 61, f"expected 61 canonical open children, got {len(rows)}"
    assert len({r["table"] for r in rows}) == 61, "duplicate canonical child tables"
    assert len({r["farbank_table"] for r in rows}) == 61

    open_path = out / "canonical-open.txt"
    open_path.write_text("".join(r["table"] + "\n" for r in rows))
    input_path = out / "farbank.in"
    input_path.write_text("".join(f'{r["id"]} {r["farbank_table"]}\n' for r in rows))
    manifest = {
        "status": "candidate-search-input",
        "canonical_parent_indices": sorted(SELECTED),
        "parent_count": len(parents),
        "raw_open_children": sum(len(p["openMoves"]) for p in parents),
        "canonical_open_children": len(rows),
        "rows": rows,
        "canonical_open_sha256": hashlib.sha256(open_path.read_bytes()).hexdigest(),
        "farbank_input_sha256": hashlib.sha256(input_path.read_bytes()).hexdigest(),
    }
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: manifest[k] for k in (
        "status", "parent_count", "raw_open_children", "canonical_open_children",
        "canonical_open_sha256", "farbank_input_sha256"
    )}, indent=2))


if __name__ == "__main__":
    main()
