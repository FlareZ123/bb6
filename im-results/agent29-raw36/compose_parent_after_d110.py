#!/usr/bin/env python3
"""Source-check the five-live Raw36 parent interface after a complete D110 Cover."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
D101_COMPOSER = REPO / "im-results/agent18-raw36-d101/compose_live6.py"
BRIDGE = HERE / "Raw36ParentLive5AfterD110.lean"
EXPECTED_E0 = {"0LE", "1LB", "0LF", "0RF", "1RF", "1LA", "1LE", "1LF"}
EXPECTED_THEOREMS = {
    "BB6.Agent29Raw36D110Parent.d110_same_source",
    "BB6.Agent29Raw36D110Parent.d110_cover_from_six_nested",
    "BB6.Agent29Raw36D110Parent.parent_cover_from_five_direct_and_six_nested",
    "BB6.Agent29Raw36D110Parent.d110_cover_at",
    "BB6.Agent29Raw36D110Parent.parent_cover_from_five_direct_and_full_d110",
    "BB6.Agent29Raw36D110Parent.direct_live_count",
    "BB6.Agent29Raw36D110Parent.nested_live_count",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def file_sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--d110-work", required=True, type=Path)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--d101-run", type=int, default=46154682785)
    args = parser.parse_args()

    d110_work = args.d110_work.resolve()
    inputs = args.inputs.resolve()
    work = args.work.resolve()
    assert d110_work.is_dir(), d110_work
    assert not work.exists(), work

    d110_receipt_path = d110_work / "raw36-d110-e0le-1lb-0lf-0rf-1rf-1la-1le-1lf-accepted.json"
    d110 = json.loads(d110_receipt_path.read_text(encoding="utf-8"))
    assert d110["B"] == 5000, d110["B"]
    assert d110["remaining_E0_cover_count"] == 0, d110
    assert set(d110["E0_children_closed"]) == EXPECTED_E0, d110["E0_children_closed"]
    assert d110["parent_theorem"] == "BB6.Agent29Raw36D110Live0.parent_cover_from_live0"

    subprocess.run([
        sys.executable, str(D101_COMPOSER),
        "--d101-run", str(args.d101_run),
        "--inputs", str(inputs),
        "--work", str(work),
    ], check=True)

    shutil.copy2(BRIDGE, work / BRIDGE.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(d110_work)]))
    command = ["lean", "-o", "Raw36ParentLive5AfterD110.olean", BRIDGE.name]
    compiled = subprocess.run(command, cwd=work, env=env, text=True, capture_output=True)
    log = compiled.stdout + (("\n" + compiled.stderr) if compiled.stderr else "")
    log_path = work / "raw36-parent-live5-after-d110.log"
    log_path.write_text(log, encoding="utf-8")
    print(log, flush=True)
    if compiled.returncode:
        raise RuntimeError("Raw36 five-live parent bridge failed Lean source compilation")
    assert "sorryAx" not in log and "native_decide" not in log

    observed = dict(re.findall(r"'([^']+)' depends on axioms: \\[([^\\]]*)\\]", log))
    assert set(observed) == EXPECTED_THEOREMS, (set(observed), EXPECTED_THEOREMS, log)
    profiles = {}
    for theorem, raw in observed.items():
        axioms = sorted(x.strip() for x in raw.split(",") if x.strip())
        assert set(axioms) <= ALLOWED_AXIOMS, (theorem, axioms)
        profiles[theorem] = axioms

    parent_receipt_path = work / "raw36-live6-after-d101.json"
    assert parent_receipt_path.is_file()
    parent_receipt = json.loads(parent_receipt_path.read_text(encoding="utf-8"))
    assert parent_receipt["remaining_cover_count"] == 6
    assert parent_receipt["theorem"] == "BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14"

    source = work / BRIDGE.name
    olean = work / "Raw36ParentLive5AfterD110.olean"
    receipt = {
        "status": "source-checked conditional Raw36 parent interface after complete D110 Cover",
        "source_revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True
        ).strip(),
        "d110_workflow_run_id": os.environ.get("GITHUB_RUN_ID"),
        "d110_parent": "1RB---_1RC---_0RD---_0LD0RE_------_------",
        "d110_weighted_bound": 5000,
        "d110_theorem": d110["parent_theorem"],
        "d110_children_closed": sorted(d110["E0_children_closed"]),
        "raw36_parent": "1RB---_1RC---_0RD---_0LD---_------_------",
        "raw36_parent_theorem": "BB6.Agent29Raw36D110Parent.parent_cover_from_five_direct_and_full_d110",
        "remaining_direct_d1_moves": ["0LA", "1LA", "0LE", "1LE", "1RE"],
        "remaining_direct_d1_cover_count": 5,
        "conditional": True,
        "d101_producer_run_id": args.d101_run,
        "d101_live6_consumer": parent_receipt,
        "source_sha256": file_sha(source),
        "olean_sha256": file_sha(olean),
        "axioms": profiles,
        "scope_warning": "This is a five-premise conditional Raw36 interface, not a complete Raw36 Cover or a Canonical38 decrement.",
    }
    (work / "raw36-parent-live5-after-d110.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(
        "PASS: D110 full parent Cover consumed; Raw36 conditional direct D1 premises reduced 6 -> 5",
        flush=True,
    )


if __name__ == "__main__":
    main()
