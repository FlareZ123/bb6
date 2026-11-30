#!/usr/bin/env python3
"""Build the source-checked three-live Raw36 interface from D112 and D122."""
import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
D112_COMPOSER = REPO / "im-results/agent18-raw36-d112-far/compose_live5.py"
D122_BRIDGE = HERE / "Raw36ParentLive5AfterD122.lean"
THREE_LIVE_BRIDGE = HERE / "Raw36ParentLive3AfterD112D122.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
D122_EXPECTED = {
    "BB6.Agent29Raw36D122Parent.d122_same_source",
    "BB6.Agent29Raw36D122Parent.d122_cover_at",
    "BB6.Agent29Raw36D122Parent.parent_cover_from_five_direct_and_full_d122",
    "BB6.Agent29Raw36D122Parent.parent_cover_from_four_direct_and_full_d110",
    "BB6.Agent29Raw36D122Parent.combined_live_count",
    "BB6.Agent29Raw36D122Parent.direct_live_count",
}
THREE_LIVE_EXPECTED = {
    "BB6.Agent29Raw36D112D122.d110_cover_at_global_floor",
    "BB6.Agent29Raw36D112D122.parent_cover_from_three_direct_and_full_d110_d122",
    "BB6.Agent29Raw36D112D122.direct_live_count",
}
D122_TABLE = "1RB---_1RC---_0RD---_0LD1RE_------_------"
RAW36_TABLE = "1RB---_1RC---_0RD---_0LD---_------_------"

from compose_parent_after_d122 import absorb_d122

def parse_axioms(log: str, expected: set[str], label: str):
    assert "sorryAx" not in log and "native_decide" not in log, label
    observed = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
    for theorem in re.findall(r"'([^']+)' does not depend on any axioms", log):
        observed[theorem] = ""
    assert set(observed) == expected, (label, set(observed), expected, log)
    profiles = {}
    for theorem, raw in observed.items():
        axioms = sorted(x.strip() for x in raw.split(",") if x.strip())
        assert set(axioms) <= ALLOWED_AXIOMS, (theorem, axioms)
        profiles[theorem] = axioms
    return profiles

def compile_module(work: Path, source: Path, env: dict, log_path: str):
    target = work / source.name
    target.write_bytes(source.read_bytes())
    result = subprocess.run(["lean", "-o", target.stem + ".olean", target.name],
                            cwd=work, env=env, text=True, capture_output=True)
    log = result.stdout + ("\n" + result.stderr if result.stderr else "")
    (work / log_path).write_text(log, encoding="utf-8")
    print(log, flush=True)
    if result.returncode:
        raise RuntimeError(f"Lean source compilation failed for {source.name}")
    return log, target, work / (target.stem + ".olean")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--d101-run", required=True, type=int)
    parser.add_argument("--d112-run", required=True, type=int)
    parser.add_argument("--d122-run", required=True, type=int)
    parser.add_argument("--prepare-run", required=True, type=int)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()

    inputs = args.inputs.resolve()
    work = args.work.resolve()
    inputs.mkdir(parents=True, exist_ok=True)
    assert not work.exists(), work

    # First construct the accepted D112 live-five root over the exact Live6 closure.
    subprocess.run([
        sys.executable, str(D112_COMPOSER),
        "--d101-run", str(args.d101_run),
        "--d112-run", str(args.d112_run),
        "--inputs", str(inputs / "d112-and-live6"),
        "--work", str(work),
    ], check=True)

    d112_receipt_path = work / "raw36-live5-after-d112.json"
    assert d112_receipt_path.is_file()
    d112_receipt = json.loads(d112_receipt_path.read_text(encoding="utf-8"))
    assert d112_receipt["remaining_cover_count"] == 5
    assert d112_receipt["remaining_d1"] == ["0LA", "0LE", "0RE", "1LE", "1RE"]
    assert d112_receipt["minimum_weighted_bound"] == 2600
    assert d112_receipt["fixed_floor_theorem"] == "BB6.Agent18Raw36.parent_cover_from_live5_at_canonical38_floor"
    for theorem, raw in d112_receipt["axioms"].items():
        axioms = {x.strip() for x in raw.split(",") if x.strip()}
        assert axioms <= ALLOWED_AXIOMS, (theorem, axioms)

    # The D112 archive has been fully absorbed into work; free its ZIP before D122.
    for archive in inputs.rglob("*.zip"):
        archive.unlink()

    # Authenticate and merge the exact D122 source/olean closure into that same environment.
    d122 = absorb_d122(args.d122_run, args.prepare_run, inputs, work)
    for archive in inputs.rglob("*.zip"):
        archive.unlink()

    env = dict(os.environ, LEAN_PATH=str(work))
    d122_log, d122_source, d122_olean = compile_module(
        work, D122_BRIDGE, env, "raw36-parent-live5-after-d122.log"
    )
    d122_axioms = parse_axioms(d122_log, D122_EXPECTED, "D122-to-five-live bridge axiom audit")

    three_log, three_source, three_olean = compile_module(
        work, THREE_LIVE_BRIDGE, env, "raw36-parent-live3-after-d112-d122.log"
    )
    three_axioms = parse_axioms(three_log, THREE_LIVE_EXPECTED, "three-live bridge axiom audit")

    receipt = {
        "status": "source-checked conditional Raw36 three-live interface at Canonical37 floor",
        "source_revision": subprocess.check_output(["git", "rev-parse", "HEAD"],
                                                   cwd=REPO, text=True).strip(),
        "bridge_source_revision": os.environ.get("BRIDGE_SOURCE_REVISION"),
        "d101_producer_run_id": args.d101_run,
        "d112_live5": d112_receipt,
        "d122": d122,
        "raw36_parent_table": RAW36_TABLE,
        "weighted_bound": 6766859,
        "d110_parent_cover_required_at_bound": 5000,
        "remaining_direct_d1_moves": ["0LA", "0LE", "1LE"],
        "remaining_direct_d1_cover_count": 3,
        "additional_parent_cover_assumption": "D1=0RE (D110) full parent Cover at weighted bound 5,000",
        "theorem": "BB6.Agent29Raw36D112D122.parent_cover_from_three_direct_and_full_d110_d122",
        "conditional": True,
        "d122_bridge_axioms": d122_axioms,
        "three_live_axioms": three_axioms,
        "source_sha256": file_sha(three_source),
        "olean_sha256": file_sha(three_olean),
        "d122_bridge_source_sha256": file_sha(d122_source),
        "d122_bridge_olean_sha256": file_sha(d122_olean),
        "scope_warning": "This is a three-direct-premise Raw36 interface conditional on the full D110 parent Cover at B=5,000. It is not a complete Raw36 Cover or a Canonical37 decrement.",
    }
    (work / "raw36-parent-live3-after-d112-d122.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("PASS: D112 and D122 consumed; Raw36 direct premises 6 -> 3, with D110 explicitly required",
          flush=True)

def file_sha(path: Path) -> str:
    import hashlib
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

if __name__ == "__main__":
    main()
