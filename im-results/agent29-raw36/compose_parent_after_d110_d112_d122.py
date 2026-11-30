#!/usr/bin/env python3
"""Compose the D110 Cover with the accepted D112+D122 three-live interface."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BRIDGE = HERE / "Raw36ParentLive3AfterD110D112D122.lean"
D112_D122_ARTIFACT = "raw36-parent-live3-after-d112-d122"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = {
    "BB6.Agent29Raw36D110D112D122.d110_cover_at_5000",
    "BB6.Agent29Raw36D110D112D122.parent_cover_from_three_direct",
    "BB6.Agent29Raw36D110D112D122.direct_live_count",
}
EXPECTED_D110_CHILDREN = {"0LE", "1LB", "0LF", "0RF", "1RF", "1LA", "1LE", "1LF"}
EXPECTED_THREE_LIVE = ["0LA", "0LE", "1LE"]


def file_sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def gh_json(endpoint: str):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def successful_run(run_id: int, workflow_path: str):
    run = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}")
    assert run["conclusion"] == "success", (run_id, run.get("status"), run.get("conclusion"))
    assert run["path"] == workflow_path, (run_id, run["path"], workflow_path)
    return run


def current_run(run_id: int, workflow_path: str):
    run = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}")
    assert run["id"] == run_id
    assert run["status"] == "in_progress", (run_id, run.get("status"), run.get("conclusion"))
    assert run["path"] == workflow_path, (run_id, run["path"], workflow_path)
    return run


def artifact_for_run(run_id: int, name: str):
    data = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts?per_page=100")
    rows = [a for a in data["artifacts"] if a["name"] == name and not a["expired"]]
    assert len(rows) == 1, (run_id, name, [(a["id"], a["name"], a["expired"]) for a in rows])
    art = rows[0]
    assert int(art["workflow_run"]["id"]) == run_id
    assert art["digest"].startswith("sha256:")
    return art


def download_artifact(run_id: int, name: str, inputs: Path) -> tuple[Path, dict]:
    art = artifact_for_run(run_id, name)
    archive = inputs / f"{name}.zip"
    with archive.open("wb") as stream:
        subprocess.run(
            ["gh", "api", f"repos/FlareZ123/bb6/actions/artifacts/{art['id']}/zip"],
            stdout=stream, check=True
        )
    actual = file_sha(archive)
    expected = art["digest"].removeprefix("sha256:")
    assert actual == expected, (name, actual, expected)
    return archive, art


def extract_checked_modules(archive: Path, dest: Path):
    dest.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive) as z:
        for info in z.infolist():
            if info.is_dir():
                continue
            rel = PurePosixPath(info.filename)
            assert not rel.is_absolute() and ".." not in rel.parts, info.filename
            if rel.suffix not in {".lean", ".olean", ".json"}:
                continue
            target = dest.joinpath(*rel.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            data = z.read(info)
            if target.exists():
                assert target.read_bytes() == data, ("duplicate archive member", info.filename)
            else:
                target.write_bytes(data)


def merge_modules(roots: list[Path], dest: Path):
    dest.mkdir(parents=True, exist_ok=True)
    manifest = {}
    for root in roots:
        for source in sorted(root.rglob("*")):
            if not source.is_file() or source.suffix not in {".lean", ".olean"}:
                continue
            rel = source.relative_to(root)
            target = dest / rel
            digest = file_sha(source)
            if target.exists():
                old = file_sha(target)
                assert old == digest, ("conflicting imported module", str(rel), old, digest)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(source.read_bytes())
            manifest[str(rel)] = digest
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--d110-run", required=True, type=int)
    parser.add_argument("--d112-d122-run", required=True, type=int)
    parser.add_argument("--d110-work", required=True, type=Path)
    parser.add_argument("--d110-parent-work", required=True, type=Path)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()

    d110_work = args.d110_work.resolve()
    d110_parent_work = args.d110_parent_work.resolve()
    inputs = args.inputs.resolve()
    work = args.work.resolve()
    assert d110_work.is_dir() and d110_parent_work.is_dir()
    assert not work.exists(), work
    inputs.mkdir(parents=True, exist_ok=True)

    d110_run = current_run(
        args.d110_run, ".github/workflows/agent29-raw36-d110-two-children-source.yml"
    )
    d112_run = successful_run(
        args.d112_d122_run, ".github/workflows/agent29-raw36-d112-d122-three-live.yml"
    )
    checkout_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
    assert d110_run["head_sha"] == checkout_sha, (d110_run["head_sha"], checkout_sha)

    d110_child_receipt_path = d110_work / "raw36-d110-e0le-1lb-0lf-0rf-1rf-1la-1le-1lf-accepted.json"
    d110_parent_receipt_path = d110_parent_work / "raw36-parent-live5-after-d110.json"
    assert d110_child_receipt_path.is_file(), d110_child_receipt_path
    assert d110_parent_receipt_path.is_file(), d110_parent_receipt_path
    d110 = json.loads(d110_child_receipt_path.read_text(encoding="utf-8"))
    d110_parent = json.loads(d110_parent_receipt_path.read_text(encoding="utf-8"))
    assert d110["B"] == 5000 and d110["remaining_E0_cover_count"] == 0, d110
    assert set(d110["E0_children_closed"]) == EXPECTED_D110_CHILDREN, d110["E0_children_closed"]
    assert d110["parent_theorem"] == "BB6.Agent29Raw36D110Live0.parent_cover_from_live0"
    assert d110_parent["source_revision"] == d110_run["head_sha"]
    assert d110_parent["d110_weighted_bound"] == 5000
    assert d110_parent["remaining_direct_d1_cover_count"] == 5
    assert d110_parent["raw36_parent_theorem"] == (
        "BB6.Agent29Raw36D110Parent.parent_cover_from_five_direct_and_full_d110"
    )
    d110_bridge_source = d110_parent_work / "Raw36ParentLive5AfterD110.lean"
    d110_bridge_olean = d110_parent_work / "Raw36ParentLive5AfterD110.olean"
    assert file_sha(d110_bridge_source) == d110_parent["source_sha256"]
    assert file_sha(d110_bridge_olean) == d110_parent["olean_sha256"]

    d112_archive, d112_art = download_artifact(
        args.d112_d122_run, D112_D122_ARTIFACT, inputs
    )
    d112_root = work / "d112-d122"
    extract_checked_modules(d112_archive, d112_root)
    d112_receipt_path = d112_root / "raw36-parent-live3-after-d112-d122.json"
    assert d112_receipt_path.is_file(), d112_receipt_path
    d112 = json.loads(d112_receipt_path.read_text(encoding="utf-8"))
    assert d112["bridge_source_revision"] == d112_run["head_sha"]
    assert d112["status"] == "source-checked conditional Raw36 three-live interface at Canonical37 floor"
    assert d112["conditional"] is True
    assert d112["weighted_bound"] == 6766859
    assert d112["d110_parent_cover_required_at_bound"] == 5000
    assert d112["remaining_direct_d1_moves"] == EXPECTED_THREE_LIVE
    assert d112["remaining_direct_d1_cover_count"] == 3
    assert d112["theorem"] == (
        "BB6.Agent29Raw36D112D122.parent_cover_from_three_direct_and_full_d110_d122"
    )
    d112_bridge_source = d112_root / "Raw36ParentLive3AfterD112D122.lean"
    d112_bridge_olean = d112_root / "Raw36ParentLive3AfterD112D122.olean"
    assert file_sha(d112_bridge_source) == d112["source_sha256"]
    assert file_sha(d112_bridge_olean) == d112["olean_sha256"]

    modules = work / "modules"
    module_manifest = merge_modules([d110_work, d110_parent_work, d112_root], modules)
    final_source = modules / BRIDGE.name
    final_source.write_bytes(BRIDGE.read_bytes())
    env = dict(os.environ, LEAN_PATH=str(modules))
    compiled = subprocess.run(
        ["lean", "-o", "Raw36ParentLive3AfterD110D112D122.olean", final_source.name],
        cwd=modules, env=env, text=True, capture_output=True
    )
    log = compiled.stdout + (("\n" + compiled.stderr) if compiled.stderr else "")
    (work / "raw36-parent-live3-after-d110-d112-d122.log").write_text(log, encoding="utf-8")
    print(log, flush=True)
    if compiled.returncode:
        raise RuntimeError("final D110+D112+D122 Raw36 source compilation failed")
    assert "sorryAx" not in log and "native_decide" not in log
    observed = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
    for theorem in re.findall(r"'([^']+)' does not depend on any axioms", log):
        observed[theorem] = ""
    assert set(observed) == EXPECTED_THEOREMS, (set(observed), EXPECTED_THEOREMS, log)
    profiles = {}
    for theorem, raw in observed.items():
        axioms = sorted(x.strip() for x in raw.split(",") if x.strip())
        assert set(axioms) <= ALLOWED_AXIOMS, (theorem, axioms)
        profiles[theorem] = axioms

    final_olean = modules / "Raw36ParentLive3AfterD110D112D122.olean"
    receipt = {
        "status": "source-checked conditional Raw36 three-live interface after D110, D112 and D122",
        "source_revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
        "d110_run_id": args.d110_run,
        "d110_run_head_sha": d110_run["head_sha"],
        "d110_parent_receipt": d110_parent,
        "d112_d122_run_id": args.d112_d122_run,
        "d112_d122_run_head_sha": d112_run["head_sha"],
        "d112_d122_artifact_id": d112_art["id"],
        "d112_d122_artifact_digest": d112_art["digest"],
        "d112_d122_receipt": d112,
        "raw36_parent_table": "1RB---_1RC---_0RD---_0LD---_------_------",
        "weighted_bound": 6766859,
        "remaining_direct_d1_moves": EXPECTED_THREE_LIVE,
        "remaining_direct_d1_cover_count": 3,
        "theorem": "BB6.Agent29Raw36D110D112D122.parent_cover_from_three_direct",
        "conditional": True,
        "source_sha256": file_sha(final_source),
        "olean_sha256": file_sha(final_olean),
        "module_manifest": module_manifest,
        "axioms": profiles,
        "scope_warning": "Three direct Raw36 D1 Covers remain: 0LA, 0LE and 1LE. This is not a complete Raw36 Cover or a Canonical37 decrement.",
    }
    (work / "raw36-parent-live3-after-d110-d112-d122.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("PASS: D110 Cover consumed into D112+D122 interface; exactly three direct D1 Covers remain", flush=True)


if __name__ == "__main__":
    main()
