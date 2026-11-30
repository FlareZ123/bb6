#!/usr/bin/env python3
"""Source-check the five-live Raw36 parent interface after a complete D122 Cover."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LIVE6_COMPOSER = REPO / "im-results/agent18-raw36-d101/compose_live6.py"
BRIDGE = HERE / "Raw36ParentLive5AfterD122.lean"
D122_ROOT = "Raw36D122SemanticCover"
D122_THEOREM = "BB6.Agent7Raw36D122.cover"
D122_TABLE = "1RB---_1RC---_0RD---_0LD1RE_------_------"
RAW36_TABLE = "1RB---_1RC---_0RD---_0LD---_------_------"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = {
    "BB6.Agent29Raw36D122Parent.d122_same_source",
    "BB6.Agent29Raw36D122Parent.d122_cover_at",
    "BB6.Agent29Raw36D122Parent.parent_cover_from_five_direct_and_full_d122",
    "BB6.Agent29Raw36D122Parent.parent_cover_from_four_direct_and_full_d110",
    "BB6.Agent29Raw36D122Parent.combined_live_count",
    "BB6.Agent29Raw36D122Parent.direct_live_count",
}

def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def file_sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def gh_json(endpoint: str):
    raw = subprocess.check_output(["gh", "api", endpoint], text=True)
    return json.loads(raw)

def successful_run(run_id: int):
    run = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}")
    assert run["conclusion"] == "success", (run_id, run.get("status"), run.get("conclusion"))
    assert run["path"] == ".github/workflows/agent7-raw36-direct-proof.yml", (run_id, run["path"])
    return run

def artifact_for_run(run_id: int, name: str):
    data = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts?per_page=100")
    rows = [a for a in data["artifacts"] if a["name"] == name and not a["expired"]]
    assert len(rows) == 1, (run_id, name, [(a["id"], a["name"], a["expired"]) for a in rows])
    art = rows[0]
    assert int(art["workflow_run"]["id"]) == run_id
    assert art["digest"].startswith("sha256:")
    return art

def module_path(module: str, ext: str) -> str:
    return str(PurePosixPath(*module.split(".")).with_suffix(ext))

def absorb_d122(run_id: int, prepare_run_id: int, inputs: Path, work: Path):
    prep = successful_run(prepare_run_id)
    successful_run(run_id)
    art = artifact_for_run(run_id, "raw36-recent-22-checked-all")
    archive = inputs / "raw36-recent-22-checked-all.zip"
    with archive.open("wb") as stream:
        subprocess.run(
            ["gh", "api", f"repos/FlareZ123/bb6/actions/artifacts/{art['id']}/zip"],
            stdout=stream, check=True
        )
    actual_digest = file_sha(archive)
    expected_digest = art["digest"].removeprefix("sha256:")
    assert actual_digest == expected_digest, (actual_digest, expected_digest)

    with zipfile.ZipFile(archive) as z:
        doc = json.loads(z.read("manifest.json"))
        assert doc["schema_version"] == 1
        assert doc["artifact_name"] == "raw36-recent-22-checked-all"
        assert int(doc["workflow"]["run_id"]) == run_id
        assert doc["proof_source_revision"] == prep["head_sha"]
        assert doc["claim"]["theorem"] == D122_THEOREM
        assert int(doc["claim"]["weighted_bound"]) == 42175
        assert doc["claim"]["parent_table"] == D122_TABLE
        assert not doc["claim"].get("conditional", False)
        assert "4.36.0-rc2" in doc["lean_version"]
        entries = {row["module"]: row for row in doc["modules"]}
        assert len(entries) == doc["module_count"]
        assert D122_ROOT in entries
        assert any(row["module"] == D122_ROOT for row in doc["roots"])

        for name, row in entries.items():
            for ext, key in ((".lean", "source_sha256"), (".olean", "olean_sha256")):
                rel = module_path(name, ext)
                data = z.read(rel)
                assert sha_bytes(data) == row[key], (name, ext, "archive hash")
                dst = work / rel
                if dst.exists():
                    assert file_sha(dst) == row[key], (
                        "incompatible same-name imported module", name, ext,
                        file_sha(dst), row[key]
                    )
                else:
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(data)

        for name, row in entries.items():
            for dep in row.get("project_imports", []):
                assert dep in entries or (work / module_path(dep, ".olean")).is_file(), (name, dep)

        audit = work / "D122ImportedAudit.lean"
        audit.write_text(f"import {D122_ROOT}\n#print axioms {D122_THEOREM}\n", encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=str(work))
        result = subprocess.run(["lean", audit.name], cwd=work, env=env,
                                text=True, capture_output=True)
        log = result.stdout + ("\n" + result.stderr if result.stderr else "")
        if result.returncode:
            raise RuntimeError("D122 imported theorem audit failed:\n" + log)
        assert "sorryAx" not in log and "native_decide" not in log
        observed = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
        assert D122_THEOREM in observed, log
        axioms = sorted(x.strip() for x in observed[D122_THEOREM].split(",") if x.strip())
        assert set(axioms) <= ALLOWED_AXIOMS, (D122_THEOREM, axioms)
        (work / "d122-imported-audit.log").write_text(log, encoding="utf-8")

    return {
        "run_id": run_id,
        "prepare_run_id": prepare_run_id,
        "artifact_id": art["id"],
        "artifact_name": art["name"],
        "archive_sha256": actual_digest,
        "proof_source_revision": doc["proof_source_revision"],
        "root": D122_ROOT,
        "root_identity": entries[D122_ROOT]["module_identity_sha256"],
        "weighted_bound": 42175,
        "theorem": D122_THEOREM,
        "parent_table": D122_TABLE,
        "axioms": axioms,
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--d122-run", required=True, type=int)
    parser.add_argument("--prepare-run", required=True, type=int)
    parser.add_argument("--d101-run", type=int, default=46154682785)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()

    inputs = args.inputs.resolve()
    work = args.work.resolve()
    inputs.mkdir(parents=True, exist_ok=True)
    assert not work.exists(), work

    subprocess.run([
        sys.executable, str(LIVE6_COMPOSER),
        "--d101-run", str(args.d101_run),
        "--inputs", str(inputs / "live6-archives"),
        "--work", str(work),
    ], check=True)

    d122 = absorb_d122(args.d122_run, args.prepare_run, inputs, work)

    target = work / BRIDGE.name
    target.write_bytes(BRIDGE.read_bytes())
    env = dict(os.environ, LEAN_PATH=str(work))
    compiled = subprocess.run(["lean", "-o", target.stem + ".olean", target.name],
                              cwd=work, env=env, text=True, capture_output=True)
    log = compiled.stdout + ("\n" + compiled.stderr if compiled.stderr else "")
    (work / "raw36-parent-live5-after-d122.log").write_text(log, encoding="utf-8")
    print(log, flush=True)
    if compiled.returncode:
        raise RuntimeError("Raw36 five-live D122 parent bridge failed Lean source compilation")
    assert "sorryAx" not in log and "native_decide" not in log
    observed = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
    assert set(observed) == EXPECTED_THEOREMS, (set(observed), EXPECTED_THEOREMS, log)
    profiles = {}
    for theorem, raw in observed.items():
        axioms = sorted(x.strip() for x in raw.split(",") if x.strip())
        assert set(axioms) <= ALLOWED_AXIOMS, (theorem, axioms)
        profiles[theorem] = axioms

    prior_path = work / "raw36-live6-after-d101.json"
    assert prior_path.is_file()
    prior = json.loads(prior_path.read_text(encoding="utf-8"))
    assert prior["remaining_cover_count"] == 6
    assert prior["theorem"] == "BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14"

    receipt = {
        "status": "source-checked conditional Raw36 parent interface after complete D122 Cover",
        "source_revision": subprocess.check_output(["git", "rev-parse", "HEAD"],
                                                   cwd=REPO, text=True).strip(),
        "bridge_source_revision": os.environ.get("BRIDGE_SOURCE_REVISION"),
        "d122": d122,
        "raw36_parent": RAW36_TABLE,
        "raw36_parent_theorem": "BB6.Agent29Raw36D122Parent.parent_cover_from_five_direct_and_full_d122",
        "remaining_direct_d1_moves": ["0LA", "1LA", "0LE", "0RE", "1LE"],
        "remaining_direct_d1_cover_count": 5,
        "combined_interface_theorem": "BB6.Agent29Raw36D122Parent.parent_cover_from_four_direct_and_full_d110",
        "combined_interface_remaining_direct_d1_moves": ["0LA", "1LA", "0LE", "1LE"],
        "combined_interface_remaining_direct_d1_cover_count": 4,
        "combined_interface_additional_cover_assumption": "D1=0RE (D110) parent Cover at the same weighted bound",
        "combined_interface_conditional": True,
        "conditional": True,
        "d101_producer_run_id": args.d101_run,
        "d101_live6_consumer": prior,
        "source_sha256": file_sha(target),
        "olean_sha256": file_sha(work / (target.stem + ".olean")),
        "axioms": profiles,
        "scope_warning": "The D122-only interface has five direct D1 premises. The combined interface has four direct D1 premises plus an explicit D1=0RE (D110) parent Cover premise; it is not a complete Raw36 Cover or a Canonical37 decrement.",
    }
    (work / "raw36-parent-live5-after-d122.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("PASS: accepted D122 full parent Cover consumed; Raw36 direct premises 6 -> 5",
          flush=True)

if __name__ == "__main__":
    main()
