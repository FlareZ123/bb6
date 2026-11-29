#!/usr/bin/env python3
"""Compose the authenticated D112 parent with the complete accepted Live6 source closure.

Uses the exact previously accepted Live6 assembly, including all four Raw36
shards and the B1 producer bank. The standalone D112 producer must have passed
its full source and axiom gate. No source-only fallback or changed object is
admitted as an accepted dependency.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ROOT = "Raw36D112Cover"
PARENT = "Raw36ParentLive5D112"
REPO_NAME = "FlareZ123/bb6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "d112_same_source", "d112_cover_at", "parent_cover_from_live5_after_d112",
    "parent_cover_from_live5_at_canonical38_floor", "after01_02_14_except1LA_count",
}
NS = "BB6.Agent18Raw36."


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", path], text=True))


def absorb_d112(run_id, archives, work):
    run = api(f"repos/{REPO_NAME}/actions/runs/{run_id}")
    assert run["status"] == "completed" and run["conclusion"] == "success", run_id
    assert run["path"].split("@")[0] == ".github/workflows/shared-lean-source-closure.yml"
    assert run["display_title"] == (
        "Lean closure: im-results/agent18-raw36-d112-far/generated/Raw36D112Cover.lean"
    )
    result = api(f"repos/{REPO_NAME}/actions/runs/{run_id}/artifacts?per_page=100")
    artifacts = [a for a in result["artifacts"]
                 if a["name"] == "compiled-lean-source-closure" and not a["expired"]]
    assert len(artifacts) == 1, (run_id, artifacts)
    artifact = artifacts[0]
    archive = archives / f"d112-{run_id}.zip"
    with archive.open("wb") as stream:
        subprocess.run(["gh", "api", f"repos/{REPO_NAME}/actions/artifacts/{artifact['id']}/zip"],
                       stdout=stream, check=True)
    archive_hash = file_digest(archive)
    assert artifact.get("digest") == "sha256:" + archive_hash, "D112 archive digest mismatch"

    with zipfile.ZipFile(archive) as z:
        manifest = json.loads(z.read("manifest.json"))
        assert manifest["schema_version"] == 1
        assert int(manifest["workflow"]["run_id"]) == run_id
        assert manifest["proof_source_revision"] == run["head_sha"]
        assert manifest["workflow"]["workflow_head_sha"] == run["head_sha"]
        assert {r["module"] for r in manifest["roots"]} == {ROOT}
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        compiler = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        assert manifest["lean_version"] == version
        assert manifest["lean_binary"]["sha256"] == file_digest(compiler)
        entries = {entry["module"]: entry for entry in manifest["modules"]}
        assert len(entries) == manifest["module_count"] == len(manifest["modules"])
        assert ROOT in entries
        verified = {}
        visiting = set()
        imported = 0

        def visit(module):
            nonlocal imported
            if module in verified:
                return verified[module]
            assert re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", module), module
            assert module not in visiting, ("cyclic imports", module)
            visiting.add(module)
            entry = entries[module]
            deps = [{"module": dep, "identity": visit(dep)}
                    for dep in sorted(entry["project_imports"])]
            imports_hash = digest(canonical(deps))
            assert imports_hash == entry["import_closure_sha256"], module
            payload = {key: entry[key] for key in
                       ("module", "source_sha256", "project_imports", "olean_sha256")}
            payload["import_closure_sha256"] = imports_hash
            ident = digest(canonical(payload))
            assert ident == entry["module_identity_sha256"], module
            relative = Path(*module.split("."))
            assert entry["olean_path"] == relative.with_suffix(".olean").as_posix()
            for ext, key in ((".lean", "source_sha256"), (".olean", "olean_sha256")):
                path = relative.with_suffix(ext)
                data = z.read("compiled/" + path.as_posix())
                assert digest(data) == entry[key], (module, ext, "archive digest")
                target = work / path
                if target.exists():
                    assert file_digest(target) == entry[key], (module, ext, "Live6 identity conflict")
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(data)
            verified[module] = ident
            visiting.remove(module)
            imported += 1
            return ident

        root_identity = visit(ROOT)
        assert set(verified) == set(entries), "manifest is not the exact root closure"
    return {"run_id": run_id, "artifact_id": artifact["id"], "archive_sha256": archive_hash,
            "source_revision": run["head_sha"], "root_identity": root_identity,
            "modules": imported}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--d101-run", required=True, type=int)
    ap.add_argument("--d112-run", required=True, type=int)
    ap.add_argument("--inputs", required=True, type=Path)
    ap.add_argument("--work", required=True, type=Path)
    args = ap.parse_args()
    archives, work = args.inputs.resolve(), args.work.resolve()
    archives.mkdir(parents=True, exist_ok=True)

    subprocess.run([sys.executable, str(HERE.parent / "agent18-raw36-d101/compose_live6.py"),
                    "--d101-run", str(args.d101_run), "--inputs", str(archives),
                    "--work", str(work)], check=True)
    d112 = absorb_d112(args.d112_run, archives, work)

    src = HERE / (PARENT + ".lean")
    (work / src.name).write_bytes(src.read_bytes())
    env = dict(os.environ, LEAN_PATH=str(work))
    result = subprocess.run(["lean", "-o", PARENT + ".olean", src.name],
                            cwd=work, env=env, text=True, capture_output=True)
    output = result.stdout + "\n" + result.stderr
    (work / "d112-live5-source.log").write_text(output)
    print(output, flush=True)
    result.check_returncode()
    assert not re.search(r"sorryAx|native_decide", output)
    axioms = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output))
    assert set(axioms) == {NS + name for name in EXPECTED}, axioms
    assert all(set(x.strip() for x in value.split(",") if x.strip()) <= ALLOWED
               for value in axioms.values()), axioms

    receipt = {
        "status": "source-checked Raw36 D112 consumption after accepted Live6",
        "source_revision": subprocess.check_output(["git", "rev-parse", "HEAD"],
                                                   cwd=REPO, text=True).strip(),
        "d112": d112,
        "prior_live6": json.loads((work / "raw36-live6-after-d101.json").read_text()),
        "source_sha256": file_digest(src),
        "root_olean_sha256": file_digest(work / (PARENT + ".olean")),
        "remaining_cover_count": 5,
        "remaining_d1": ["0LA", "0LE", "0RE", "1LE", "1RE"],
        "theorem": NS + "parent_cover_from_live5_after_d112",
        "fixed_floor_theorem": NS + "parent_cover_from_live5_at_canonical38_floor",
        "minimum_weighted_bound": 2600,
        "axioms": axioms,
    }
    (work / "raw36-live5-after-d112.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print("PASS: source-accepted Raw36 live direct premises 6 -> 5", flush=True)


if __name__ == "__main__":
    main()
