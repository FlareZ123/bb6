#!/usr/bin/env python3
"""Reuse independently source-accepted D104 child/bank/region closures.

The source inventory is fixed by the existing D104 generated-source artifact.
Every reused run must be a successful exact child, generated-bank, or generated
region audit from the shared manual workflow. Download one archive at a time
and keep only one copy of each object. The ordinary closure compiler still
validates every reused dependency identity against the actual source graph and
freshly compiles the requested root.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import tempfile
import zipfile

REPO = "FlareZ123/bb6"
WORKFLOW = ".github/workflows/shared-lean-source-closure.yml"
SOURCE_PREFIX = "im-results/agent18-raw36-d104/generated/"
CHILDREN = {f"Raw36D104Kid{i:02d}" for i in
            (1, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23)}
PARENT = "Raw36D104Cover"
BANK_ROOT = re.compile(r"Raw36D104(?:Inherited|Extra)[0-9]{3}(?:M[0-9]{4})?")
REGION_ROOT = re.compile(
    r"Raw36D104Kid(?:01|04|05|07|10|11|12|13|14|16|17|20|21|22|23)(?:S[0-9]{2})+"
)
ARTIFACT = "compiled-lean-source-closure"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-ids", required=True)
    parser.add_argument("--target", required=True, type=pathlib.Path)
    parser.add_argument("--base", required=True, type=pathlib.Path)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    args = parser.parse_args()
    target = args.target.stem
    require(target in CHILDREN | {PARENT} or BANK_ROOT.fullmatch(target)
            or REGION_ROOT.fullmatch(target), f"unexpected D104 target {target}")
    ids = args.run_ids.split(",")
    require(all(re.fullmatch(r"[1-9][0-9]*", x) for x in ids), "invalid run ID list")
    require(len(set(ids)) == len(ids) <= 1000, "duplicate/excess run IDs")
    generated = args.target.parent
    inventory_hash = digest(generated / "SHA256SUMS")
    allowed_inventories = {inventory_hash}
    original = generated / "SHA256SUMS.original"
    if original.exists():
        receipt = json.loads((generated / "split-bank-receipt.json").read_text())
        require(receipt["original_inventory_sha256"] == digest(original),
                "derived inventory has inconsistent original receipt")
        allowed_inventories.add(digest(original))
    out = args.out.resolve()
    compiled = out / "compiled"
    compiled.mkdir(parents=True, exist_ok=True)
    require(not (out / "manifest.json").exists(), "refusing stale output manifest")
    observed_children = set()
    observed_banks = set()
    observed_regions = set()
    pins = []
    merge_tool = pathlib.Path(__file__).resolve().parents[2] / "tools/merge_lean_closure_manifests.py"
    with tempfile.TemporaryDirectory(prefix="d104-inputs-", dir=out.parent) as tmp:
        scratch = pathlib.Path(tmp)
        base_dir = scratch / "base"
        base_dir.mkdir()
        shutil.copy2(args.base / "manifest.json", base_dir / "manifest.json")
        (base_dir / "compiled").symlink_to((args.base / "compiled").resolve(), target_is_directory=True)
        for run_id in ids:
            run = api(f"repos/{REPO}/actions/runs/{run_id}")
            require(run["status"] == "completed" and run["conclusion"] == "success",
                    f"run {run_id} has not passed the source gate")
            require(run["path"].split("@")[0] == WORKFLOW, f"wrong workflow {run_id}")
            title = run["display_title"]
            require(title.startswith("Lean closure: " + SOURCE_PREFIX)
                    and title.endswith(".lean"), f"wrong source target {run_id}: {title}")
            root = title.removeprefix("Lean closure: " + SOURCE_PREFIX).removesuffix(".lean")
            require(root != target, f"target root {root} cannot be its own dependency")
            if root in CHILDREN:
                require(root not in observed_children, f"duplicate child root {root}")
                observed_children.add(root)
            elif BANK_ROOT.fullmatch(root):
                require(root not in observed_banks, f"duplicate bank root {root}")
                observed_banks.add(root)
            elif REGION_ROOT.fullmatch(root):
                require(root not in observed_regions, f"duplicate region root {root}")
                observed_regions.add(root)
            else:
                raise ValueError(f"wrong D104 dependency root {root}")
            artifacts = api(f"repos/{REPO}/actions/runs/{run_id}/artifacts?per_page=100")["artifacts"]
            candidates = [a for a in artifacts if a["name"] == ARTIFACT and not a["expired"]]
            require(len(candidates) == 1, f"expected one live accepted closure for {run_id}")
            artifact = candidates[0]
            archive = scratch / "download.zip"
            with archive.open("wb") as stream:
                subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"],
                               stdout=stream, check=True)
            archive_hash = digest(archive)
            require(artifact.get("digest") == "sha256:" + archive_hash,
                    f"artifact digest mismatch {artifact['id']}")
            with zipfile.ZipFile(archive) as z:
                raw_manifest = z.read("manifest.json")
                manifest = json.loads(raw_manifest)
                require(manifest.get("schema_version") == 1, "unknown manifest schema")
                require(str(manifest["workflow"]["run_id"]) == run_id, "manifest run mismatch")
                require(manifest["workflow"]["workflow_head_sha"] == run["head_sha"]
                        and manifest["proof_source_revision"] == run["head_sha"],
                        "manifest source revision mismatch")
                require({r["module"] for r in manifest["roots"]} == {root}, "manifest root mismatch")
                require(any(p["path"].endswith(SOURCE_PREFIX + "SHA256SUMS")
                            and p["sha256"] in allowed_inventories
                            for p in manifest.get("provenance_inputs", [])),
                        f"{root}: generated source inventory differs")
                entries = {e["module"]: e for e in manifest["modules"]}
                require(len(entries) == manifest["module_count"] == len(manifest["modules"]),
                        "invalid module count")
                require(entries[root]["source_sha256"] == digest(generated / (root + ".lean")),
                        f"{root}: exact generated source differs")
                for name, entry in entries.items():
                    require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name),
                            f"invalid module name {name}")
                    relative = pathlib.Path(*name.split(".")).with_suffix(".olean")
                    require(entry["olean_path"] == relative.as_posix(), "object path mismatch")
                    dest = compiled / relative
                    expected = entry["olean_sha256"]
                    if not dest.exists():
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        with z.open("compiled/" + relative.as_posix()) as inp, dest.open("wb") as dst:
                            shutil.copyfileobj(inp, dst)
                    require(digest(dest) == expected, f"object digest/identity conflict: {name}")
                child_dir = scratch / root
                child_dir.mkdir()
                (child_dir / "manifest.json").write_bytes(raw_manifest)
                (child_dir / "compiled").symlink_to(compiled, target_is_directory=True)
                pins.append({"root": root, "run_id": run_id, "artifact_id": artifact["id"],
                             "artifact_sha256": archive_hash, "head": run["head_sha"],
                             "root_identity": entries[root]["module_identity_sha256"]})
            archive.unlink()
            print(f"Authenticated {root}: {len(entries)} dependency objects", flush=True)
        if target == PARENT:
            require(observed_children == CHILDREN, "incomplete exact D104 child roster")
        subprocess.run(["python3", str(merge_tool), str(scratch),
                        "--output-dir", str(compiled), "--manifest", str(out / "manifest.json"),
                        "--expected-manifests", str(1 + len(ids))], check=True)
    (out / "receipt.json").write_text(json.dumps({
        "target": target, "generated_inventory_sha256": inventory_hash,
        "child_roots": sorted(observed_children), "bank_roots": sorted(observed_banks),
        "region_roots": sorted(observed_regions), "accepted_artifacts": pins,
    }, indent=2, sort_keys=True) + "\n")
    print("D104 child cache ready; requested root must still pass Lean", flush=True)


if __name__ == "__main__":
    main()
