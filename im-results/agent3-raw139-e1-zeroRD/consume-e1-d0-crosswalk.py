#!/usr/bin/env python3
"""Consume the source-accepted E1=0RD parent artifact into the active Raw139 frontier."""

import hashlib
import json
import os
import subprocess
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P = ROOT / "im-results" / "agent3-raw139-e1-zeroRD"
REPO = "FlareZ123/bb6"
RUN_ID = int(os.environ.get("PARENT_RUN_ID", "46310206166"))
ARTIFACT_NAME = "raw139-e1-zeroRD-e1_parent_full-parent-source"
OUT = Path(sys.argv[1] if len(sys.argv) > 1 else "/tmp/e1-crosswalk").resolve()
OUT.mkdir(parents=True, exist_ok=True)
PARENT = OUT / "parent"
PARENT.mkdir(parents=True, exist_ok=True)


def gh_json(endpoint: str):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


run = gh_json(f"repos/{REPO}/actions/runs/{RUN_ID}")
assert run.get("conclusion") == "success", (RUN_ID, run.get("status"), run.get("conclusion"))
listing = gh_json(f"repos/{REPO}/actions/runs/{RUN_ID}/artifacts")
artifact = next((a for a in listing["artifacts"] if a["name"] == ARTIFACT_NAME), None)
assert artifact is not None, (RUN_ID, ARTIFACT_NAME, [a["name"] for a in listing["artifacts"]])
assert not artifact.get("expired", False)
digest = artifact.get("digest", "").removeprefix("sha256:")
assert len(digest) == 64, artifact

zip_path = OUT / "parent-artifact.zip"
with zip_path.open("wb") as stream:
    subprocess.run(
        ["gh", "api", f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"],
        stdout=stream,
        check=True,
    )
actual_digest = sha256(zip_path)
assert actual_digest == digest, (actual_digest, digest)

with zipfile.ZipFile(zip_path) as archive:
    for item in archive.infolist():
        target = (PARENT / item.filename).resolve()
        assert target == PARENT or PARENT in target.parents, item.filename
        archive.extract(item, PARENT)

parent_manifest_path = PARENT / "manifest.json"
parent_compiled = PARENT / "compiled"
assert parent_manifest_path.is_file() and parent_compiled.is_dir()
parent_manifest = json.loads(parent_manifest_path.read_text())
assert parent_manifest["claim"]["theorem"] == (
    "BB6.Agent3Raw139E1ZeroRDD0Full.champion_cover"
)
assert parent_manifest["module_count"] == len(parent_manifest["modules"])
assert parent_manifest["proof_source_revision"] == run["head_sha"]
assert parent_manifest["lean_binary"]["sha256"]

receipt = {
    "parent_run_id": RUN_ID,
    "parent_head_sha": run["head_sha"],
    "parent_artifact_id": artifact["id"],
    "parent_artifact_name": ARTIFACT_NAME,
    "parent_artifact_digest": digest,
    "parent_manifest_sha256": sha256(parent_manifest_path),
    "parent_module_count": parent_manifest["module_count"],
    "parent_theorem": parent_manifest["claim"]["theorem"],
}
(OUT / "parent-artifact-receipt.json").write_text(
    json.dumps(receipt, indent=2, sort_keys=True) + "\n"
)

cmd = [
    sys.executable,
    "tools/lean_compile_closure.py",
    "--workdir", str(OUT / "compiled"),
    "--jobs", "4",
    "--manifest", str(OUT / "manifest.json"),
    "--source-root", str(parent_compiled),
    "--precompiled-manifest", str(parent_manifest_path),
    "--precompiled-dir", str(parent_compiled),
    "--override", "BlockFAR=im-results/agent13-block-far/BlockFAR.lean",
    "--override", "RootShift=im-results/agent8-coverage-contract/RootShift.lean",
    "--override", "SparseZipper=im-results/agent50-weighted-tnf-pilot/SparseZipper.lean",
    "--override", "Symmetry=im-results/agent8-coverage-contract/Symmetry.lean",
    "--override", "Frontier=im-results/agent8-coverage-contract/Frontier.lean",
    "--override", "PackedPrefixAudit=im-results/agent48-prefix-audit/PackedPrefixAudit.lean",
    "--label", "Raw139 E1=0RD parent Cover consumed by active Canonical64 Raw139 frontier",
    "--theorem",
    "BB6.Agent3Raw139E1ZeroRDActiveCrosswalk.exact_at_target_with_e1ZeroRD_parent_and_complement",
    "--parent-table", "[7,24,11,24,14,24,24,16,24,13,24,24]",
    "--artifact-name", "raw139-e1-zeroRD-active-crosswalk",
    "--provenance-input", str(Path(__file__).resolve()),
    "--provenance-input", str(parent_manifest_path),
    str(P / "Raw139E1ZeroRDActiveCrosswalk.lean"),
]
for row in parent_manifest["modules"]:
    module = row["module"]
    exact_source = parent_compiled / (module.replace(".", "/") + ".lean")
    assert exact_source.is_file(), (module, exact_source)
    cmd.extend(["--override", f"{module}={exact_source}"])

subprocess.run(cmd, check=True)
print(
    "Compiled E1=0RD active Raw139 crosswalk from the source-accepted parent artifact",
    flush=True,
)
