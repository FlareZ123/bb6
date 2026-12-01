#!/usr/bin/env python3
"""Resume an immutable Raw30 prepared proof DAG without re-running discovery.

Only previous completed runs of this exact manual workflow/child/source are
eligible. A successful old shard can be consumed directly; a partial shard
can only seed the existing source-bound receipt checker. Every old archive's
SHA-256 is obtained from GitHub artifact metadata and rechecked at use.
The final kernel/axiom gate and exact merge_dag_shards inventory checks
remain unchanged. This planner does not assert any mathematical theorem.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import zipfile

ROOT = Path("/tmp")
REPO = os.environ.get("GITHUB_REPOSITORY", "FlareZ123/bb6")
WORKFLOW = ".github/workflows/agent32-raw30-parallel.yml"
ARCHIVE = ROOT / "raw30-prepared.tar.zst"
RESUME = ROOT / "raw30-resume.json"


def api(endpoint: str) -> dict:
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{endpoint}"]))


def artifact(row: dict, run_id: int) -> dict:
    digest = row.get("digest") or ""
    if row["expired"] or not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
        raise ValueError(f"unavailable or unsigned artifact {row['id']}")
    return {"id": row["id"], "sha256": digest[7:], "run": run_id}


def download_prepared(row: dict) -> None:
    zip_path = ROOT / "raw30-previous-prepared.zip"
    with zip_path.open("wb") as out:
        subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{row['id']}/zip"],
                       stdout=out, check=True)
    with zip_path.open("rb") as f:
        actual = hashlib.file_digest(f, "sha256").hexdigest()
    if actual != row["sha256"]:
        raise ValueError("prepared archive SHA-256 mismatch")
    with zipfile.ZipFile(zip_path) as z:
        members = [p for p in z.namelist() if Path(p).name == ARCHIVE.name]
        if len(members) != 1:
            raise ValueError("ambiguous prepared archive")
        with z.open(members[0]) as src, ARCHIVE.open("wb") as out:
            shutil.copyfileobj(src, out)
    zip_path.unlink()


def main() -> None:
    child = os.environ["CHILD"]
    source = os.environ["SOURCE_REF"]
    n = int(os.environ["SHARD_COUNT"])
    target = int(os.environ["SHARD_TARGET"])
    if not 1 <= n <= 64 or target < 1:
        raise ValueError("invalid partition dimensions")
    if not re.fullmatch(r"[0-9a-f]{40}", source):
        raise ValueError("source_ref must be a full immutable commit SHA")
    raw = os.environ.get("RESUME_RUN_IDS", "")
    runs = [int(x) for x in raw.split(";") if x]
    if len(runs) != len(set(runs)) or any(x <= 0 for x in runs):
        raise ValueError("expected distinct positive previous run IDs")
    complete: dict[int, dict] = {}
    seeds: dict[int, list[dict]] = {i: [] for i in range(n)}
    prepared: dict | None = None
    prefix = f"raw30-{child}-parallel-shard-"
    for run_id in runs:
        run = api(f"actions/runs/{run_id}")
        if (run["path"].split("@")[0] != WORKFLOW or run["event"] != "workflow_dispatch"
                or run["status"] != "completed"
                or run["display_title"] != f"Raw30 parallel {child} source={source}"):
            raise ValueError(f"run {run_id} is not the exact completed source/child workflow")
        job_data = api(f"actions/runs/{run_id}/jobs?per_page=100&filter=latest")
        if job_data["total_count"] > 100:
            raise ValueError("unexpected job pagination")
        jobs = job_data["jobs"]
        good = {int(m.group(1)) for j in jobs
                if j["conclusion"] == "success"
                and (m := re.fullmatch(r"shard \((\d+)\)", j["name"]))}
        prep_ok = any(j["name"] == "prepare" and j["conclusion"] == "success" for j in jobs)
        if not prep_ok:
            raise ValueError(f"run {run_id} has no successful preparation job")
        artifact_data = api(f"actions/runs/{run_id}/artifacts?per_page=100")
        if artifact_data["total_count"] > 100:
            raise ValueError("unexpected artifact pagination")
        seen: set[int] = set()
        for row in artifact_data["artifacts"]:
            name = row["name"]
            if row["expired"]:
                continue
            if name == "raw30-prepared-dag":
                if prepared is None:
                    prepared = artifact(row, run_id)
            elif name.startswith(prefix):
                suffix = name[len(prefix):]
                if not suffix.isdecimal():
                    raise ValueError(f"unexpected shard artifact name {name}")
                i = int(suffix)
                if i not in seeds or i in seen:
                    raise ValueError(f"out-of-range or duplicate shard {i}")
                seen.add(i)
                item = artifact(row, run_id)
                seeds[i].append(item)
                if i in good:
                    complete[i] = item
    if runs:
        if prepared is None:
            raise ValueError("no live prepared archive in the selected runs")
        download_prepared(prepared)
        subprocess.run(["tar", "--zstd", "-xf", str(ARCHIVE), "-C", str(ROOT)], check=True)
        proof = ROOT / "raw30" / "proof"
        if not (proof / "modules.json").is_file() or list(proof.glob("*.olean")):
            raise ValueError("prepared archive has missing sources or unexpected generated objects")
        sys.path.insert(0, str(proof.parent))
        from dag_partition import partition
        plan = partition(proof, n, target)
        selected = [set(x["selected_modules"]) for x in plan["shards"]]
        # Seed missing shards with a small number of complete neighbours if
        # their source-bound closures overlap. restore() checks the full plan,
        # exact object hashes and dependency-closure again on the runner.
        for i in sorted(set(seeds) - set(complete)):
            needed = set(selected[i])
            if seeds[i]:
                # Own checkpoint(s) first; they may already cover these
                # shared imports. Avoid extra cross-downloads in that case.
                continue
            remaining = set(complete)
            for _ in range(3):
                if not remaining:
                    break
                j = max(remaining, key=lambda x: (len(needed & selected[x]), -x))
                overlap = needed & selected[j]
                if len(overlap) < 5:
                    break
                seeds[i].append(complete[j])
                needed -= overlap
                remaining.remove(j)
    elif not ARCHIVE.is_file():
        raise ValueError("fresh preparation did not produce its archive")

    work = sorted(set(range(n)) - set(complete))
    result = {"format": 1, "source_ref": source, "branch": child,
              "shard_count": n, "target_modules": target, "previous_runs": runs,
              "prepared": prepared, "complete": complete,
              "restore": {i: seeds[i] for i in work}, "work": work}
    RESUME.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        # A nonempty dummy matrix is harmless because the job-level if
        # skips it when every shard is already complete.
        print("matrix=" + json.dumps(work or [0]), file=out)
        print("has_work=" + str(bool(work)).lower(), file=out)
    print(f"PREPARED_RESUME child={child} complete={len(complete)}/{n} work={work}", flush=True)


if __name__ == "__main__":
    main()
