#!/usr/bin/env python3
"""Preserve and authenticate a checked Raw42 kernel-replay prefix, without copying objects.

A checkpoint is not a Cover or successor theorem. Resume reconstructs the exact
relocation plan, checks each saved stage hash, completes replay, then performs
the existing final source and axiom checks. The manifest pin must come from the
specific producer's checkpoint log, not be calculated from an untrusted archive.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from immutable_object_views import digest, hardlink_object, require_space

NAME = "raw42-kernel-replay-checkpoint"
WORKFLOW = ".github/workflows/agent10-raw42-after-canonical37.yml"
PREFIX = "A10Raw42Slice"
ROOT = "Raw42AcceptedParent"
PINNED_ALGORITHM = [
    "im-results/agent32-raw59/kernel-slice/KernelStage.lean",
    "im-results/agent32-raw59/kernel-slice/stage_relocate.py",
    "im-results/agent11-raw39/chunked_kernel_replay.py",
    "im-results/agent11-raw39/CompareKernelImportsBatch.lean",
    "im-results/agent11-raw39/consume_raw39_kernel_chunked.py",
]
PLAN_FILES = ("report.json", "relocation.txt", "roots.txt",
              "affected-objects.txt", "module-index.jsonl")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_text())


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def inputs(repo, predecessor, parent, chunk_size):
    repo = Path(repo)
    return {
        "schema_version": 1,
        "canonical37_predecessor": predecessor,
        "raw42_parent": parent,
        "chunk_size": chunk_size,
        "lean_version": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "algorithm_sha256": {p: digest(repo / p) for p in PINNED_ALGORITHM},
    }


def stages(report):
    require(report.get("prefix") == PREFIX and report.get("root_module") == ROOT,
            "wrong Raw42 replay identity")
    chunks = report.get("chunks", [])
    require(isinstance(chunks, list) and chunks, "no completed Raw42 replay chunks")
    names = []
    for i, chunk in enumerate(chunks):
        stage = PREFIX + f"Chunk{i:04d}"
        require(chunk.get("stage") == stage, "noncontiguous Raw42 replay prefix")
        require(re.fullmatch(r"[a-f0-9]{64}", chunk.get("olean_sha256", "")),
                "invalid stage digest")
        names.append(stage)
    require(report.get("staged_root") == names[-1], "replay report root mismatch")
    return names


def snapshot(work, output, run_id, revision):
    work, output = Path(work), Path(output)
    source = work / "raw42-kernel-replay"
    report_path = source / "report.json"
    if not report_path.is_file():
        print("No Raw42 replay report")
        return None
    report = read(report_path)
    if not report.get("chunks"):
        print("No completed Raw42 replay chunks")
        return None
    names = stages(report)
    pin_path = work / "evidence" / "raw42-transport-inputs.json"
    require(pin_path.is_file(), "missing exact Raw42 replay input pins")
    output.mkdir(parents=True, exist_ok=False)
    require_space(output, "before Raw42 replay checkpoint", reserve_bytes=64 * 1024**2)
    files = {}

    def copy_meta(src, rel):
        dest = output / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dest)
        files[rel] = digest(dest)

    copy_meta(pin_path, "transport-inputs.json")
    for name in PLAN_FILES:
        copy_meta(source / name, name)
    for name, chunk in zip(names, report["chunks"]):
        for suffix in (".imports.txt", ".objects.txt"):
            copy_meta(source / (name + suffix), name + suffix)
        rel = "objects/" + name + ".olean"
        obj = source / rel
        actual = digest(obj)
        require(actual == chunk["olean_sha256"], f"checked stage hash changed: {name}")
        hardlink_object(obj, output / rel)
        files[rel] = actual
    manifest = {
        "schema_version": 1, "artifact_name": NAME,
        "workflow_run_id": int(run_id), "source_revision": revision,
        "chunk_count": len(names), "files": files,
    }
    write(output / "manifest.json", manifest)
    pin = digest(output / "manifest.json")
    print(f"RAW42_REPLAY_CHECKPOINT_SHA256={pin}; completed chunks={len(names)}", flush=True)
    return pin


def verify_files(downloaded, expected_pin, expected_inputs):
    downloaded = Path(downloaded)
    manifest_path = downloaded / "manifest.json"
    require(re.fullmatch(r"[a-f0-9]{64}", expected_pin or "") is not None,
            "an independently recorded manifest SHA-256 is required")
    require(digest(manifest_path) == expected_pin, "Raw42 checkpoint manifest pin mismatch")
    m = read(manifest_path)
    require(m["schema_version"] == 1 and m["artifact_name"] == NAME,
            "wrong checkpoint schema or artifact")
    require(not any(p.is_symlink() for p in downloaded.rglob("*")), "checkpoint symlink")
    actual_paths = {p.relative_to(downloaded).as_posix() for p in downloaded.rglob("*")
                    if p.is_file() and p != manifest_path}
    require(actual_paths == set(m["files"]), "checkpoint file inventory mismatch")
    for rel, expected in m["files"].items():
        require(digest(downloaded / rel) == expected, f"checkpoint file hash mismatch: {rel}")
    require(read(downloaded / "transport-inputs.json") == expected_inputs,
            "checkpoint input or replay-algorithm pins mismatch")
    report = read(downloaded / "report.json")
    names = stages(report)
    require(len(names) == m["chunk_count"], "checkpoint chunk count mismatch")
    require({rel for rel in actual_paths if rel.startswith("objects/")} ==
            {"objects/" + name + ".olean" for name in names}, "wrong saved object set")
    required = set(PLAN_FILES) | {"transport-inputs.json"}
    for name, chunk in zip(names, report["chunks"]):
        required |= {name + ".imports.txt", name + ".objects.txt", "objects/" + name + ".olean"}
        require(m["files"]["objects/" + name + ".olean"] == chunk["olean_sha256"],
                "checkpoint stage/report digest mismatch")
    require(actual_paths == required, "missing or extra replay metadata")
    return m


def authenticate(downloaded, run_id, expected_pin, expected_inputs, api_json):
    run = api_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}")
    require(run["status"] == "completed" and run["event"] == "workflow_dispatch"
            and run["path"].split("@")[0] == WORKFLOW, "wrong completed Raw42 checkpoint producer")
    artifacts = api_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts")["artifacts"]
    matches = [a for a in artifacts if a["name"] == NAME and not a["expired"]]
    require(len(matches) == 1, "missing or ambiguous Raw42 checkpoint artifact")
    m = verify_files(downloaded, expected_pin, expected_inputs)
    require(m["workflow_run_id"] == int(run_id) and m["source_revision"] == run["head_sha"],
            "checkpoint manifest does not match producer run")
    return {"run_id": int(run_id), "head_sha": run["head_sha"],
            "artifact_id": matches[0]["id"], "artifact_digest": matches[0].get("digest"),
            "manifest_sha256": expected_pin, "chunk_count": m["chunk_count"]}


def restore_stage_metadata(checkpoint, replay, expected_pin):
    """Restore the authenticated metadata for the installed prefix.

    Keep the replay algorithm byte-identical to the producer's pinned plan.
    A resumed object alone is insufficient to export its replay descriptor.
    The saved input paths are provenance, not paths to reopen.
    """
    checkpoint, replay = Path(checkpoint), Path(replay)
    manifest_path = checkpoint / "manifest.json"
    require(digest(manifest_path) == expected_pin, "resume metadata manifest pin mismatch")
    manifest = read(manifest_path)
    saved, current = read(checkpoint / "report.json"), read(replay / "report.json")
    require(digest(checkpoint / "report.json") == manifest["files"]["report.json"],
            "resume metadata report hash mismatch")
    names = stages(saved)
    require(current["chunks"][:len(names)] == saved["chunks"],
            "installed replay prefix differs from saved prefix")
    for name, chunk in zip(names, saved["chunks"]):
        require(digest(replay / "objects" / (name + ".olean")) == chunk["olean_sha256"],
                "installed resumed object changed")
        for suffix in (".imports.txt", ".objects.txt"):
            rel = name + suffix
            src, dst = checkpoint / rel, replay / rel
            require(digest(src) == manifest["files"][rel],
                    f"resume metadata hash mismatch: {rel}")
            if dst.exists():
                require(digest(dst) == manifest["files"][rel],
                        f"resume metadata collision: {rel}")
            else:
                shutil.copy2(src, dst)
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    pin = snapshot(args.work, args.output, os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_SHA"])
    if pin and "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write(f"ready=true\npin={pin}\n")


if __name__ == "__main__":
    main()
