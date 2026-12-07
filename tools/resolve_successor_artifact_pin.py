#!/usr/bin/env python3
"""Authenticate a pinned Canonical36 Actions artifact and derive its delta.json pin."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

REPOSITORY = "FlareZ123/bb6"
WORKFLOW = ".github/workflows/agent10-raw42-after-canonical37.yml"
ARTIFACT = "canonical36-kernel-delta"
THEOREM = "BB6.Agent10Raw42Canonical36AfterRaw47.exact_at_champion_score"
ROOT = "Raw42Canonical36AfterRaw47.olean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def resolve_pin(run: dict, artifacts: list[dict], run_id: int,
                artifact_id: int, artifact_digest: str,
                delta_json: Path) -> str:
    """Check run/artifact/receipt identity and return SHA-256(delta.json)."""
    require(run.get("status") == "completed" and run.get("conclusion") == "success",
            "Canonical36 producer run is not completed successfully")
    require(run.get("event") == "workflow_dispatch", "wrong Canonical36 producer event")
    require(str(run.get("path", "")).split("@")[0] == WORKFLOW,
            "wrong Canonical36 producer workflow")
    matches = [a for a in artifacts
               if a.get("name") == ARTIFACT and not a.get("expired", True)]
    require(len(matches) == 1, "missing or ambiguous live Canonical36 delta artifact")
    artifact = matches[0]
    require(int(artifact.get("id", -1)) == int(artifact_id),
            "Canonical36 artifact ID mismatch")
    expected_digest = artifact_digest if artifact_digest.startswith("sha256:") \
        else "sha256:" + artifact_digest
    require(artifact.get("digest") == expected_digest,
            "Canonical36 artifact digest mismatch")
    require(int(artifact.get("size_in_bytes", 0)) > 0,
            "Canonical36 artifact has invalid size")

    delta_json = Path(delta_json)
    require(delta_json.is_file(), "downloaded Canonical36 delta.json is missing")
    delta = json.loads(delta_json.read_text(encoding="utf-8"))
    require(str(delta.get("workflow_run_id")) == str(run_id),
            "Canonical36 delta producer run mismatch")
    require(delta.get("source_revision") == run.get("head_sha"),
            "Canonical36 delta source revision differs from producer head")
    require(delta.get("artifact_name") == ARTIFACT,
            "Canonical36 delta artifact name mismatch")
    require(delta.get("previous_residual_count") == 37
            and delta.get("remaining_residual_count") == 36,
            "Canonical36 delta does not encode the exact 37-to-36 edge")
    require(delta.get("root") == ROOT and delta.get("theorem") == THEOREM,
            "Canonical36 delta root/theorem identity mismatch")

    receipt_path = delta_json.parent / "evidence" / "canonical36-raw42-after-raw47.json"
    require(receipt_path.is_file(), "Canonical36 source receipt is missing")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    require(sha(receipt_path) == delta.get("source_receipt_sha256"),
            "Canonical36 source receipt hash mismatch")
    require(receipt.get("source_revision") == run.get("head_sha"),
            "Canonical36 receipt source revision differs from producer head")
    require(receipt.get("exact_at_champion_score") == THEOREM,
            "Canonical36 receipt theorem identity mismatch")
    require(receipt.get("axioms") == delta.get("axioms"),
            "Canonical36 receipt axiom profiles differ from delta")
    profiles = delta.get("axioms", {})
    require(THEOREM in profiles and all(set(xs) <= ALLOWED for xs in profiles.values()),
            "Canonical36 delta contains an unapproved axiom profile")
    return sha(delta_json)


def gh_json(endpoint: str) -> dict:
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--artifact-digest", required=True)
    parser.add_argument("--delta-json", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repository = os.environ.get("GITHUB_REPOSITORY", REPOSITORY)
    run = gh_json(f"repos/{repository}/actions/runs/{args.run_id}")
    artifacts = gh_json(
        f"repos/{repository}/actions/runs/{args.run_id}/artifacts?per_page=100"
    )["artifacts"]
    pin = resolve_pin(run, artifacts, args.run_id, args.artifact_id,
                      args.artifact_digest, args.delta_json)
    with args.output.open("a", encoding="utf-8") as f:
        f.write(f"pin={pin}\n")
    print(json.dumps({
        "run_id": args.run_id,
        "artifact_id": args.artifact_id,
        "artifact_digest": args.artifact_digest,
        "delta_manifest_sha256": pin,
        "source_revision": run["head_sha"],
    }, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
