#!/usr/bin/env python3
"""Recompose nine source-accepted Raw10 rectangle-33 child Covers."""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PARTIAL_SOURCE = ROOT / "im-results/agent13-raw10-box33/Box33D0AcceptedPartial.lean"
CUT_SOURCE = ROOT / "im-results/agent13-raw10-box33/Box33D0Cut.lean"
EXPECTED_CUT_BLOB = "217dcab4430b8d2019e55b03feee699e5a3792a3"
MAIN_THEOREM = "BB6.Agent13.Box33D0AcceptedPartial.source_upper_accepted"
COUNT_THEOREM = "BB6.Agent13.Box33D0AcceptedPartial.remaining_count_accepted"

# Immutable source-accepted runs.  D17V12/V16/V18 also publish a small
# generated-source artifact; the other runs publish the compiled closure
# workspace, which contains the generated .lean sources.
SPECS = [
    ("46024510916", "Box33D12V14", "full", "9919966c448bb5c10bb1fa4cb8de2c0a197df752", "raw10-box33-cylinder"),
    ("45937806096", "Box33D12V16", "full", "65562d88e4d4c3537a54d3d18551dc09e3430079", "raw10-box33-cylinder"),
    ("45957455604", "Box33D14V6", "full", "dfb0cb370b3dae2bb4bb065f34691be50af7df04", "raw10-box33-cylinder"),
    ("45937911302", "Box33D14V12", "full", "4958c53fd2ec194045510a2cd8caf8ae8aa3c6c0", "raw10-box33-cylinder"),
    ("45937907252", "Box33D14V17", "full", "f4edef37e4de6624c8b98a992a278fae586f9cd9", "raw10-box33-cylinder"),
    ("46204741888", "Box33D17V12", "generated", "5f086c5b1e96cea1971404284673721d78a6a03c", "raw10-box33-cylinder-generated-UNACCEPTED"),
    ("46109144219", "Box33D17V16", "generated", "b64f12d2ce20056fefd17785d93dfa5499536f08", "raw10-box33-cylinder-generated-UNACCEPTED"),
    ("46101806594", "Box33D17V18", "generated", "ac3917b11f3f04e3175adeee6acdf563af1f1634", "raw10-box33-cylinder-generated-UNACCEPTED"),
    ("46086104902", "Box33D17V21", "precompiled", "af34abf2969dca626ddcd06c17e7e4ec60c4a40b", "raw10-box33-cylinder"),
]


def git_blob_sha1(path: Path) -> str:
    data = path.read_bytes()
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def find_closure(root: Path, family: str) -> Path:
    matches = list(root.rglob(f"{family}Closure.lean"))
    if len(matches) != 1:
        raise RuntimeError(
            f"{root}: expected one {family}Closure.lean, found {len(matches)}"
        )
    return matches[0]


def find_manifest(run_dir: Path, family: str) -> tuple[Path, dict] | None:
    matches: list[tuple[Path, dict]] = []
    for path in run_dir.rglob("manifest.json"):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        if data.get("schema_version") != 1 or not isinstance(data.get("modules"), list):
            continue
        if any(item.get("module", "").split(".")[-1] == f"{family}Closure" for item in data["modules"]):
            matches.append((path, data))
    if len(matches) > 1:
        raise RuntimeError(
            f"{run_dir}: expected at most one closure manifest for {family}, found {len(matches)}"
        )
    return matches[0] if matches else None


def copy_lean_tree(source: Path, destination: Path) -> int:
    count = 0
    for path in source.rglob("*.lean"):
        relative = path.relative_to(source)
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)
        count += 1
    return count


def copy_family_from_workspace(
    workspace: Path, family: str, destination: Path, manifest: dict | None
) -> int:
    count = 0
    if manifest is None:
        candidates = (
            path for path in workspace.rglob("*.lean")
            if path.stem.startswith(family)
        )
        for path in candidates:
            target = destination / path.relative_to(workspace)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
            count += 1
        return count

    for entry in manifest["modules"]:
        module = entry.get("module", "")
        stem = module.split(".")[-1]
        if not stem.startswith(family):
            continue
        source_path = entry.get("source_path")
        if source_path:
            candidate = Path(source_path)
            if not candidate.is_absolute():
                candidate = ROOT / candidate
            if candidate.is_file():
                # Prefer the current tracked source; the closure compiler will
                # recompile it if it differs from the historical .olean.
                continue
        relative = Path(stem + ".lean")
        source = workspace / relative
        if not source.is_file():
            matches = list(workspace.rglob(relative.name))
            if len(matches) != 1:
                raise FileNotFoundError(f"{family}: generated source missing from artifact: {source}")
            source = matches[0]
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
        count += 1
    return count


def run_streaming(command: list[str], log_path: Path) -> None:
    with log_path.open("w", encoding="utf-8") as log:
        process = subprocess.Popen(
            command,
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )
        assert process.stdout is not None
        for line in process.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            log.write(line)
            log.flush()
        code = process.wait()
    if code != 0:
        raise subprocess.CalledProcessError(code, command)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--artifacts-root", type=Path, required=True)
    parser.add_argument("--workdir", type=Path, required=True)
    args = parser.parse_args()

    artifacts_root = args.artifacts_root.resolve()
    workdir = args.workdir.resolve()
    if not artifacts_root.is_dir():
        raise FileNotFoundError(f"artifact directory not found: {artifacts_root}")
    if git_blob_sha1(CUT_SOURCE) != EXPECTED_CUT_BLOB:
        raise RuntimeError("Box33D0Cut.lean changed since the nine accepted child runs")

    if workdir.exists():
        shutil.rmtree(workdir)
    source_root_base = workdir / "source-roots"
    source_root_base.mkdir(parents=True)

    precompiled_manifest: Path | None = None
    precompiled_dir: Path | None = None
    prepared: list[dict] = []
    source_roots: list[Path] = []

    for run_id, family, kind, expected_revision, artifact_name in SPECS:
        run_dir = artifacts_root / run_id
        if not run_dir.is_dir():
            raise FileNotFoundError(f"missing downloaded artifact for run {run_id}")

        manifest_result = find_manifest(run_dir, family)
        manifest_path, manifest = manifest_result if manifest_result else (None, None)
        if kind == "precompiled" and manifest is None:
            raise RuntimeError(f"{family}: precompiled artifact has no closure manifest")

        if manifest_path is not None:
            workspace = manifest_path.parent
            closure = find_closure(workspace, family)
            claim = manifest.get("claim", {})
            if claim.get("weighted_bound") != 1000000:
                raise RuntimeError(f"{family}: artifact manifest has wrong weighted bound")
            if claim.get("theorem") != f"BB6.Agent13.{family}.sourceBound":
                raise RuntimeError(f"{family}: artifact manifest names the wrong theorem")
            if manifest.get("proof_source_revision") != expected_revision:
                raise RuntimeError(f"{family}: artifact manifest source revision mismatch")
        else:
            closure = find_closure(run_dir, family)
            workspace = closure.parent

        closure_text = closure.read_text(encoding="utf-8")
        if "theorem sourceBound" not in closure_text or "WeightedBound 1000000" not in closure_text:
            raise RuntimeError(f"{family}: source does not state its 1,000,000 sourceBound")

        destination = source_root_base / family
        destination.mkdir(parents=True, exist_ok=True)

        if kind == "generated":
            copied = copy_lean_tree(closure.parent, destination)
            revision_files = list(run_dir.rglob("source-revision.txt"))
            if revision_files and revision_files[0].read_text(encoding="utf-8").strip() != expected_revision:
                raise RuntimeError(f"{family}: generated artifact source revision mismatch")
            cylinder_files = list(run_dir.rglob("cylinder.txt"))
            if cylinder_files:
                expected_cylinder = family.removeprefix("Box33D").replace("V", ",") + ",1000000"
                if cylinder_files[0].read_text(encoding="utf-8").strip() != expected_cylinder:
                    raise RuntimeError(f"{family}: generated artifact cylinder mismatch")
        else:
            copied = copy_family_from_workspace(workspace, family, destination, manifest)
            if kind == "precompiled":
                precompiled_manifest = manifest_path
                precompiled_dir = workspace

        if not list(destination.rglob(f"{family}Closure.lean")):
            raise RuntimeError(f"{family}: failed to stage its closure source")
        if copied == 0:
            raise RuntimeError(f"{family}: no generated Lean sources were staged")

        prepared.append({
            "run_id": run_id,
            "family": family,
            "artifact": artifact_name,
            "artifact_kind": kind,
            "source_revision": expected_revision,
            "theorem": f"BB6.Agent13.{family}.sourceBound",
            "weighted_bound": 1000000,
            "staged_lean_files": copied,
            "manifest": str(manifest_path) if manifest_path else None,
        })
        source_roots.append(destination)
        print(f"[raw10-box33-partial] staged {family}: {copied} Lean source file(s) from run {run_id}")

    if precompiled_manifest is None or precompiled_dir is None:
        raise RuntimeError("the D17V21 compiled artifact was not selected as precompiled input")

    provenance = {
        "parent": "Raw10 rectangle-33",
        "parent_source": str(CUT_SOURCE.relative_to(ROOT)),
        "parent_source_git_blob_sha1": EXPECTED_CUT_BLOB,
        "accepted_children": prepared,
        "precompiled_family": "Box33D17V21",
        "precompiled_run_id": "46086104902",
        "precompiled_manifest": str(precompiled_manifest),
        "precompiled_directory": str(precompiled_dir),
        "remaining_child_obligations": 152,
    }
    (workdir / "provenance.json").write_text(
        json.dumps(provenance, indent=2) + "\n", encoding="utf-8"
    )

    command = [
        sys.executable,
        str(ROOT / "tools/lean_compile_closure.py"),
        "--workdir", str(workdir),
        "--jobs", "4",
        "--manifest", str(workdir / "manifest.json"),
        "--precompiled-manifest", str(precompiled_manifest),
        "--precompiled-dir", str(precompiled_dir),
        "--theorem", MAIN_THEOREM,
        "--label", "Raw10 rectangle-33 parent with nine accepted child Covers",
        "--artifact-name", "raw10-box33-d0-accepted-partial",
        "--provenance-input", str(CUT_SOURCE),
        "--provenance-input", str(PARTIAL_SOURCE),
    ]
    for source_root in source_roots:
        command.extend(["--source-root", str(source_root)])
    command.append(str(PARTIAL_SOURCE))

    log_path = workdir / "compile.log"
    print(
        f"[raw10-box33-partial] compiling conditional parent theorem; "
        f"{len(source_roots)} child source roots; precompiled from D17V21",
        flush=True,
    )
    run_streaming(command, log_path)

    audit = ROOT / "im-results/agent4-raw109/audit_axioms.py"
    for theorem in (MAIN_THEOREM, COUNT_THEOREM):
        subprocess.run(
            [sys.executable, str(audit), str(log_path), theorem],
            cwd=ROOT,
            check=True,
        )

    manifest = json.loads((workdir / "manifest.json").read_text(encoding="utf-8"))
    reused = manifest.get("precompiled_core", {}).get("reused_module_count", 0)
    if reused <= 0:
        raise RuntimeError("no modules were reused from the source-accepted D17V21 artifact")
    report = {
        **provenance,
        "lean_version": manifest.get("lean_version"),
        "compiled_module_count": manifest.get("module_count"),
        "reused_precompiled_module_count": reused,
        "main_theorem": MAIN_THEOREM,
        "axiom_audits": "passed",
    }
    (workdir / "proof-report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(
        "[raw10-box33-partial] SOURCE ACCEPTED: nine child Covers composed; "
        "152 conditional child obligations remain",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
