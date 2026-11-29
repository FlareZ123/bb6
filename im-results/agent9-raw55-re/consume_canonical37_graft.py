#!/usr/bin/env python3
"""Authenticate a Canonical37 closure and source-check the accepted-subset Raw55 graft."""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CONSUMER = REPO / "im-results/agent10-raw42-after-raw47/consume.py"
ALLOWED_AUDIT = [
    "BB6.Agent9Raw55SiblingProgressAccepted.remaining_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.ra_branch_match_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.re_branch_match_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.lc_branch_match_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.rd1_branch_match_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.sibling_removed_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.raw55_parent_hole_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.filter_partition_length",
    "BB6.Agent9Raw55SiblingProgressAccepted.all_sweep_kinds_five_hole",
    "BB6.Agent9Raw55SiblingProgressAccepted.all_cut_residuals_five_hole",
    "BB6.Agent9Raw55SiblingProgressAccepted.sweep_removed_count",
    "BB6.Agent9Raw55SiblingProgressAccepted.all_progress_residuals_five_hole",
    "BB6.Agent9Raw55SiblingProgressAccepted.progress_residual_holes",
    "BB6.Agent9Raw55SiblingProgressAccepted.all_residuals_five_hole",
    "BB6.Agent9Raw55SiblingProgressAccepted.residual_holes",
    "BB6.Agent9Raw55SiblingProgressAccepted.raw55_parent_completion_mass",
    "BB6.Agent9Raw55SiblingProgressAccepted.residual_completion_mass",
    "BB6.Agent9Raw55SiblingProgressAccepted.raBound",
    "BB6.Agent9Raw55SiblingProgressAccepted.reBound",
    "BB6.Agent9Raw55SiblingProgressAccepted.lcBound",
    "BB6.Agent9Raw55SiblingProgressAccepted.rd1Bound",
    "BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_sound",
    "BB6.Agent9Raw55SiblingProgressAccepted.siblingMatch_sound",
    "BB6.Agent9Raw55SiblingProgressAccepted.refined",
    "BB6.Agent9Raw55SiblingProgressAccepted.residual_mass_identity",
    "BB6.Agent9Raw55Canonical37GraftAccepted.raw55_parent_count37",
    "BB6.Agent9Raw55Canonical37GraftAccepted.canonical37Refined_count",
    "BB6.Agent9Raw55Canonical37GraftAccepted.raw55_removed_absent",
    "BB6.Agent9Raw55Canonical37GraftAccepted.raw55_local_sound_6766859",
    "BB6.Agent9Raw55Canonical37GraftAccepted.canonical37Refined_sound",
    "BB6.Agent9Raw55Canonical37GraftAccepted.raw55_completion_mass_delta",
    "BB6.Agent9Raw55Canonical37GraftAccepted.conditional_exact_at_champion",
]


def load_consumer():
    spec = importlib.util.spec_from_file_location("bb6_raw42_consumer", CONSUMER)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load Canonical37 verifier: {CONSUMER}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def run(cmd: list[str], *, cwd: Path = REPO, env=None, log: Path | None = None) -> None:
    print("+", " ".join(str(x) for x in cmd), flush=True)
    if log is None:
        subprocess.run(cmd, cwd=cwd, env=env, check=True)
    else:
        try:
            with log.open("w", encoding="utf-8") as stream:
                subprocess.run(cmd, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
        except subprocess.CalledProcessError:
            lines = log.read_text(encoding="utf-8").splitlines()
            print("\\n".join(lines[-250:]), flush=True)
            raise
        lines = log.read_text(encoding="utf-8").splitlines()
        print("\\n".join(lines[-120:]), flush=True)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--canonical37-run-id", type=int, required=True)
    parser.add_argument("--canonical37-artifact-dir", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()

    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    artifact_dir = args.canonical37_artifact_dir.resolve()
    assert os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN"), "GH_TOKEN is required for artifact authentication"

    consumer = load_consumer()
    receipt, predecessor, downloaded = consumer.verify_canonical37(
        args.canonical37_run_id, artifact_dir, work
    )
    assert receipt["remaining_residual_count"] == 37
    assert predecessor["remaining_residual_count"] == 37

    # Rebuild the four independently source-accepted branch inputs deterministically.
    run([sys.executable, str(HERE / "generate_siblings.py"), "RA"])
    run([sys.executable, str(HERE / "generate.py")])
    run([sys.executable, str(HERE / "generate_siblings.py"), "LC"])
    run([sys.executable, str(HERE / "generate_siblings.py"), "RD1"])
    run(["git", "diff", "--exit-code", "--", "im-results/agent25-raw55/Raw55Cut.lean"])

    base_manifest = downloaded / "manifest.json"
    manifest = json.loads(base_manifest.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == 1
    assert manifest["lean_version"].startswith("Lean (version 4.36.0-rc2")
    assert manifest.get("lean_binary", {}).get("sha256")
    modules = manifest["modules"]
    assert modules
    required_precompiled_fields = {
        "module", "source_sha256", "project_imports", "olean_path",
        "olean_sha256", "import_closure_sha256", "module_identity_sha256",
    }
    missing = [
        entry.get("module", "<unnamed>")
        for entry in modules
        if not required_precompiled_fields.issubset(entry)
    ]
    assert not missing, f"Canonical37 package is not a lean_compile_closure precompiled manifest: {missing[:5]}"

    out = work / "closure"
    compile_work = work / "linked"
    compile_log = work / "lean-compile.log"
    compile_cmd = [
        sys.executable, "tools/lean_compile_closure.py",
        "--source-root", str(downloaded / "sources"),
        "--source-root", str(HERE),
        "--workdir", str(compile_work),
        "--jobs", "4",
        "--precompiled-manifest", str(base_manifest),
        "--precompiled-dir", str(downloaded),
        "--manifest", str(out / "manifest.json"),
        "--compare-manifest", str(base_manifest),
        "--artifact-dir", str(out),
        "--label", "Raw55 accepted-subset conditional Canonical37 refinement",
        "--theorem", "BB6.Agent9Raw55Canonical37GraftAccepted.canonical37Refined_sound",
        "--parent-table", "1RB---_1RC---_0RD---_1LD0RE_------_------",
        "--weighted-bound", "6766859",
        "--artifact-name", "raw55-canonical37-accepted-subset",
        "--provenance-input", "im-results/agent9-raw55-re/Raw55AcceptedSubset.md",
        "--provenance-input", "im-results/agent9-raw55-re/Raw55SiblingProgressAccepted.lean",
        "--provenance-input", "im-results/agent9-raw55-re/Raw55Canonical37GraftAccepted.lean",
        "--provenance-input", "im-results/agent9-raw55-re/generate_siblings.py",
        "--provenance-input", "im-results/agent9-raw55-re/generate.py",
        "--provenance-input", "im-results/agent9-raw55-re/siblings.json",
        "--provenance-input", "im-results/agent25-raw55/ra_candidate.json",
        "--provenance-input", "im-results/agent25-raw55/Raw55Cut.lean",
        "--provenance-input", "im-results/agent25-raw55/Raw55Progress.lean",
        "--provenance-input", "im-results/agent25-raw55/Raw55Sweep.lean",
        "--provenance-input", "im-results/agent25-raw55/Raw55-open.txt",
        "--provenance-input", "im-results/agent25-raw55/Raw55-cut.json",
        "im-results/agent9-raw55-re/Raw55Canonical37GraftAccepted.lean",
    ]
    run(compile_cmd, log=compile_log)

    audit_log = work / "axiom-audit.log"
    audit_cmd = [
        sys.executable, "im-results/agent4-raw109/audit_axioms.py",
        str(compile_log), *ALLOWED_AUDIT,
    ]
    run(audit_cmd, log=audit_log)

    report = {
        "status": "conditional Canonical37 Raw55 accepted-subset refinement",
        "canonical37_predecessor": receipt,
        "base_residual_count": 37,
        "refined_residual_count": 277,
        "raw55_parent_holes": 7,
        "raw55_source_accepted_branch_covers": ["0RA", "0RE", "1LC", "1RD"],
        "raw55_source_accepted_branch_match_count": 30,
        "raw55_residual_cover_obligations": 241,
        "residual_holes": 5,
        "literal_completion_mass_before": str(25**7),
        "literal_completion_mass_after": str(241 * 25**5),
        "literal_completion_mass_removed": str(384 * 25**5),
        "mass_reduction_percent": 61.44,
        "exact_bb6_proved": False,
        "source_revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True
        ).strip(),
    }
    out.mkdir(parents=True, exist_ok=True)
    shutil.copy2(compile_log, out / "lean-compile.log")
    shutil.copy2(audit_log, out / "axiom-audit.log")
    (out / "raw55-canonical37-report.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
