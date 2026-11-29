#!/usr/bin/env python3
"""Source-check direct Raw43 consumption on accepted Raw112 Canonical38."""
import argparse, hashlib, importlib.util, json, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
SIBLINGS = HERE.parent
A25 = SIBLINGS / "agent25-raw43"
A38 = SIBLINGS / "agent38-raw43-pair"
RAW112_RUN, RAW39_ONELE_RUN = 46146501930, 46114235329
RAW43_RUN, RAW43_ARTIFACT = 46243069699, 15303735310
RAW43_TABLE = "1RB---_1RC---_0RD---_1LD0RB_------_------"
RAW43_THEOREM = "BB6.Agent38Raw43ParentComplete.cover"
RAW43_BOUND = 11292
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COND = [
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.parent_count38",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.parent_root",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.parents_root",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.parents_cover",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.count37",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.removed_parent_absent",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.conditional_sound",
    "BB6.Agent38Raw43AfterRaw112Canonical38Conditional.conditional_exact_at_champion",
]
INTEGRATED = [
    "BB6.Agent38Raw43AfterRaw112Canonical38Integrated.raw43_literal_agreement",
    "BB6.Agent38Raw43AfterRaw112Canonical38Integrated.raw43_cover",
    "BB6.Agent38Raw43AfterRaw112Canonical38Integrated.sound_integrated",
    "BB6.Agent38Raw43AfterRaw112Canonical38Integrated.exact_at_champion_score",
]

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module

def copy_extension_files(src, dst):
    for name in ("extension-receipt.json", "extension-check.log",
                 "exact-kernel-comparison.log", "exact-kernel-pairs.tsv",
                 "other-objects.txt", "other-object-sha256.tsv"):
        p = src / name
        if p.is_file():
            shutil.copy2(p, dst / name)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--canonical-work", type=Path, required=True)
    ap.add_argument("--raw43-run-id", type=int, default=RAW43_RUN)
    ap.add_argument("--raw43-artifact-dir", type=Path, required=True)
    ap.add_argument("--work", type=Path, required=True)
    a = ap.parse_args()
    assert a.raw43_run_id == RAW43_RUN, "pin the accepted Raw43 parent run"
    cw, artifact, work = a.canonical_work.resolve(), a.raw43_artifact_dir.resolve(), a.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence, extension_work = work / "evidence", work / "sweep-extension"
    evidence.mkdir()
    try:
        pred_path = cw / "evidence" / "raw112-after-raw39-canonical38.json"
        assert pred_path.is_file(), pred_path
        pred = json.loads(pred_path.read_text())
        assert pred["raw112_run_id"] == RAW112_RUN
        assert pred["remaining_residual_count"] == 38
        assert pred["raw39_parent"]["run_id"] == RAW39_ONELE_RUN
        assert pred["raw112_parent_table"] == "1RB---_1RC---_0RD---_1LD1RE_---1LC_------"
        roots = list((cw / "canonical").rglob("Raw112Canonical38AfterRaw39.olean"))
        assert len(roots) == 1, [str(p) for p in roots]
        root, base = roots[0], roots[0].parent
        assert len(list(base.glob("*.olean"))) > 1000, ("incomplete Canonical38 import root", base)
        assert pred["roots"]["Raw112Canonical38AfterRaw39.olean"] == sha(root)
        assert (base / "SweepData.olean").is_file()

        consumer = load(A25 / "consume_after_raw42.py", "agent25_raw43_consumer_for_raw112")
        raw42 = consumer.load_raw42_consumer()
        spec, objects = consumer.authenticate_parent(raw42, a.raw43_run_id, artifact)
        assert spec["artifact_id"] == RAW43_ARTIFACT
        assert spec["artifact_name"] == "raw43-parent-complete-proof"
        assert spec["theorem"] == RAW43_THEOREM and spec["parent_table"] == RAW43_TABLE
        assert spec["weighted_bound"] == RAW43_BOUND
        shutil.copy2(artifact / "manifest.json", evidence / "raw43-source-manifest.json")

        sys.path.insert(0, str(A25))
        from sweep_extension_link import build_sweep_extension_overlay
        overlay, extension = build_sweep_extension_overlay(
            base=base, producer_files=objects, work=extension_work)
        copy_extension_files(extension_work, evidence)
        assert extension["mode"] == "authenticated-sweepdata-conservative-extension"
        assert extension["old_sha256"] == "44d38be4c8eb842f03159932301c6c7b0c990d936a5673ba8c5874a31244e655"
        assert extension["new_sha256"] == "31d80edeb0bb7cec3eae0324349dc25da29adfaa9e32f8576223912dd45976e9"
        assert extension["stdlib_objects_checked"] > 0

        conditional_root, cp = raw42.a29.raw39.source_check(
            A38 / "Raw43AfterRaw112Canonical38Conditional.lean", overlay, evidence, COND)
        integrated_root, ip = raw42.a29.raw39.source_check(
            A38 / "Raw43AfterRaw112Canonical38Integrated.lean", overlay, evidence, INTEGRATED)
        profiles = {**cp, **ip}
        assert set(profiles) == set(COND + INTEGRATED)
        assert all(set(ax) <= ALLOWED for ax in profiles.values()), profiles
        shutil.copy2(conditional_root, evidence / conditional_root.name)
        shutil.copy2(integrated_root, evidence / integrated_root.name)
        shutil.copy2(overlay / "SweepData.olean", evidence / "SweepData-new13.olean")
        receipt = evidence / "extension-receipt.json"
        assert receipt.is_file()
        report = {
            "status": "source-accepted conditional Raw43 removal after Raw112 Canonical38",
            "claim": "38 -> 37 residual Cover hypotheses; no exact BB(6) value claimed",
            "source_revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
            "raw112_predecessor": {
                "run_id": RAW112_RUN, "onele_run_id": RAW39_ONELE_RUN,
                "source_revision": pred["source_revision"], "root_olean_sha256": sha(root),
                "evidence_sha256": sha(pred_path), "previous_residual_count": 39,
                "remaining_residual_count": 38,
            },
            "raw43_accepted_parent": spec, "raw43_parent_table": RAW43_TABLE,
            "raw43_parent_bound": RAW43_BOUND, "previous_residual_count": 38,
            "remaining_residual_count": 37, "extension": extension,
            "extension_receipt_sha256": sha(receipt),
            "conditional_source_sha256": sha(A38 / "Raw43AfterRaw112Canonical38Conditional.lean"),
            "conditional_root_olean_sha256": sha(conditional_root),
            "integrated_source_sha256": sha(A38 / "Raw43AfterRaw112Canonical38Integrated.lean"),
            "integrated_root_olean_sha256": sha(integrated_root),
            "exact_at_champion_score": "BB6.Agent38Raw43AfterRaw112Canonical38Integrated.exact_at_champion_score",
            "theorems": profiles,
        }
        (evidence / "raw43-after-raw112-canonical37.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print("PASS: accepted Raw112 Canonical38 + accepted Raw43 Cover -> source-checked Canonical37 with 37 explicit residual Covers", flush=True)
    except Exception as exc:
        copy_extension_files(extension_work, evidence)
        (evidence / "failure.json").write_text(json.dumps(
            {"exception": type(exc).__name__, "message": str(exc)}, indent=2, sort_keys=True) + "\n")
        raise

if __name__ == "__main__":
    main()
