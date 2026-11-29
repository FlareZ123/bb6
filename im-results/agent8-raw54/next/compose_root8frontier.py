#!/usr/bin/env python3
"""Merge the accepted base-eight closure and four new child Covers into the Raw54 eight-child frontier."""
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
D = HERE.parent
REPO = HERE.parents[2]
sys.path.insert(0, str(D))
sys.path.insert(0, str(REPO / "tools"))
from compose_onerd_choice import download, merge, lc

THEOREM = "BB6.Agent8Raw54.root_eight_complete_of_eight_at"
PARENT = "Raw54 root parent"
STALE_ROOT_MODULES = {"Raw54RootEightCut", "Raw54RootEightClosed",
                      "Raw54RootTenClosed", "Raw54RootNineClosed",
                      "Raw54GliderLeaves", "Raw54OneRDGraft"}

def main():
    work = Path(sys.argv[1]).resolve()
    runs = json.loads(sys.argv[2])
    assert set(runs) == {"0LB", "1RB", "1LC", "1RD"}, runs
    work.mkdir(parents=True, exist_ok=False)
    inputs = work / "inputs"
    provenance = []

    specifications = [
        (46128737867, "raw54-root8-conditional-source-audit", "Raw54RootEightClosed",
         "raw54_root_eight", "BB6.Agent8Raw54.root_eight_complete_of_twelve", None),
        (int(runs["0LB"]), "raw54-zerolb-choice-closed", "Raw54LBChoiceRootClosed",
         "lb-assemble", "BB6.Agent8Raw54.LBChoiceRootClosed.cover", 2000000),
        (int(runs["1RB"]), "raw54-onerb-choice-closed", "Raw54RBChoiceBranchClosed",
         ("rb-root", "rb-root-repair"), "BB6.Agent8Raw54.RBChoiceBranches.Raw54RBChoiceBranchClosed.cover", 100000),
        (int(runs["1LC"]), "raw54-onelc-choice-closed", "Raw54LCChoiceRootClosed",
         "lc-join", "BB6.Agent8Raw54.LCChoiceRootClosed.cover", 100000),
        (int(runs["1RD"]), "raw54-onerd-choice-closed", "Raw54ChoiceRootClosed",
         "assemble", "BB6.Agent8Raw54.ChoiceRootClosed.cover", 100000),
    ]

    def receipts():
        for run, label, module, job, expected_theorem, bound in specifications:
            dst = inputs / label
            meta, art = download(run, label, dst, job)
            manifests = []
            for path in dst.rglob("manifest.json"):
                manifest = json.loads(path.read_text())
                if any(e["module"] == module for e in manifest.get("modules", [])):
                    manifests.append((path, manifest))
            assert len(manifests) == 1, (label, module, len(manifests))
            manifest_path, manifest = manifests[0]
            if label == "raw54-root8-conditional-source-audit":
                # This legacy artifact records Agent13 source paths but
                # predates source-copy packaging. The workflow has just
                # reconstructed and hash-checked these sources with unpack.py.
                # Key by the manifest's source-path basename (not module name),
                # then restore the exact relative path for the normal verifier.
                unpacked = REPO / "im-results/agent13-coverage"
                coverage_sources = {
                    "BB6Coverage.lean", "SparseCoverage.lean", "LassoCoverage.lean",
                    "ShiftCoverage.lean", "StateClosed.lean", "InvariantCoverage.lean",
                    "TreeCoverage.lean", "FiniteTapeCoverage.lean", "FiniteTapeShift.lean",
                    "FiniteLeafChecks.lean", "LeafDemo.lean",
                }
                for entry in manifest.get("modules", []):
                    relative = Path(entry["source_path"])
                    if relative.name not in coverage_sources:
                        continue
                    source_name = relative.name
                    source = dst / relative
                    expected = entry["source_sha256"]
                    if not source.exists() or lc.sha256_file(source) != expected:
                        fallback = unpacked / source_name
                        assert fallback.is_file(), (source_name, fallback)
                        assert lc.sha256_file(fallback) == expected, (source_name, "unpacked source hash")
                        source.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(fallback, source)
                        print(f"Restored legacy source {source_name} from unpack.py", flush=True)
                    assert lc.sha256_file(source) == expected, (source_name, "restored source hash")
            assert manifest["claim"]["theorem"] == expected_theorem, (label, manifest["claim"])
            assert manifest["claim"]["weighted_bound"] == bound, (label, manifest["claim"])
            provenance.append({
                "run": run,
                "artifact": art["id"],
                "digest": art.get("digest"),
                "head_sha": meta["head_sha"],
                "theorem": expected_theorem,
                "weighted_bound": bound,
            })
            yield label, dst, meta, module

    merged = work / "compiled"
    union = merge(receipts(), merged)
    # Older 1LC/1RD artifacts may carry stale root-cut modules as auxiliary
    # sources. Rebuild the current root-cut consumer from the repository,
    # while retaining all four child proof closures.
    union["modules"] = [m for m in union.get("modules", [])
                       if m.get("module") not in STALE_ROOT_MODULES]
    union["roots"] = [r for r in union.get("roots", [])
                      if (r.get("module") if isinstance(r, dict) else r)
                      not in STALE_ROOT_MODULES]
    for module in STALE_ROOT_MODULES:
        for suffix in (".lean", ".olean", ".ilean"):
            path = merged / (module + suffix)
            if path.exists():
                path.unlink()
    manifest_path = merged / "manifest.json"
    manifest_path.write_text(json.dumps(union, indent=2, sort_keys=True) + "\n")
    shutil.rmtree(inputs)

    receipt_path = work / "accepted-inputs.json"
    receipt_path.write_text(json.dumps(provenance, indent=2) + "\n")
    root_source = D / "Raw54RootEightFrontier.lean"
    shutil.copy2(root_source, merged / root_source.name)
    for src in merged.rglob("*.lean"):
        lc.OVERRIDES[".".join(src.relative_to(merged).with_suffix("").parts)] = str(src)

    lc.compile_closure(
        roots=[merged / root_source.name],
        workdir=merged,
        jobs=1,
        lean="lean",
        extra_source_roots=[merged],
        manifest_path=manifest_path,
        manifest_only=False,
        artifact_dir=merged,
        precompiled_manifest_path=manifest_path,
        precompiled_dir=merged,
        label="Raw54 root with the accepted base-eight closure plus E1=0LB, E1=1RB, E1=1LC, and E1=1RD child Covers",
        provenance_inputs=[Path(__file__), receipt_path, root_source, REPO / "im-results/agent13-coverage/unpack.py"] + [REPO / "im-results/agent13-coverage" / (m + ".lean") for m in ("BB6Coverage", "SparseCoverage", "LassoCoverage", "ShiftCoverage", "StateClosed", "InvariantCoverage", "TreeCoverage", "FiniteTapeCoverage", "FiniteTapeShift", "FiniteLeafChecks", "LeafDemo")],
        theorem=THEOREM,
        parent_table=PARENT,
        weighted_bound=2000000,
        artifact_name="raw54-root-eight-frontier-closed",
    )
    final = json.loads(manifest_path.read_text())
    final["source_revisions"] = sorted(set(final["source_revisions"]) | set(union["source_revisions"]))
    manifest_path.write_text(json.dumps(final, indent=2, sort_keys=True) + "\n")
    print("ACCEPTED Raw54 root with the base-eight closure and four additional child Covers; eight residual children remain.", flush=True)

if __name__ == "__main__":
    main()
