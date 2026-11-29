#!/usr/bin/env python3
"""Assemble accepted 1LC proof receipts, with exact table/roster transport in Lean."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
D = HERE.parent
sys.path.insert(0, str(D))
from compose_onerd_choice import download, merge, sha, lc
from lc_prefix import HEAVY, PARENT

PACKED_RUN = 46229870586
PACKED_ART = 15297598980

def join(work, specifications, sources, theorem, label, parent=None):
    work.mkdir(parents=True, exist_ok=False)
    inputs = work / "inputs"
    provenance = []

    def receipts():
        for run, name, art_id, module, job, expected_theorem in specifications:
            dst = inputs / name
            meta, art = download(run, name, dst, job, artifact_id=art_id)
            found = []
            for path in dst.rglob("manifest.json"):
                m = json.loads(path.read_text())
                if any(e["module"] == module for e in m.get("modules", [])):
                    found.append(m)
            assert len(found) == 1, (name, module, len(found))
            assert found[0]["claim"]["theorem"] == expected_theorem, (name, found[0]["claim"])
            provenance.append({"run": run, "artifact": art["id"], "digest": art.get("digest"),
                               "head_sha": meta["head_sha"], "theorem": expected_theorem})
            yield name, dst, meta, module

    merged = work / "compiled"
    union = merge(receipts(), merged)
    shutil.rmtree(inputs)
    receipt_path = work / "accepted-inputs.json"
    receipt_path.write_text(json.dumps(provenance, indent=2) + "\n")
    assert subprocess.check_output(["lean", "--version"], text=True).strip() == union["lean_version"]
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    assert sha(prefix / "bin" / "lean") == union["lean_binary"]["sha256"]
    for src in sources:
        target = merged / src.name
        if target.exists():
            assert sha(target) == sha(src), target
            continue
        shutil.copy2(src, target)
        if src.name == "Raw54RootEightCut.lean":
            continue
        subprocess.run(["lean", "-o", target.with_suffix(".olean").name, target.name],
                       cwd=merged, env={**os.environ, "LEAN_PATH": str(merged)}, check=True)
    for src in merged.rglob("*.lean"):
        lc.OVERRIDES[".".join(src.relative_to(merged).with_suffix("").parts)] = str(src)
    path = merged / "manifest.json"
    roots = [merged / sources[-1].name]
    if (merged / "Raw54RootEightCut.lean").exists():
        roots.append(merged / "Raw54RootEightCut.lean")
    lc.compile_closure(roots=roots, workdir=merged, jobs=1, lean="lean",
                       extra_source_roots=[merged], manifest_path=path, manifest_only=True,
                       artifact_dir=merged, label=label,
                       provenance_inputs=[Path(__file__), receipt_path],
                       theorem=theorem, parent_table=parent, weighted_bound=100000,
                       artifact_name=label)
    final = json.loads(path.read_text())
    final["source_revisions"] = sorted(set(final["source_revisions"]) | set(union["source_revisions"]))
    path.write_text(json.dumps(final, indent=2, sort_keys=True) + "\n")

def main():
    mode, work, mapping = sys.argv[1:4]
    work = Path(work).resolve()
    runs = json.loads(mapping)
    if mode == "residual":
        ledger_run = int(runs["ledger"])
        specifications = [
            (ledger_run, "raw54-onelc-conditional-ledger", None,
             "Raw54NextLCResidualLedger", None, "BB6.Agent8Raw54.NextLCResidualLedger.coveredWith"),
            (PACKED_RUN, "raw54-onelc-packed-last", PACKED_ART,
             "Raw54PackedLastCover", None, "BB6.Agent8Raw54.Packed.Last.covered"),
        ]
        join(work, specifications, [HERE / "Raw54LCResidualClosed.lean"],
             "BB6.Agent8Raw54.LCResidualClosed.covered", "raw54-onelc-closed-residual")
    elif mode == "prefix":
        tree = Path(sys.argv[4]).resolve()
        generated = work.parent / (work.name + "-generated")
        subprocess.run([sys.executable, str(HERE / "lc_prefix.py"), "root", str(tree),
                        str(D / "oneRD_leancert_bank.txt"), str(generated)], check=True)
        specifications = []
        for i in HEAVY:
            mod = f"Raw54LCChoiceBranch{i:02d}"
            specifications.append(
                (int(runs[str(i)]), f"raw54-onelc-choice-{i}", None, mod,
                 f"lc-prefix ({i})", f"BB6.Agent8Raw54.LCChoiceBranches.{mod}.coverWith"))
        specifications.append(
            (int(runs["residual"]), "raw54-onelc-closed-residual", None,
             "Raw54LCResidualClosed", None, "BB6.Agent8Raw54.LCResidualClosed.covered"))
        sources = [D / "Raw54SortedSubset.lean", generated / "Raw54LCChoiceRoot.lean",
                   D / "Raw54RootEightCut.lean"]
        sources += [generated / f"Raw54LCChoiceRootJoin{i:02d}.lean" for i in HEAVY]
        sources += [generated / "Raw54LCChoiceRootClosed.lean"]
        join(work, specifications, sources, "BB6.Agent8Raw54.LCChoiceRootClosed.cover",
             "raw54-onelc-choice-closed", PARENT)
    else:
        raise ValueError(mode)

if __name__ == "__main__":
    main()
