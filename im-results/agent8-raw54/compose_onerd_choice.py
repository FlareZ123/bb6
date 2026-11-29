#!/usr/bin/env python3
"""Consume the eleven accepted Raw54 1RD branch receipts and the accepted residual bank.

Usage: compose_onerd_choice.py TREE BANK RUNS_JSON WORK
RUNS_JSON maps each heavy move code (as a string) to its successful job's run ID.
A run may have failed overall; the particular branch job must have succeeded.
Run inside a checkout with Lean and authenticated gh (actions: read).
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "tools"))
import lean_compile_closure as lc
from Raw54ChoiceRootGen import emit

HEAVY = (0, 5, 6, 7, 11, 12, 13, 17, 18, 19, 23)
RESIDUAL_RUN = 46203978826
RESIDUAL_ART = 15286763097
REPOSITORY = "FlareZ123/bb6"
sha = lc.sha256_file

def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))

def download(run, label, dst, job=None, artifact_id=None):
    prefix = f"repos/{REPOSITORY}/actions/runs/{run}"
    meta = api(prefix)
    assert meta["status"] == "completed", (label, run, "unfinished")
    if job is None:
        assert meta["conclusion"] == "success", (label, run, meta["conclusion"])
    else:
        jobs = api(prefix + "/jobs?per_page=100")["jobs"]
        # A repaired child has the same artifact/theorem contract but a
        # distinct job name. Require exactly one successful permitted job;
        # the alternate dispatcher job is normally skipped.
        permitted = {job} if isinstance(job, str) else set(job)
        matches = [j for j in jobs if j["name"] in permitted and j["conclusion"] == "success"]
        assert len(matches) == 1, (label, run, permitted, matches)
    arts = api(prefix + "/artifacts?per_page=100")["artifacts"]
    matches = [a for a in arts if a["name"] == label and not a["expired"]]
    assert len(matches) == 1, (label, run, matches)
    art = matches[0]
    if artifact_id is not None:
        assert art["id"] == artifact_id, (label, art["id"], artifact_id)
    dst.mkdir(parents=True, exist_ok=False)
    subprocess.run(["gh", "run", "download", str(run), "--repo", REPOSITORY,
                    "--name", label, "--dir", str(dst)], check=True)
    print("Accepted artifact", label, art["id"], art.get("digest"), meta["head_sha"], flush=True)
    return meta, art

def safe_path(base, rel):
    p = Path(rel)
    if p.is_absolute() or ".." in p.parts:
        raise ValueError(f"unsafe artifact path: {rel}")
    return base / p

def merge(receipts, out):
    out.mkdir(parents=True, exist_ok=False)
    entries, revisions, base = {}, set(), None
    for label, receipt, meta, expected in receipts:
        candidates = []
        for path in receipt.rglob("manifest.json"):
            manifest = json.loads(path.read_text())
            modules = {e["module"] for e in manifest.get("modules", [])}
            if expected in modules:
                candidates.append((path, manifest))
        assert len(candidates) == 1, (label, expected, [str(x[0]) for x in candidates])
        path, m = candidates[0]
        assert m["schema_version"] == 1, label
        assert str(m["workflow"]["run_id"]) == str(meta["id"]), label
        assert m["proof_source_revision"] == meta["head_sha"], label
        assert m["workflow"]["workflow_head_sha"] == meta["head_sha"], label
        if expected.startswith("Raw54ChoiceBranch"):
            assert m["claim"]["theorem"] in {
                "BB6.Agent8Raw54.ChoiceBranches." + expected + ".cover",
                "BB6.Agent8Raw54.ChoiceBranches." + expected + ".coverWith"
            }, (label, m["claim"])
        assert len(m["modules"]) == m["module_count"], label
        if base is None:
            base = m
        else:
            assert m["lean_version"] == base["lean_version"], label
            assert m["lean_binary"]["sha256"] == base["lean_binary"]["sha256"], label
        revisions.update(m["source_revisions"])
        revisions.add(m["proof_source_revision"])
        own = set()
        for e in m["modules"]:
            module = e["module"]
            assert module not in own, (label, module)
            own.add(module)
            rel = module.replace(".", "/")
            src = safe_path(path.parent, rel + ".lean")
            obj = safe_path(path.parent, e["olean_path"])
            assert sha(src) == e["source_sha256"], (label, module, "source")
            assert sha(obj) == e["olean_sha256"], (label, module, "object")
            assert lc.parse_imports(src) == e["project_imports"], (label, module, "imports")
            if module in entries:
                assert entries[module]["module_identity_sha256"] == e["module_identity_sha256"], (
                    "incompatible shared module", label, module)
                continue
            entries[module] = e
            for a, b in [(src, safe_path(out, rel + ".lean")), (obj, safe_path(out, e["olean_path"]))]:
                b.parent.mkdir(parents=True, exist_ok=True)
                os.link(a, b)
        assert expected in own
        print(label, "verified union modules:", len(entries), flush=True)
        shutil.rmtree(receipt)
    for module, e in entries.items():
        deps = [{"module": d, "identity":
                 f"standard:{base['lean_version']}:{d}" if lc.is_standard(d)
                 else entries[d]["module_identity_sha256"]}
                for d in sorted(e["project_imports"])]
        assert digest(deps) == e["import_closure_sha256"], module
        identity = {k: e[k] for k in ("module", "source_sha256", "project_imports",
                                      "olean_sha256", "import_closure_sha256")}
        assert digest(identity) == e["module_identity_sha256"], module
    m = dict(base, modules=list(entries.values()), module_count=len(entries),
             source_revisions=sorted(revisions), label="Raw54 accepted 1RD branch and residual union",
             roots=[], claim={"theorem": None, "parent_table": None, "weighted_bound": None})
    (out / "manifest.json").write_text(json.dumps(m, indent=2, sort_keys=True) + "\n")
    return m

def main():
    tree, bank = (Path(x).resolve() for x in sys.argv[1:3])
    runs = {int(k): int(v) for k, v in json.loads(sys.argv[3]).items()}
    work = Path(sys.argv[4]).resolve()
    assert set(runs) == set(HEAVY), runs
    work.mkdir(parents=True, exist_ok=False)
    inputs = work / "inputs"
    provenance = []
    def receipts():
        for move in HEAVY:
            label = f"raw54-onerd-choice-{move}"
            dst = inputs / str(move)
            meta, art = download(runs[move], label, dst, f"branch ({move})")
            provenance.append({"run": runs[move], "artifact": art["id"], "digest": art.get("digest"),
                               "head_sha": meta["head_sha"], "move": move})
            yield label, dst, meta, f"Raw54ChoiceBranch{move:02d}"
        label = "raw54-onerd-closed-residual"
        dst = inputs / "residual"
        meta, art = download(RESIDUAL_RUN, label, dst, artifact_id=RESIDUAL_ART)
        provenance.append({"run": RESIDUAL_RUN, "artifact": art["id"], "digest": art.get("digest"),
                           "head_sha": meta["head_sha"], "move": None})
        yield label, dst, meta, "Raw54ResidualLedger"
    # Assemble incrementally: the full branch downloads need not coexist on disk.
    merged = work / "compiled"
    union = merge(receipts(), merged)
    provenance_file = work / "accepted-inputs.json"
    provenance_file.write_text(json.dumps(provenance, indent=2) + "\n")
    shutil.rmtree(inputs)
    generated = work / "generated"
    emit(tree, bank, generated)
    assert subprocess.check_output(["lean", "--version"], text=True).strip() == union["lean_version"]
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    assert sha(prefix / "bin" / "lean") == union["lean_binary"]["sha256"]
    # New root modules are the only compilation targets. Verified immutable
    # source/object pairs are already in the exact module-relative layout.
    # Check each residual-bank join in a separate Lean process. Only the final
    # small theorem imports the complete branch union.
    for src in (HERE / "Raw54SortedSubset.lean", generated / "Raw54ChoiceRoot.lean",
                *(generated / f"Raw54ChoiceRootJoin{i:02d}.lean" for i in HEAVY),
                generated / "Raw54ChoiceRootClosed.lean"):
        target = merged / src.name
        assert not target.exists(), target
        shutil.copy2(src, target)
        subprocess.run(["lean", "-o", target.with_suffix(".olean").name, target.name],
                       cwd=merged, env={**os.environ, "LEAN_PATH": str(merged)}, check=True)
    for src in merged.rglob("*.lean"):
        module = ".".join(src.relative_to(merged).with_suffix("").parts)
        lc.OVERRIDES[module] = str(src)
    lc.compile_closure(
        roots=[merged / "Raw54ChoiceRootClosed.lean"], workdir=merged,
        jobs=1, lean="lean", extra_source_roots=[merged],
        manifest_path=merged / "manifest.json", manifest_only=True, artifact_dir=merged,
        label="Raw54 complete E1=1RD child",
        provenance_inputs=[tree, bank, HERE / "Raw54ChoiceRootGen.py", Path(__file__), provenance_file],
        theorem="BB6.Agent8Raw54.ChoiceRootClosed.cover",
        parent_table="1RB---_1RC---_0RD---_1LD0LE_---1RD_------", weighted_bound=100000,
        artifact_name="raw54-onerd-choice-closed",
    )
    manifest_path = merged / "manifest.json"
    final = json.loads(manifest_path.read_text())
    final["source_revisions"] = sorted(set(final["source_revisions"]) | set(union["source_revisions"]))
    manifest_path.write_text(json.dumps(final, indent=2, sort_keys=True) + "\n")

if __name__ == "__main__":
    main()
