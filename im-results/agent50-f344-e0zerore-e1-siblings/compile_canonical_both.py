#!/usr/bin/env python3
"""Consume the two disjoint accepted Raw0 refinements in one exact Lean closure."""
from __future__ import annotations
import hashlib, json, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
A = ROOT / "im-results/agent4-raw109/audit_axioms.py"
EXPECTED = {
    "e0": ("Raw0CanonicalE0", ["BB6.Agent50Raw0CanonicalE0.open_sound",
                              "BB6.Agent50Raw0CanonicalE0.closed_sound",
                              "BB6.Agent50Raw0CanonicalE0.closed_count"]),
    "f1": ("F344F1Complete", ["BB6.Agent50F344F1.Complete.f1_complete",
                              "BB6.Agent50F344F1.Complete.f1_no_residuals",
                              "BB6.Agent50F344F1.Complete.raw0_sound"]),
}

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)

def main():
    inputs, out = map(lambda p: Path(p).resolve(), sys.argv[1:3])
    out.mkdir(parents=True, exist_ok=True)
    sources = out / "sources"
    sources.mkdir(exist_ok=True)
    paths = {}
    for key, (root, thms) in EXPECTED.items():
        candidates = list((inputs / key).rglob("manifest.json"))
        if len(candidates) != 1:
            raise RuntimeError(f"{key}: expected one manifest, got {candidates}")
        man = candidates[0]
        data = json.loads(man.read_text())
        if root not in {r["module"] for r in data["roots"]}:
            raise RuntimeError(f"{key}: missing exact source root {root}")
        for theorem in thms:
            run(sys.executable, str(A), str(man.parent / "audit.log"), theorem)
        for e in data["modules"]:
            mod = e["module"]
            rel = Path(*mod.split(".")).with_suffix(".lean")
            source = man.parent / "compiled" / rel
            if not source.is_file() or sha(source) != e["source_sha256"]:
                raise RuntimeError(f"{key}: invalid source copy {mod}")
            dest = sources / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                if sha(dest) != e["source_sha256"]:
                    raise RuntimeError(f"conflicting source identity {mod}")
            else:
                dest.write_bytes(source.read_bytes())
            paths[mod] = dest
    merged = out / "merged"
    manifest = out / "merged-manifest.json"
    run(sys.executable, str(ROOT / "tools/merge_lean_closure_manifests.py"),
        str(inputs), "--expected-manifests", "2", "--output-dir", str(merged),
        "--manifest", str(manifest))
    args = [sys.executable, str(ROOT / "tools/lean_compile_closure.py"),
        "--workdir", str(out / "compiled"), "--jobs", "1",
        "--source-root", str(sources), "--precompiled-manifest", str(manifest),
        "--precompiled-dir", str(merged), "--manifest", str(out / "manifest.json"),
        "--label", "Raw0 canonical E0 and F1 complete refinement",
        "--theorem", "BB6.Agent50Raw0CanonicalBoth.sound",
        "--parent-table", "1RB---_0LA---_------_------_------_------",
        "--weighted-bound", "14413", "--artifact-name", "raw0-canonical-both-closure"]
    for mod, source in sorted(paths.items()):
        args += ["--override", f"{mod}={source}"]
    args += ["--provenance-input", str(manifest),
             "--provenance-input", str(Path(__file__).resolve()),
             str(Path(__file__).with_name("Raw0CanonicalBoth.lean"))]
    run(*args)
    result = json.loads((out / "manifest.json").read_text())
    actual_new = {m["module"] for m in result["modules"]} - set(
        result["precompiled_core"]["reused_modules"])
    if actual_new != {"Raw0CanonicalBoth"}:
        raise RuntimeError(f"unexpected recompilation: {sorted(actual_new)}")
    print("PASS: disjoint E0 and F1 exact root closures consumed; only final module compiled")

if __name__ == "__main__":
    main()
