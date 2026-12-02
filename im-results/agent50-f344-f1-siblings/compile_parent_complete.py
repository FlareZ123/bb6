#!/usr/bin/env python3
"""Source-check the complete F1 join using accepted exact closure artifacts."""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / "im-results/agent50-f344-f1-siblings"
A = ROOT / "im-results/agent4-raw109/audit_axioms.py"
EXPECTED = {
    "base": ("F344ParentBridgeF1Six", "BB6.Agent50F344F1.ParentExtensionSix.raw0F344ParentFrontier6_sound"),
    "0LB": ("F1ZeroLB", "BB6.Agent50F344F1.ZeroLB.F1ZeroLB.closed"),
    "1LA": ("F1OneLA", "BB6.Agent50F344F1.OneLA.F1OneLA.closed"),
    "1LB": ("F1OneLB", "BB6.Agent50F344F1.OneLB.F1OneLB.closed"),
    "1LC": ("F1OneLC", "BB6.Agent50F344F1.OneLC.F1OneLC.closed"),
    "1LF": ("F1OneLF", "BB6.Agent50F344F1.OneLF.F1OneLF.closed"),
    "0RB": ("F1ZeroRB", "BB6.Agent50F344F1.ZeroRB.F1ZeroRB.closed"),
    "0RC": ("F1ZeroRC", "BB6.Agent50F344F1.ZeroRC.F1ZeroRC.closed"),
    "0RE": ("F1ZeroRE", "BB6.Agent50F344F1.ZeroRE.F1ZeroRE.closed"),
    "1RC": ("F1OneRC", "BB6.Agent50F344F1.OneRC.F1OneRC.closed"),
    "1RD": ("F1OneRD", "BB6.Agent50F344F1.OneRD.F1OneRD.closed"),
    "1RF": ("F1OneRF", "BB6.Agent50F344F1.OneRF.F1OneRF.closed"),
    "1RA": ("F1OneRA", "BB6.Agent50F344F1.OneRA.F1OneRA.closed"),
    "1RB": ("F1OneRB", "BB6.Agent50F344F1.OneRB.F1OneRB.closed"),
}

def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def run(*args: str) -> None:
    subprocess.run(args, cwd=ROOT, check=True)

def main() -> None:
    inputs, out = map(lambda p: Path(p).resolve(), sys.argv[1:3])
    out.mkdir(parents=True, exist_ok=True)
    staged = out / "sources"
    staged.mkdir(exist_ok=True)
    module_sources: dict[str, Path] = {}
    for key, (root, theorem) in EXPECTED.items():
        manifests = list((inputs / key).rglob("manifest.json"))
        if len(manifests) != 1:
            raise RuntimeError(f"{key}: expected one manifest, got {manifests}")
        manifest = manifests[0]
        data = json.loads(manifest.read_text())
        if root not in {r["module"] for r in data["roots"]}:
            raise RuntimeError(f"{key}: missing root {root}")
        run(sys.executable, str(A), str(manifest.parent / "audit.log"), theorem)
        if key == "base":
            run(sys.executable, str(A), str(manifest.parent / "audit.log"),
                "BB6.Agent50F344F1.ParentExtensionSix.raw0F344ParentResiduals6_count")
        for entry in data["modules"]:
            module = entry["module"]
            rel = Path(*module.split(".")).with_suffix(".lean")
            source = manifest.parent / "compiled" / rel
            if not source.is_file() or digest(source) != entry["source_sha256"]:
                raise RuntimeError(f"{key}: absent or changed source copy {module}")
            target = staged / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                if digest(target) != entry["source_sha256"]:
                    raise RuntimeError(f"conflicting source identity: {module}")
            else:
                target.write_bytes(source.read_bytes())
            module_sources[module] = target
    merged = out / "compiled"
    manifest = out / "merged-manifest.json"
    run(sys.executable, str(ROOT / "tools/merge_lean_closure_manifests.py"),
        str(inputs), "--expected-manifests", str(len(EXPECTED)), "--output-dir", str(merged),
        "--manifest", str(manifest))
    args = [
        sys.executable, str(ROOT / "tools/lean_compile_closure.py"),
        "--workdir", str(out / "compiled"), "--jobs", "1",
        "--source-root", str(staged), "--precompiled-manifest", str(manifest),
        "--precompiled-dir", str(merged), "--manifest", str(out / "manifest.json"),
        "--label", "Raw0 full F1 canonical branch closure",
        "--theorem", "BB6.Agent50F344F1.Complete.raw0_sound",
        "--parent-table", "1RB---_0LA---_------_------_------_------",
        "--weighted-bound", "14413", "--artifact-name", "f344-f1-complete-closure",
    ]
    for module, source in sorted(module_sources.items()):
        args.extend(("--override", f"{module}={source}"))
    args.extend((
        "--provenance-input", str(manifest),
        "--provenance-input", str(Path(__file__).resolve()),
        str(ROOT / "im-results/agent34-f344-f1rd/Raw0F344Canonical.lean"),
        str(D / "F344F1Complete.lean"),
    ))
    run(*args)
    result = json.loads((out / "manifest.json").read_text())
    expected_new = {"Raw0F344Canonical", "F344F1Complete"}
    actual_new = {m["module"] for m in result["modules"]} - set(
        result["precompiled_core"]["reused_modules"])
    if actual_new != expected_new:
        raise RuntimeError(f"unexpected recompilation: {sorted(actual_new)}")
    print("PASS: exact accepted parent closures; only two new consumer modules compiled")

if __name__ == "__main__":
    main()
