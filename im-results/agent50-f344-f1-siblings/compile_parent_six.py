#!/usr/bin/env python3
"""Source-check the six-child Raw0 join using accepted exact closure artifacts."""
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
    "base": ("F344ParentBridge", "BB6.Agent34F344ParentIntegration.raw0F344ParentFrontier_sound"),
    "0LC": ("F1ZeroLC", "BB6.Agent50F344F1.ZeroLC.F1ZeroLC.closed"),
    "0LD": ("F1ZeroLD", "BB6.Agent50F344F1.ZeroLD.F1ZeroLD.closed"),
    "0RD": ("F1ZeroRD", "BB6.Agent50F344F1.ZeroRD.F1ZeroRD.closed"),
    "1LD": ("F1OneLD", "BB6.Agent50F344F1.OneLD.F1OneLD.closed"),
    "1RE": ("F1OneRE", "BB6.Agent50F344F1.OneRE.F1OneRE.closed"),
    "1LE": ("F1OneLE", "BB6.Agent50F344F1.F1OneLE.closed"),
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
                "BB6.Agent34F344ParentIntegration.raw0F344ParentResiduals_count")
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
    merged = out / "merged"
    manifest = out / "merged-manifest.json"
    run(sys.executable, str(ROOT / "tools/merge_lean_closure_manifests.py"),
        str(inputs), "--expected-manifests", "7", "--output-dir", str(merged),
        "--manifest", str(manifest))
    args = [
        sys.executable, str(ROOT / "tools/lean_compile_closure.py"),
        "--workdir", str(out / "compiled"), "--jobs", "1",
        "--source-root", str(staged), "--precompiled-manifest", str(manifest),
        "--precompiled-dir", str(merged), "--manifest", str(out / "manifest.json"),
        "--label", "Raw0 F344 six-child residual refinement",
        "--theorem", "BB6.Agent50F344F1.ParentExtensionSix.raw0F344ParentFrontier6_sound",
        "--parent-table", "1RB---_0LA---_------_------_------_------",
        "--weighted-bound", "7014", "--artifact-name", "f344-parent-six-closure",
    ]
    for module, source in sorted(module_sources.items()):
        args.extend(("--override", f"{module}={source}"))
    args.extend((
        "--provenance-input", str(manifest),
        "--provenance-input", str(Path(__file__).resolve()),
        str(D / "F344ParentBridgeF1Extension.lean"),
        str(D / "F344ParentBridgeF1Six.lean"),
    ))
    run(*args)
    result = json.loads((out / "manifest.json").read_text())
    expected_new = {"F344ParentBridgeF1Extension", "F344ParentBridgeF1Six"}
    actual_new = {m["module"] for m in result["modules"]} - set(
        result["precompiled_core"]["reused_modules"])
    if actual_new != expected_new:
        raise RuntimeError(f"unexpected recompilation: {sorted(actual_new)}")
    print("PASS: exact accepted parent closures; only two new consumer modules compiled")

if __name__ == "__main__":
    main()
