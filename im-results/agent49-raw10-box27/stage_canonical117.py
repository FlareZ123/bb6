#!/usr/bin/env python3
"""Recover exact sources from compiled child closures, not ZIP layout guesses.

The accepted D12 complete-parent artifact already contains the source copies
for all seven children. The Lean compiler copies every project dependency
to the flat closure workspace before producing its manifest. Reuse these
copies after matching their manifest hashes. Do not fetch six redundant
child archives or require a separate generated/ directory to exist.

Current repository sources are preferred when present. If a dependency has
changed, the closure compiler checks source/import identities and recompiles
it and its dependants. Conflicting *missing* source versions are rejected.
This program stages source; the final Lean compilation is the proof gate.
"""
from __future__ import annotations

import hashlib
import json
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from lean_compile_closure import module_index, resolve_source

EXPECTED = {
    "d12": "Box27D12CompleteParent",
    "d14v03": "Box27Orbit14V03Source",
    "d14v04": "Box27Orbit14V04Source",
    "d14v20": "Box27Orbit14V20Source",
}
D12_CHILDREN = {
    "Box27Child12V02Source",
    *(f"Box27Orbit12V{v:02d}Source" for v in (3, 4, 17, 18, 19, 20)),
}

def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def main(inputs: Path, out: Path, fresh: Path) -> None:
    out.mkdir(parents=True, exist_ok=False)
    index = module_index([fresh])
    sources = {}
    staged = {}
    current_differences = []
    manifests = {}
    for key, required in EXPECTED.items():
        manifest = inputs / key / "closure" / "manifest.json"
        data = json.loads(manifest.read_text())
        entries = {e["module"]: e for e in data["modules"]}
        if len(entries) != len(data["modules"]):
            raise ValueError(f"duplicate modules in {manifest}")
        must = {required} | (D12_CHILDREN if key == "d12" else set())
        if not must <= entries.keys():
            raise ValueError(f"{key}: missing exact modules {must - entries.keys()}")
        manifests[key] = {"sha256": sha256(manifest), "root": required,
                          "revision": data.get("proof_source_revision"),
                          "module_count": len(entries)}
        for module, e in entries.items():
            rel = Path(*module.split(".")).with_suffix(".lean")
            if rel.is_absolute() or ".." in rel.parts or not module:
                raise ValueError(f"unsafe module {module!r}")
            # These are the exact source copies produced by lean_compile_closure.
            copy = manifest.parent / rel
            if not copy.is_file() or sha256(copy) != e["source_sha256"]:
                raise ValueError(f"{key}: missing or mismatched source copy {module}")
            if module in index:
                current = resolve_source(module, index)
                digest = sha256(current)
                if digest != e["source_sha256"]:
                    current_differences.append({
                        "artifact": key, "module": module,
                        "accepted": e["source_sha256"], "current": digest,
                    })
                if module in must and digest != e["source_sha256"]:
                    raise ValueError(f"{key}: exact child root changed: {module}")
                continue
            previous = sources.get(module)
            if previous is not None and previous[0] != e["source_sha256"]:
                raise ValueError(f"conflicting generated source {module}: {previous[1]} / {key}")
            if previous is None:
                target = out / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(copy, target)
                if sha256(target) != e["source_sha256"]:
                    raise ValueError(f"staged source copy mismatch: {module}")
                sources[module] = (e["source_sha256"], key)
                staged[module] = {"artifact": key, "sha256": e["source_sha256"]}
    report = {
        "manifests": manifests,
        "staged_sources": staged,
        "current_source_differences_requiring_recompile": current_differences,
    }
    (out / "stage-report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Staged {len(staged)} exact missing sources; "
          f"{len(current_differences)} current-source differences require normal recompilation")

if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: stage_canonical117.py INPUTS OUTPUT FRESH_GENERATED")
    main(*(Path(x).resolve() for x in sys.argv[1:]))
